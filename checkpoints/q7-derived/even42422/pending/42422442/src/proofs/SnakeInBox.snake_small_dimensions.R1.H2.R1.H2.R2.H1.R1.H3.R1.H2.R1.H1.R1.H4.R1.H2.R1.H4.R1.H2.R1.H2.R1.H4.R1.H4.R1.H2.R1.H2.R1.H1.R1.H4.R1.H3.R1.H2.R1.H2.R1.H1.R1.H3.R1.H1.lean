import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s31298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 774711505085366296) (lf 1351843) (lf 1351843)) (node (lf 48933703852041) (lf 882790749182656534) (lf 48933703852041) (lf 48933703852041)) (node (lf 9003074085041038983332) (lf 9530507278) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 40133852209157) (lf 89620398800920) (lf 40133852209157) (lf 40133852209157)) (node (lf 130303739076749) (lf 8265060165114212745244) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206673) (lf 972885282054144068) (lf 15101206673) (lf 15101206673)) (node (lf 16040960209) (lf 9076536757075279380502) (lf 16040960209) (lf 16040960209))) (node (node (lf 783705509597364358) (lf 117660831776854) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3825524759) (lf 954862088324022324) (lf 3825524759) (lf 3825524759)) (node (lf 9076770979996205891734) (lf 108860778528776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 129755526299716) (lf 3195139) (lf 3195139))) (node (node (lf 7822122132367603810436) (lf 5756068777307456864272) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564847) (lf 10402988040) (lf 1564847) (lf 1564847)) (node (lf 6510338135) (lf 8707502790911056789516) (lf 6510338135) (lf 6510338135)) (node (lf 3522869) (lf 7305793459875714990136) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3195253) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 8264925054926368129048) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344237589254090412032012) (lf 13959913552) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911047) (lf 936826796409225230) (lf 16040911047) (lf 16040911047))) (node (node (lf 756683911430455428) (lf 864780749122306076) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 34637770711055) (lf 116559775957036) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327403610133) (lf 1062963871671484496) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852433461) (lf 891795198181949462) (lf 7852433461) (lf 7852433461))) (node (node (lf 44533509398537) (lf 1008900885470511148) (lf 44533509398537) (lf 44533509398537)) (node (lf 106115288703129) (lf 8264925065921484406828) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622509781) (lf 972852292208689160) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195149) (lf 13959692368) (lf 3195149) (lf 3195149))) (node (node (lf 117657945956486) (lf 98965710602256) (lf 117657945956486) (lf 117657945956486)) (node (lf 581699) (lf 10403020812) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 129751768203276) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178821) (lf 8707800059272789360708) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 734170311808974864) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 98966515908636) (lf 92919941079177) (lf 92919941079177)) (node (lf 8117504253868195217548) (lf 1062939682415673380) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638241449) (lf 127553281785876) (lf 15638241449) (lf 15638241449))) (node (node (lf 42334217707533) (lf 13087637548) (lf 42334217707533) (lf 42334217707533)) (node (lf 1369121227842879504) (lf 12885491776) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 134705007206597) (lf 6789032397843495747592) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 127554355527716) (lf 16577880279) (lf 16577880279))) (node (node (lf 82814444134824463330082835) (lf 105564055601216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1548443) (lf 864786790799114286) (lf 1548443) (lf 1548443)) (node (lf 679963) (lf 7969885227341442498568) (lf 679963) (lf 679963)) (node (lf 3391773) (lf 16509829238) (lf 3391773) (lf 3391773))) (node (node (lf 101715094462613) (lf 774698305577123856) (lf 101715094462613) (lf 101715094462613)) (node (lf 1026937276964839618) (lf 675618011243266062) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925351) (lf 8707691942095406694412) (lf 1925351) (lf 1925351)) (node (lf 3539277) (lf 8560262136579375169606) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2617434119) (lf 918841536031588368) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 774704902646890524) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879407022094) (lf 107762541953072) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 15906676941) (lf 1098959681529741332) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552868493) (lf 14362632278) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337380) (lf 810742502201393196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103366625961301253300994070) (lf 8559955857719852957704) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135255501242552) (lf 15838576688) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 83418980840614172431630340) (lf 116559171977288) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094009373) (lf 8265105214304626065460) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 9002983960264349253640) (lf 6510321741) (lf 6510321741)) (node (lf 3375405) (lf 972868787567788070) (lf 3375405) (lf 3375405))) (node (node (lf 1286299) (lf 85772107743256) (lf 1286299) (lf 1286299)) (node (lf 48933166964805) (lf 10403086356) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 81373390077966) (lf 7852630117) (lf 7852630117)) (node (lf 3211609) (lf 1071971069114302544) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 92369177870360) (lf 1351717) (lf 1351717)) (node (lf 630859) (lf 1044920335768289302) (lf 630859) (lf 630859)) (node (lf 7047274567) (lf 7969822180245194080270) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205138888510980100) (lf 954846689523949592) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062944631225090188) (lf 12080971828) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933395) (lf 1098986071620747332) (lf 5704933395) (lf 5704933395)) (node (lf 130857723298000) (lf 972859988790083606) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 95667176464518) (lf 878297596391964716) (lf 95667176464518) (lf 95667176464518)) (node (lf 7986372631) (lf 954868685393788992) (lf 7986372631) (lf 7986372631)) (node (lf 53332287348821) (lf 129751499767816) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 13154385988) (lf 3350935) (lf 3350935))) (node (node (lf 7822230220957885309060) (lf 6641512492847125954576) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11806208975238779568176) (lf 828747552714588168) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843423) (lf 82472767504396) (lf 1843423) (lf 1843423)) (node (lf 3359035) (lf 7674737348549831868472) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 8412526037914533249156) (lf 864774696171208728) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724082829) (lf 15973179502) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 972855593428254734) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 107212853280796) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 105564793733166) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 114357799878683) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547861) (lf 8560262110191096102934) (lf 16443547861) (lf 16443547861))) (node (node (lf 10035389090457605750792) (lf 95668450951214) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12416622745) (lf 7822230229749414133804) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509721) (lf 7674674271766769500168) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375377) (lf 14496563288) (lf 3375377) (lf 3375377))) (node (node (lf 31337759301653) (lf 116557896908816) (lf 31337759301653) (lf 31337759301653)) (node (lf 1630403) (lf 828747552983023628) (lf 1630403) (lf 1630403)) (node (lf 123709958062288) (lf 7305649320498383061004) (lf 123709958062288) (lf 123709958062288)) (node (lf 3293509) (lf 8560262135479863541828) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221601413) (lf 92369916657680) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402121) (lf 116558702215196) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898083468) (lf 90170356400164) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 9933160468) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017446539126980612) (lf 12080930868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 123158187999296) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 630578723212591112) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896633) (lf 11140464678) (lf 16577896633) (lf 16577896633))) (node (node (lf 12013723795) (lf 918839882200670272) (lf 12013723795) (lf 12013723795)) (node (lf 1466539) (lf 954858784151896110) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 9002902895471056437256) (lf 1810643) (lf 1810643)) (node (lf 3522845) (lf 8560181053094384680996) (lf 3522845) (lf 3522845))) (node (node (lf 119307280490633) (lf 7527055287578597376016) (lf 119307280490633) (lf 119307280490633)) (node (lf 8412670172895966150788) (lf 747682759824424974) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 8560172032700990390284) (lf 1990891) (lf 1990891)) (node (lf 3539279) (lf 8707908146763358076998) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10134560903) (lf 734172511369134104) (lf 10134560903) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 7822203199355556839452) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436448785) (lf 127553751547952) (lf 5436448785) (lf 5436448785)) (node (lf 1957999) (lf 107762206408726) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 15033172035) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103916265447573) (lf 954857690277511212) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 6789077433839769534472) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711438234930348092) (lf 107764488110136) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 117108525670547) (lf 954875284275494988) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559213) (lf 7896125303430559924288) (lf 12953559213) (lf 12953559213)) (node (lf 761941) (lf 9076842994153359736840) (lf 761941) (lf 761941)) (node (lf 3359023) (lf 891813885987192880) (lf 3359023) (lf 3359023))) (node (node (lf 10478020865789331144716) (lf 7526974227183351070744) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729796874311) (lf 891797948303196180) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 7969669057857863204878) (lf 7852564517) (lf 7852564517)) (node (lf 3440987) (lf 8781713147352444665944) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 7084324427007554584600) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053954476615417994) (lf 11007123492) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927719) (lf 8560172033800502018062) (lf 7449927719) (lf 7449927719))) (node (node (lf 84122371432583) (lf 10940022812) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433647) (lf 14228455508) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 1044943975603830854) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 7969822184643240591382) (lf 1990771) (lf 1990771))) (node (node (lf 26939175854093) (lf 864785697394393132) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437512784544570687510) (lf 117659019165768) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 53332287348761) (lf 7305649318299359805448) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 129755660517446) (lf 3547567) (lf 3547567))) (node (node (lf 5838659603) (lf 85771570872336) (lf 5838659603) (lf 5838659603)) (node (lf 106115624304824) (lf 1044920334828765192) (lf 106115624304824) (lf 106115624304824)) (node (lf 106390194929471084095537232) (lf 91268860657676) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3350935) (lf 7674737355146901635140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 96218610196615) (lf 954846689523990552) (lf 96218610196615) (lf 96218610196615)) (node (lf 130306155323589) (lf 1048603) (lf 130306155323589) (lf 130306155323589)) (node (lf 197919140266084) (lf 90169885884436) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 13624254603) (lf 954848888547205148) (lf 13624254603) (lf 13624254603)) (node (lf 1071952929991475342) (lf 117659421818926) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307530389) (lf 1071984265065775208) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 9076843001849941131286) (lf 2023543) (lf 2023543))) (node (node (lf 114908697043081) (lf 864790095440904244) (lf 114908697043081) (lf 114908697043081)) (node (lf 864792845361676440) (lf 8265006130714777223212) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14564368537) (lf 7674728314962298044424) (lf 14564368537) (lf 14564368537)) (node (lf 3522833) (lf 135255500439656) (lf 3522833) (lf 3522833))) (node (node (lf 31337759285257) (lf 783718703803252752) (lf 31337759285257) (lf 31337759285257)) (node (lf 46734412161093) (lf 972862741059141644) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 7969741114352389636108) (lf 876647) (lf 876647)) (node (lf 3260743) (lf 9076843027138708570180) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7231862348606289805445) (lf 810737552788455440) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128105521160329) (lf 783718704608559132) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449698375) (lf 891803996086911014) (lf 7449698375) (lf 7449698375)) (node (lf 1941613) (lf 7674674278363839266836) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787531) (lf 13087801408) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 15033172040) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 7305550239107557474312) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443580633) (lf 135251071254566) (lf 16443580633) (lf 16443580633))) (node (node (lf 15944596496403) (lf 954870336271843392) (lf 15944596496403) (lf 15944596496403)) (node (lf 1548349) (lf 8265105211006091182126) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 8560226073697495678984) (lf 1827019) (lf 1827019)) (node (lf 3260709) (lf 9076770951952484466724) (lf 3260709) (lf 3260709))) (node (node (lf 972861642219094152) (lf 810727102596153360) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5839052807) (lf 936833944174329870) (lf 5839052807) (lf 5839052807)) (node (lf 1990819) (lf 8560181039900245147660) (lf 1990819) (lf 1990819)) (node (lf 3424597) (lf 1062958372301406278) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208351879) (lf 10201096216) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350181) (lf 8264952078723155656732) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750395977) (lf 135250333057072) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958123) (lf 127553416003606) (lf 1958123) (lf 1958123))) (node (node (lf 7527046286980775231620) (lf 95668787241006) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 95668786495534) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 7969669054559328321544) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577847487) (lf 127555697705016) (lf 16577847487) (lf 16577847487))) (node (node (lf 117108525703317) (lf 1008918477656555596) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992669) (lf 8265105220901695832128) (lf 12684992669) (lf 12684992669)) (node (lf 761885) (lf 1071931486695702536) (lf 761885) (lf 761885)) (node (lf 3178801) (lf 936856480001851440) (lf 3178801) (lf 3178801))) (node (node (lf 85837127663780156267462668) (lf 95667712540696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259986953) (lf 1062934734143586324) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 9529851918) (lf 15638241477) (lf 15638241477)) (node (lf 3375457) (lf 1099008060041363564) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 7895981166252251250712) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535388872717) (lf 12349300792) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577798375) (lf 9076689875064563744782) (lf 16577798375) (lf 16577798375))) (node (node (lf 92918464454789) (lf 774708756574732316) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026184060943) (lf 98967589650476) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 1107994370387132486) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 8560172038198548529174) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398543) (lf 918828892922937388) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362543129) (lf 1008922876038611028) (lf 4362543129) (lf 4362543129)) (node (lf 48933972287513) (lf 7969741112153366380552) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 13288603718) (lf 3260681) (lf 3260681))) (node (node (lf 83573018345606) (lf 7822122127965194256400) (lf 83573018345606) (lf 83573018345606)) (node (lf 12953567416) (lf 1107970729612066824) (lf 12953567416) (lf 12953567416)) (node (lf 12987084341976450662480) (lf 108861046964236) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3473729) (lf 9002902928456405270596) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 8265096191712208519192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306960629957) (lf 882795697320525860) (lf 130306960629957) (lf 130306960629957)) (node (lf 197919140249672) (lf 107762072190996) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 24740957888523) (lf 1376323) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941189365777) (lf 112162266251316) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510599237781) (lf 1099009161364930670) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880279) (lf 107763145932836) (lf 16577880279) (lf 16577880279))) (node (node (lf 114358941237388) (lf 954862087988478004) (lf 114358941237388) (lf 114358941237388)) (node (lf 11584834534455200006170) (lf 7822338316140471222316) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761939) (lf 9002893888271801679880) (lf 761939) (lf 761939)) (node (lf 3408153) (lf 15838740588) (lf 3408153) (lf 3408153))) (node (node (lf 10330573028832560988180) (lf 918826692624613392) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 97926681115941660810297348) (lf 1071941932861472780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 972854491231944716) (lf 1925349) (lf 1925349)) (node (lf 3375437) (lf 8560226107782356140102) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2617319431) (lf 89619861930000) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468488) (lf 918826693429919772) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7449665551) (lf 1062940781927301158) (lf 7449665551) (lf 7449665551)) (node (lf 13429720636300764741676) (lf 8560226080294565445652) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95117487743109) (lf 13691805772) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864357) (lf 117661971955796) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 81372987424776) (lf 65426915254295) (lf 65426915254295)) (node (lf 135256306680024) (lf 13288128560) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 29139004497941) (lf 1008911880586788928) (lf 29139004497941) (lf 29139004497941)) (node (lf 532541) (lf 918833285130944564) (lf 532541) (lf 532541)) (node (lf 1663131) (lf 936823497874341896) (lf 1663131) (lf 1663131)) (node (lf 3211559) (lf 891803994274971686) (lf 3211559) (lf 3211559))) (node (node (lf 972878684850651272) (lf 918813493921644560) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 126457193447558) (lf 1071941932995690510) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315726437) (lf 8560262104693537964044) (lf 7315726437) (lf 7315726437)) (node (lf 3408215) (lf 8707836094666878156880) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13356032135) (lf 878296495538143256) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 8265006121918684200988) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396644407632368042000) (lf 936849887965347896) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958063) (lf 135249997512726) (lf 1958063) (lf 1958063))) (node (node (lf 3154239499) (lf 11275624520) (lf 3154239499) (lf 3154239499)) (node (lf 9002839869819446395028) (lf 1008901985317683246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 90169080578056) (lf 135804116066455) (lf 135804116066455)) (node (lf 15973728446) (lf 108864805060676) (lf 15973728446) (lf 15973728446))) (node (node (lf 117108525670533) (lf 963886881576763476) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592303) (lf 8265105231896812109908) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 7231763265011608305676) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 108860241657904) (lf 3375413) (lf 3375413))) (node (node (lf 990895282651873420) (lf 112160387203096) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57730333745221) (lf 10403102742) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 114358739402766) (lf 15906676901) (lf 15906676901)) (lf 3490145))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 783718704340123672) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 891797948437413910) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 747675612059320334) (lf 1892455) (lf 1892455))) (node (node (lf 40133852274697) (lf 918823944382414872) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304812884109) (lf 8265096193911231774748) (lf 130304812884109) (lf 130304812884109)) (node (lf 123159329734800) (lf 1044942876092203076) (lf 123159329734800) (lf 123159329734800)) (node (lf 16040927441) (lf 738672810851074070) (lf 16040927441) (lf 16040927441))) (node (node (lf 79174434898054) (lf 123156577935456) (lf 79174434898054) (lf 79174434898054)) (node (lf 7986421799) (lf 1008905283852566580) (lf 7986421799) (lf 7986421799)) (node (lf 9076798002144061472918) (lf 114358336749576) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3219847) (lf 130855037943876) (lf 3219847) (lf 3219847))) (node (node (lf 7822230220957885309074) (lf 83572547584016) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1581121) (lf 738675560167014408) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 81373255860236) (lf 794719) (lf 794719)) (node (lf 3359031) (lf 7674728341350577111096) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3277173) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 7084360455804573614104) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344827939109294114947084) (lf 14496784472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 8560262105793049591822) (lf 16040911015) (lf 16040911015))) (node (node (lf 756688309476966532) (lf 864776894858919964) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026049777679) (lf 117659287601196) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 1071971070926241872) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 8560226081394077073430) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10035389073414974177288) (lf 1008913530458210348) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12953526453) (lf 7084360466799689891884) (lf 12953526453) (lf 12953526453)) (node (lf 14564384981) (lf 74775381016584) (lf 14564384981) (lf 14564384981)) (node (lf 3244301) (lf 127557845188696) (lf 3244301) (lf 3244301))) (node (node (lf 117657878806662) (lf 105562780467216) (lf 117657878806662) (lf 117657878806662)) (node (lf 614467) (lf 738675560435449868) (lf 614467) (lf 614467)) (node (lf 1013431976714764496) (lf 135249326424076) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195205) (lf 9002947964452679057476) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 10939924496) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402149) (lf 105563585773596) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707800064226900869260) (lf 1071946881670430756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908905) (lf 129752305074196) (lf 1908905) (lf 1908905))) (node (node (lf 42333143932933) (lf 11678277678) (lf 42333143932933) (lf 42333143932933)) (node (lf 1369129474381430800) (lf 112163071557696) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121510330671253) (lf 7231754255613330292744) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 129753378816036) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 105557948653632) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 7896071250339426730030) (lf 1564851) (lf 1564851)) (node (lf 614427) (lf 8560181037701221892104) (lf 614427) (lf 614427)) (node (lf 3440925) (lf 747687706687225892) (lf 3440925) (lf 3440925))) (node (node (lf 101715094462601) (lf 7527046280379342618640) (lf 101715094462601) (lf 101715094462601)) (node (lf 954875284410613892) (lf 698140415144149006) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1990887) (lf 828739305840508940) (lf 1990887) (lf 1990887)) (node (lf 3359055) (lf 8707836089169320017990) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764917767) (lf 954852740864573456) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 7527046286976412385308) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 108862053597232) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 90170020102166) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479093893) (lf 14362001475) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 864785697729937452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 8707529810309797806088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134155989614776) (lf 15972810800) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 86321931657363) (lf 116553870278723) (lf 86321931657363) (lf 86321931657363)) (node (lf 499757) (lf 918839882200711232) (lf 499757) (lf 499757)) (node (lf 794717) (lf 9076770936559321677832) (lf 794717) (lf 794717)) (node (lf 3391789) (lf 8707908129171172032550) (lf 3391789) (lf 3391789))) (node (node (lf 1269907) (lf 6346382606463792283672) (lf 1269907) (lf 1269907)) (node (lf 57729259987013) (lf 738675560972320788) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 82472901722126) (lf 7315693637) (lf 7315693637)) (node (lf 3277145) (lf 1098992666878574672) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 29140078338053) (lf 954855490180513816) (lf 29140078338053) (lf 29140078338053)) (node (lf 614411) (lf 1071941933532561430) (lf 614411) (lf 614411)) (node (lf 7047274535) (lf 7305793436785970806798) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205143286557491204) (lf 963853888912908312) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062952877763674252) (lf 12886278208) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430150867) (lf 1107993270875504708) (lf 14430150867) (lf 14430150867)) (node (lf 15973843152) (lf 1107967979624464406) (lf 15973843152) (lf 15973843152))) (node (node (lf 95667109314694) (lf 810742501865848876) (lf 95667109314694) (lf 95667109314694)) (node (lf 4228177943) (lf 1008911880922333248) (lf 4228177943) (lf 4228177943)) (node (lf 48934106603593) (lf 134149546344456) (lf 48934106603593) (lf 48934106603593)) (node (lf 3449251) (lf 114362497499206) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 7084234350616960499728) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705601592) (lf 882790748243132424) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827031) (lf 7231799293808627335180) (lf 1827031) (lf 1827031)) (node (lf 3391803) (lf 8560181064089500958776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 7822284261949826400280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871749) (lf 16375513115) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266164902) (lf 82473304375316) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 918820090991370268) (lf 1006739467) (lf 1006739467)) (node (lf 131404458745999) (lf 11677532206) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974708232082422267924) (lf 1044953871208480856) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443547829) (lf 8707836062781040951318) (lf 16443547829) (lf 16443547829))) (node (node (lf 79724190736521) (lf 918829992434565166) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526441) (lf 8264952087519248678956) (lf 12953526441) (lf 12953526441)) (node (lf 14564384921) (lf 7969822176946659196936) (lf 14564384921) (lf 14564384921)) (node (lf 3408145) (lf 129757942218856) (lf 3408145) (lf 3408145))) (node (node (lf 48929945346069) (lf 117657408552976) (lf 48929945346069) (lf 48929945346069)) (node (lf 1663171) (lf 882790748511567884) (lf 1663171) (lf 1663171)) (node (lf 123709823844560) (lf 8707601870102859120652) (lf 123709823844560) (lf 123709823844560)) (node (lf 3342661) (lf 8707836088069808390212) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 774708755769425936) (lf 11074183301) (lf 11074183301)) (node (lf 101716168319113) (lf 117658213859356) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449747527) (lf 91269867372582) (lf 7449747527) (lf 7449747527)) (node (lf 16040943819) (lf 9002758786880050085908) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017453136398098436) (lf 12080144436) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16308936883) (lf 13690830920) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406036) (lf 78074452492296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577798361) (lf 107763280150566) (lf 16577798361) (lf 16577798361))) (node (node (lf 14161207443) (lf 918841539252813888) (lf 14161207443) (lf 14161207443)) (node (lf 1466523) (lf 963865983540854830) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 9076689871766028861448) (lf 1810635) (lf 1810635)) (node (lf 3178789) (lf 9076689887159191650340) (lf 3178789) (lf 3178789))) (node (node (lf 119309428007061) (lf 7822203192758487072784) (lf 119309428007061) (lf 119309428007061)) (node (lf 1630279) (lf 85221681004558) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 8707745985290935238668) (lf 1925315) (lf 1925315)) (node (lf 3244369) (lf 9003056051943247773766) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208302727) (lf 878287699444989976) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 7084360458003596869660) (lf 1417261) (lf 1417261)) (node (lf 6510223433) (lf 129752774836272) (lf 6510223433) (lf 6510223433)) (node (lf 7449960495) (lf 108861718052886) (lf 7449960495) (lf 7449960495))) (node (node (lf 7526974222789667537028) (lf 15033983072) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716973625493) (lf 963864889532268588) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 7231799291609604079624) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711438234393477180) (lf 108863999754296) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 117110136283283) (lf 963882481382768716) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559197) (lf 8265060184905422045248) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 1044909888931430408) (lf 6241820701) (lf 6241820701)) (node (lf 3408175) (lf 936849882931986480) (lf 3408175) (lf 3408175))) (node (node (lf 10478164980977407000588) (lf 8264843990133075312664) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535120453641) (lf 936833944576983060) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 9076473702282449567758) (lf 6778560549) (lf 6778560549)) (node (lf 3473755) (lf 1062968267906056280) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138823) (lf 3260781) (lf 1138823) (lf 1138823)) (node (lf 10773348927598900822020) (lf 774702703623634968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1679437) (lf 11141341222) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 7674737325460087685134) (lf 7986798663) (lf 7986798663))) (node (node (lf 92918464454791) (lf 10469531676) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941189349415) (lf 14362673238) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430134419) (lf 1062958374113345606) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 828744803398647830) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361898509) (lf 94568939323436) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515577) (lf 123156577386568) (lf 1515577) (lf 1515577)) (node (lf 48934106505241) (lf 7969732104954111623176) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 130855172161606) (lf 3178761) (lf 3178761))) (node (node (lf 5838659591) (lf 6346382602065745772560) (lf 5838659591) (lf 5838659591)) (node (lf 106115624304824) (lf 1062934733338279944) (lf 106115624304824) (lf 106115624304824)) (node (lf 12986944728738600517712) (lf 9395634188) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375425) (lf 7969885260326791331908) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 127005338443943) (lf 1008889885857742872) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724033677) (lf 1269888) (lf 114912724033677) (lf 114912724033677)) (node (lf 1621353597059760200) (lf 91269397528596) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11476787339) (lf 954870333855924252) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 123156980039726) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319301) (lf 1099005862830047336) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986896983) (lf 1071939183277096982) (lf 7986896983) (lf 7986896983))) (node (node (lf 79724123619464) (lf 864790088998453300) (lf 79724123619464) (lf 79724123619464)) (node (lf 499755) (lf 918828887084433452) (lf 499755) (lf 499755)) (node (lf 15101272217) (lf 7969876220142187741192) (lf 15101272217) (lf 15101272217)) (node (lf 3522835) (lf 15570305128) (lf 3522835) (lf 3522835))) (node (node (lf 48929945329673) (lf 810740301567524880) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042086981) (lf 1044920335097200652) (lf 55531042086981) (lf 55531042086981)) (node (lf 942183) (lf 8707610877302113878028) (lf 942183) (lf 942183)) (node (lf 3293511) (lf 1044942874280263748) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 864780748316999696) (lf 1105927) (lf 1105927)) (node (lf 828755251310133384) (lf 810740302372831260) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5033746447) (lf 936839992360697894) (lf 5033746447) (lf 5033746447)) (node (lf 7315742797) (lf 7674737328758622568468) (lf 7315742797) (lf 7315742797))) (node (node (lf 112710479093899) (lf 589891) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638579221) (lf 116561923440716) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 7969633025762309292040) (lf 1761367) (lf 1761367)) (node (lf 16443580601) (lf 11141120038) (lf 16443580601) (lf 16443580601))) (node (node (lf 29139004465171) (lf 963875884313002048) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362575925) (lf 7822284277342989189172) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 8707800026287440527368) (lf 1826971) (lf 1826971)) (node (lf 3309861) (lf 972867688056160292) (lf 3309861) (lf 3309861))) (node (node (lf 972878684850667668) (lf 864770298124697616) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 98531217821732469624815622) (lf 972862741193359374) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1597603) (lf 8707754992490189996044) (lf 1597603) (lf 1597603)) (node (lf 3490133) (lf 1071965571556163654) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 864776895194464284) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388905489) (lf 8590327835) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943791) (lf 129752439291926) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046286980976582788) (lf 107214062026798) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 6936804533563976614036) (lf 918829992770109486) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 8559964864919107715080) (lf 118211661586583) (lf 118211661586583)) (node (lf 16510730462) (lf 129754720993336) (lf 16510730462) (lf 16510730462))) (node (node (lf 117108257235077) (lf 1008918473160097859) (lf 117108257235077) (lf 117108257235077)) (node (lf 864795044384964764) (lf 954875276826345544) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101305045) (lf 1098953084459974664) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 107760730013744) (lf 3211569) (lf 3211569))) (node (node (lf 846763051944411276) (lf 98966247473176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933703852101) (lf 1071941933398343700) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 101164599672846) (lf 15638241445) (lf 15638241445)) (lf 3408225)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 99517145063557) (lf 783709902878392344) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928820162573) (lf 13153894427) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 891790800135438350) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001325701) (lf 783715955829489692) (lf 92919001325701) (lf 92919001325701)) (node (lf 25841409253391) (lf 105564659515436) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 108862054072390) (lf 64327135158341) (lf 64327135158341)) (node (lf 1108019665060905138) (lf 882787998927192086) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 26939175837705) (lf 918841537910636588) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737953542169) (lf 1008923975550238806) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287234073) (lf 8707610875103090622472) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 127557308317776) (lf 3293449) (lf 3293449))) (node (node (lf 963853893275631750) (lf 11275468816) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953551032) (lf 698136016963354636) (lf 12953551032) (lf 12953551032)) (node (lf 12987084341976316444752) (lf 114358605185036) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3506497) (lf 891820486949388356) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 1035920284480454790) (lf 11275567132) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793800333) (lf 891802896575283236) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908967) (lf 108861583835156) (lf 1908967) (lf 1908967))) (node (node (lf 42333143932939) (lf 1597608) (lf 42333143932939) (lf 42333143932939)) (node (lf 35737416622097) (lf 116560312827956) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704738771141) (lf 1108016360619688046) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023655) (lf 108862657576996) (lf 2023655) (lf 2023655))) (node (node (lf 114358941237384) (lf 963869287243235380) (lf 114358941237384) (lf 114358941237384)) (node (lf 1564861) (lf 8265105209906579554348) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 9076680864566774104072) (lf 761931) (lf 761931)) (node (lf 3424537) (lf 135255903092846) (lf 3424537) (lf 3424537))) (node (node (lf 10330573028832560988168) (lf 1008898685172187152) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 97926681115943859833552900) (lf 1098963530625744908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 7231952416195958210572) (lf 1990885) (lf 1990885)) (node (lf 3391821) (lf 8707800060372300988486) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764803079) (lf 79169669586960) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962452104) (lf 954855490448949276) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12322920488879407054918) (lf 1071947981182058534) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 15906726093) (lf 8707800032884510294036) (lf 15906726093) (lf 15906726093))) (node (node (lf 112709673787525) (lf 14228414548) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864341) (lf 123159530176596) (lf 64325255864341) (lf 64325255864341)) (node (lf 47834326425623) (lf 7305577260705321746440) (lf 47834326425623) (lf 47834326425623)) (node (lf 135256306679992) (lf 13959299120) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 46731190542357) (lf 1008913531800387648) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074925) (lf 954862082686779444) (lf 4094074925) (lf 4094074925)) (node (lf 999920077649821850) (lf 8560262102494514708488) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3227943) (lf 8707800042780114944038) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 954842291477479440) (lf 1269787) (lf 1269787)) (node (lf 1035945575395639430) (lf 1098963530759962638) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 8707836057283482812428) (lf 7852597349) (lf 7852597349)) (node (lf 3424599) (lf 972891877311971408) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7305658333200028598407) (lf 810737553325326360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90671650296583557193433100) (lf 918820090991411228) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15101206733) (lf 972878684984377400) (lf 15101206733) (lf 15101206733)) (node (lf 16040943791) (lf 10067378198) (lf 16040943791) (lf 16040943791))) (node (node (lf 9961448974183116652550) (lf 13087604808) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857884217955877012) (lf 864790095776448564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 9127198728) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135255903944894) (lf 114362363281476) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 117110136348821) (lf 1008922875703066708) (lf 117110136348821) (lf 117110136348821)) (node (lf 516143) (lf 698134917183275016) (lf 516143) (lf 516143)) (node (lf 14832803997) (lf 7305550241306580729868) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 114357799878704) (lf 3391797) (lf 3391797))) (node (node (lf 8117414155484147122316) (lf 116558433779736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933166948361) (lf 738675561106538518) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 118756785979406) (lf 16443547845) (lf 16443547845)) (lf 3514795))))) (node (node (node (node (node (lf 155659) (lf 3228009) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 810740302104395800) (lf 1400995) (lf 1400995)) (node (lf 57730333745161) (lf 936833944711200790) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 972855590743572494) (lf 7449944167) (lf 7449944167))) (node (node (lf 9739988966106397196292) (lf 918841536568459288) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 846771849111306380) (lf 11544100908) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 1062957274601717828) (lf 1728595) (lf 1728595)) (node (lf 15906709713) (lf 828744798566744086) (lf 15906709713) (lf 15906709713))) (node (node (lf 783705509597364358) (lf 123158389915744) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7986421783) (lf 105564391145536) (lf 7986421783) (lf 7986421783)) (node (lf 9076798001593970114710) (lf 118756383326216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3285391) (lf 134153572876356) (lf 3285391) (lf 3285391))) (node (node (lf 7822230218758660702340) (lf 756688309945827344) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 70922862567473) (lf 747682759421771784) (lf 70922862567473) (lf 70922862567473)) (node (lf 778327) (lf 7305577262904345001996) (lf 778327) (lf 778327)) (node (lf 3408183) (lf 8560172056890246201400) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3162487) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 810731500642664472) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 100344827939107644646129676) (lf 15570526312) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781959) (lf 8707836058382994440206) (lf 16577781959) (lf 16577781959))) (node (node (lf 756688309946753158) (lf 878307490923020316) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 91277957943850287122169870) (lf 123156845821996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400632900) (lf 1098992668690514000) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662549) (lf 8707800033984021921814) (lf 16443662549) (lf 16443662549))) (node (node (lf 82209907429028706310520840) (lf 864786796906020910) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 101716973658265) (lf 810742495758942252) (lf 101716973658265) (lf 101716973658265)) (node (lf 119311441764505) (lf 7231952413996934955016) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162383) (lf 129756868477016) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 9664266256) (lf 1253401) (lf 1253401)) (node (lf 680003) (lf 747682759690207244) (lf 680003) (lf 680003)) (node (lf 123709958095064) (lf 9396289548) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227973) (lf 9076734940747651481668) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 9664225296) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335497) (lf 10469572636) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707854109071898132620) (lf 1098968479434702884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 134150351650836) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 11677491246) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369129474381414416) (lf 116561118134336) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 134704470204565) (lf 7305541231908302716936) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896681) (lf 135250937036836) (lf 16577896681) (lf 16577896681))) (node (node (lf 12013707411) (lf 107215269199936) (lf 12013707411) (lf 12013707411)) (node (lf 1564843) (lf 8265006131814288850990) (lf 1564843) (lf 1564843)) (node (lf 12765570287955020955674) (lf 8707754990291166740488) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3473693) (lf 882795695508586532) (lf 3473693) (lf 3473693))) (node (node (lf 119307280507017) (lf 7084333429808762830864) (lf 119307280507017) (lf 119307280507017)) (node (lf 1026932878448541828) (lf 10403037198) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892547) (lf 7305793435686459179020) (lf 1892547) (lf 1892547)) (node (lf 3408207) (lf 9002983994349209714758) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4765048839) (lf 963859940119330832) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 7822194192156302082076) (lf 11745452171) (lf 11745452171)) (node (lf 5436448841) (lf 114359611818032) (lf 5436448841) (lf 5436448841)) (node (lf 15906480301) (lf 10066722838) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 14362894422) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740181) (lf 94569274867756) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215052822) (lf 666607520231620616) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8658002029) (lf 16509747248) (lf 8658002029) (lf 8658002029))) (node (node (lf 99516071190675) (lf 117653516124227) (lf 99516071190675) (lf 99516071190675)) (node (lf 499741) (lf 954868679756546112) (lf 499741) (lf 499741)) (node (lf 6510321693) (lf 972852294893371400) (lf 6510321693) (lf 6510321693)) (node (lf 3457325) (lf 1071947979370119206) (lf 3457325) (lf 3457325))) (node (node (lf 1269899) (lf 7084252369413516525592) (lf 1269899) (lf 1269899)) (node (lf 40136939708425) (lf 747682760227078164) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 675618012652552206) (lf 7315693605) (lf 7315693605)) (node (lf 3359067) (lf 8707908156658962727000) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 963862689435271192) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15772262603) (lf 1098963531296833558) (lf 15772262603) (lf 15772262603)) (node (lf 7986864231) (lf 7674728318260832927758) (lf 7986864231) (lf 7986864231))) (node (node (lf 9740205143287027277830) (lf 1008895936929988632) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707709974640019669132) (lf 1376328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309199059) (lf 936857584546742342) (lf 16309199059) (lf 16309199059)) (node (lf 15973810384) (lf 7305739397988488773654) (lf 15973810384) (lf 15973810384))) (node (node (lf 1187857) (lf 810742495423397932) (lf 1187857) (lf 1187857)) (node (lf 7986274327) (lf 112161460944968) (lf 7986274327) (lf 7986274327)) (node (lf 48934106603545) (lf 135249057988616) (lf 48934106603545) (lf 48934106603545)) (node (lf 3482023) (lf 118760544075846) (lf 3482023) (lf 3482023))) (node (node (lf 1677910035) (lf 684626313029550096) (lf 1677910035) (lf 1677910035)) (node (lf 11806492703664705601584) (lf 891797947497889800) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1843297) (lf 675616918509633548) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 8560226100085774745656) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 7896071238244798824472) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 16509747227) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 7674521155976508391444) (lf 1908841) (lf 1908841))) (node (node (lf 80396297311661228071944203) (lf 918841536836894748) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 855780147877691534) (lf 112161863598126) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400518164) (lf 1071975468972752984) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443416757) (lf 972859991474765846) (lf 16443416757) (lf 16443416757))) (node (node (lf 114908697059469) (lf 918841538044854318) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953526425) (lf 864785691287486508) (lf 12953526425) (lf 12953526425)) (node (lf 15101272277) (lf 8560117987306438590472) (lf 15101272277) (lf 15101272277)) (node (lf 3457297) (lf 130857453863016) (lf 3457297) (lf 3457297))) (node (node (lf 31337759301641) (lf 123154966773776) (lf 31337759301641) (lf 31337759301641)) (node (lf 1728707) (lf 891797947766325260) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 7231871351402665394188) (lf 843877) (lf 843877)) (node (lf 3162439) (lf 972885280242204740) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 774698305241579536) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160357) (lf 123155772080156) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436399631) (lf 828753601303609382) (lf 5436399631) (lf 5436399631)) (node (lf 16040943787) (lf 7231952420594004721684) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720907) (lf 12886237248) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308920467) (lf 14227767368) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 6124958618387998687240) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577798329) (lf 108862791794726) (lf 16577798329) (lf 16577798329))) (node (node (lf 7748434236364146507923) (lf 954868685058244672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1400987) (lf 1008901980485648430) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 891787501600555016) (lf 1810587) (lf 1810587)) (node (lf 3195173) (lf 891802894763343908) (lf 3195173) (lf 3195173))) (node (node (lf 119309428007049) (lf 7895990169053459496976) (lf 119309428007049) (lf 119309428007049)) (node (lf 5839069255) (lf 882790748645785614) (lf 5839069255) (lf 5839069255)) (node (lf 1925283) (lf 882782501369053196) (lf 1925283) (lf 1925283)) (node (lf 3375445) (lf 9076843028238220197958) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13355786375) (lf 10200834072) (lf 13355786375) (lf 13355786375)) (node (lf 26941055131685) (lf 810733699665920028) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416017) (lf 130852286480432) (lf 5436416017) (lf 5436416017)) (node (lf 7449927727) (lf 114359276273686) (lf 7449927727) (lf 7449927727))) (node (node (lf 7527046280383705464964) (lf 94569275613228) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025317) (lf 1008900885806055468) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 7305586267904576503816) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711431637323710524) (lf 114361557975096) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 86321931657349) (lf 963882476215304259) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685058221) (lf 7896161332227578953792) (lf 12685058221) (lf 12685058221)) (node (lf 761933) (lf 9003074032256896827400) (lf 761933) (lf 761933)) (node (lf 3457327) (lf 972878680487821360) (lf 3457327) (lf 3457327))) (node (node (lf 10478164998020038606868) (lf 11275534360) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57730333745223) (lf 972862741596012564) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 675618018021261326) (lf 15906709733) (lf 15906709733)) (node (lf 3539291) (lf 1071975467160813656) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 7527046284777389129752) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336231399437) (lf 393243) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912794663) (lf 7969885230639977381902) (lf 6912794663) (lf 6912794663))) (node (node (lf 92919001325703) (lf 13087506460) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189316623) (lf 15033761888) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309182611) (lf 1071965573368102982) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 7674728322658879438870) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854089) (lf 94562832375852) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362543157) (lf 1008918477992099916) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332425) (lf 8707601867903835865096) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211529) (lf 134153707094086) (lf 3211529) (lf 3211529))) (node (node (lf 118207768879251) (lf 7084252365015470014480) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115624304824) (lf 1071941932593037320) (lf 106115624304824) (lf 106115624304824)) (node (lf 12987084341976450695256) (lf 101164465455116) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3408193) (lf 8560181070686570725444) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (node (lf 127004935774343) (lf 7822338305145354944536) (lf 127004935774343) (lf 127004935774343)) (node (lf 121510062301325) (lf 747687708499165220) (lf 121510062301325) (lf 121510062301325)) (node (lf 1621353597059760200) (lf 9932505108) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7453250302387237781643) (lf 963877533110681628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 105565196386356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112149942421) (lf 1108013062084804712) (lf 117112149942421) (lf 117112149942421)) (node (lf 1684411689229664342) (lf 11006246948) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 936828446616682632) (lf 98966985834548) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 516147) (lf 954857684640268332) (lf 516147) (lf 516147)) (node (lf 1008925627905638552) (lf 8560172030501967134728) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195157) (lf 134156257230956) (lf 3195157) (lf 3195157))) (node (node (lf 48932092846101) (lf 864783497096069136) (lf 48932092846101) (lf 48932092846101)) (node (lf 97926090784102505085681668) (lf 1062926485121359884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 747674512547692556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342663) (lf 1062957272789778500) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006706695) (lf 864770297789153296) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468516) (lf 864783497901375516) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7449862215) (lf 972868789379727398) (lf 7449862215) (lf 7449862215)) (node (lf 7315693645) (lf 7969885233938512265236) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835723) (lf 1597512) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987412517) (lf 117661435084876) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 8559928836122088685576) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443449529) (lf 12348489776) (lf 16443449529) (lf 16443449529))) (node (node (lf 46731190509587) (lf 963875879145463872) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362575917) (lf 7896071253637961613364) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 9002947931467330224136) (lf 1728715) (lf 1728715)) (node (lf 3326245) (lf 882796795020214310) (lf 3326245) (lf 3326245))) (node (node (lf 7969822186296669536392) (lf 7527136352371890192400) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 126458200121538) (lf 1044920335231418382) (lf 126458200121538) (lf 126458200121538)) (node (lf 8929278100447367282850) (lf 891789700623810572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3539285) (lf 1098987169320435782) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208417415) (lf 92369916723224) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 7822284264148849655836) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750395921) (lf 882806692436803640) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958119) (lf 130851950936086) (lf 1958119) (lf 1958119))) (node (node (lf 1171471) (lf 98967322124340) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 954858789789138990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 8707538817509052563464) (lf 135804653068487) (lf 135804653068487)) (node (lf 16510730430) (lf 135252279214136) (lf 16510730430) (lf 16510730430))) (node (node (lf 117110136316053) (lf 1008918479804039244) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564735) (lf 963886874261880904) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 78074720927756) (lf 15101305037) (lf 15101305037)) (node (lf 3244337) (lf 972886377069330480) (lf 3244337) (lf 3244337))) (node (node (lf 990878240020267148) (lf 105563317338136) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729796874309) (lf 1098963531162615828) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 107761669537806) (lf 16443613413) (lf 16443613413)) (lf 3440993)))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 125906229469349) (lf 7527055291976643887128) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928551661581) (lf 13154607172) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 7969930266636251168782) (lf 15638257831) (lf 15638257831))) (node (node (lf 92919001391241) (lf 878297595318222876) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026049810471) (lf 11543314476) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327403610181) (lf 972891879123910736) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 7969885235038023893014) (lf 2007157) (lf 2007157))) (node (node (lf 44531361882121) (lf 954857689941966892) (lf 44531361882121) (lf 44531361882121)) (node (lf 1405158271937314840) (lf 783720897994670124) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 12691760790363645214744) (lf 747672313524437000) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326217) (lf 129756331606096) (lf 3326217) (lf 3326217))) (node (node (lf 117657945956498) (lf 94567664025616) (lf 117657945956498) (lf 117657945956498)) (node (lf 1597507) (lf 698139315498287116) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 118756651761676) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522881) (lf 7969930296323065118788) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 94568469331996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 972867689868099620) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638257833) (lf 114359142055956) (lf 15638257833) (lf 15638257833))) (node (node (lf 24740957921293) (lf 11544059948) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737416605713) (lf 117659824472116) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307415701) (lf 5239505895649074839560) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023639) (lf 114360215797796) (lf 2023639) (lf 2023639))) (node (node (lf 114358941221000) (lf 1008905283517022260) (lf 114358941221000) (lf 114358941221000)) (node (lf 1548467) (lf 810743595270570030) (lf 1548467) (lf 1548467)) (node (lf 778323) (lf 882780302345797640) (lf 778323) (lf 778323)) (node (lf 3490073) (lf 135256305746036) (lf 3490073) (lf 3490073))) (node (node (lf 10330573028832560971784) (lf 6420241635954756255760) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 125908377247941) (lf 1107970729880502284) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 7305739392490930634764) (lf 1876163) (lf 1876163)) (node (lf 3457357) (lf 9002947965552190685254) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617368583) (lf 107212047974416) (lf 2617368583) (lf 2617368583)) (node (lf 3154485291) (lf 1008898685977493532) (lf 3154485291) (lf 3154485291)) (node (lf 12322848423588385046542) (lf 1098969578946330662) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 15906726061) (lf 972858891963138068) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293082253) (lf 14227767363) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987297813) (lf 123159664394326) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 7674512142180183867400) (lf 65426780905495) (lf 65426780905495)) (node (lf 135256306548920) (lf 14496235568) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 46732801155093) (lf 112155286896675) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074909) (lf 7822338320538517733428) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 8707836055084459556872) (lf 1810525) (lf 1810525)) (node (lf 3309863) (lf 936839990548758566) (lf 3309863) (lf 3309863))) (node (node (lf 237595) (lf 963849490866438160) (lf 237595) (lf 237595)) (node (lf 1035945575395639430) (lf 1107970730014720014) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 972854493916626956) (lf 7047258181) (lf 7047258181)) (node (lf 3473751) (lf 8707908152260916215888) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1122313) (lf 878300893584719896) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 954848888547246108) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085556881) (lf 891820488761327684) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911023) (lf 7305649325995941199894) (lf 16040911023) (lf 16040911023))) (node (node (lf 96216999387275) (lf 116559508168788) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424645268) (lf 98967321378868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 101164197019656) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8657838145) (lf 118760409858116) (lf 8657838145) (lf 8657838145))) (node (node (lf 117110136283269) (lf 1008922877850550356) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575599) (lf 698136016694919176) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 7969633027961332547596) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 1108004263508508720) (lf 3424565) (lf 3424565))) (node (node (lf 303139) (lf 117657945423896) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 747682760361295894) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 127552879132686) (lf 16443547813) (lf 16443547813)) (lf 3539297))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 864783497632940056) (lf 1466531) (lf 1466531)) (node (lf 99135164195684672269221896) (lf 972862741730230294) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986815079) (lf 7305739393590442262542) (lf 7986815079) (lf 7986815079))) (node (node (lf 79791760533807327459983364) (lf 954852741401444376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062952877763674276) (lf 11678318638) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 1071964473856475204) (lf 5839167571) (lf 5839167571)) (node (lf 15973843176) (lf 891795194289455126) (lf 15973843176) (lf 15973843176))) (node (node (lf 95667176464522) (lf 783720904101576748) (lf 95667176464522) (lf 95667176464522)) (node (lf 3422871575) (lf 918839888374759488) (lf 3422871575) (lf 3422871575)) (node (lf 1777753) (lf 127552476479496) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 135253084520516) (lf 3293443) (lf 3293443))) (node (node (lf 7822230220957683957892) (lf 6346364587667236257808) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 70922862534705) (lf 85221278351368) (lf 70922862534705) (lf 70922862534705)) (node (lf 15101321431) (lf 666609719254876172) (lf 15101321431) (lf 15101321431)) (node (lf 3277113) (lf 882806690624864312) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 8264952076524132401176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912724082885) (lf 15838961772) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 9076770939857856561166) (lf 16577781927) (lf 16577781927))) (node (node (lf 756688309946753156) (lf 85766739353628) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 131403384971407) (lf 98967723868206) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762089264516544363790356) (lf 1107999867945271376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662517) (lf 936831194455736342) (lf 16443662517) (lf 16443662517))) (node (node (lf 10035389090457605750796) (lf 878307492130979886) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12416622761) (lf 7527082324569524437036) (lf 12416622761) (lf 12416622761)) (node (lf 15101272279) (lf 7305739390291907379208) (lf 15101272279) (lf 15101272279)) (node (lf 3211535) (lf 135254426697816) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 112159850332176) (lf 13745439023113) (lf 13745439023113)) (node (lf 1614019) (lf 85221546786828) (lf 1614019) (lf 1614019)) (node (lf 123709958095056) (lf 6125057699778824273932) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260741) (lf 936856483223175236) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074117765) (lf 13087408144) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160359) (lf 112160655638556) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854107422429315212) (lf 1107975678689460260) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960235) (lf 135249863294996) (lf 16040960235) (lf 16040960235))) (node (node (lf 80999653353768227677749252) (lf 13087653934) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 434227) (lf 117660629778496) (lf 434227) (lf 434227)) (node (lf 9003002018649834406084) (lf 7969624018563054534664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896665) (lf 11006902308) (lf 16577896665) (lf 16577896665))) (node (node (lf 14161191059) (lf 918839888039215168) (lf 14161191059) (lf 14161191059)) (node (lf 1564827) (lf 918829986596061230) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 8781541966586139164680) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 7969885242734605287460) (lf 3490077) (lf 3490077))) (node (node (lf 101715094446217) (lf 783705504831881232) (lf 101715094446217) (lf 101715094446217)) (node (lf 1026937276495052932) (lf 738675560569667598) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 7969876222341210996748) (lf 1892515) (lf 1892515)) (node (lf 3457359) (lf 972886379753832518) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597689991) (lf 1008913528579162128) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 783712101901647900) (lf 15772016811) (lf 15772016811)) (node (lf 6510223437) (lf 118757658394672) (lf 6510223437) (lf 6510223437)) (node (lf 1067481769849749676) (lf 101165136543766) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552966797) (lf 15033720928) (lf 112711552966797) (lf 112711552966797)) (node (lf 103916265447589) (lf 918828893258481708) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 82472499068936) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711438234930479196) (lf 1048624) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 117108257235091) (lf 954875282128011340) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559221) (lf 963875879145504832) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 8707908112678497615880) (lf 6241820749) (lf 6241820749)) (node (lf 3506477) (lf 882806686598234160) (lf 3506477) (lf 3506477))) (node (node (lf 1286173) (lf 702645109585575960) (lf 1286173) (lf 1286173)) (node (lf 48933703852103) (lf 882790749048438804) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564549) (lf 7305586271203111387150) (lf 7852564549) (lf 7852564549)) (node (lf 3391835) (lf 9076843038133824847960) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1335429) (lf 1335429)) (node (lf 10773348927599370608674) (lf 1008898685709058072) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13758980235) (lf 82471962238998) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 7969876223440722624526) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740205143287027277828) (lf 1008913529116033048) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1062952877763625100) (lf 13691584588) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 972886381565771846) (lf 14295916691) (lf 14295916691)) (node (lf 15839592656) (lf 7674674279463350894614) (lf 15839592656) (lf 15839592656))) (node (node (lf 9346855575561) (lf 878300894926897196) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437260579666500304918) (lf 116559507521608) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 53332287348809) (lf 9127854088) (lf 53332287348809) (lf 53332287348809)) (node (lf 3514795) (lf 127556637229126) (lf 3514795) (lf 3514795))) (node (node (lf 5838675991) (lf 7526956208386795044880) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705568816) (lf 936833943771676680) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 70925010280529) (lf 90169349013516) (lf 70925010280529) (lf 70925010280529)) (node (lf 3506491) (lf 936849886153408568) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 8265006119719660945432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301381) (lf 16510050422) (lf 121510062301381) (lf 121510062301381)) (node (lf 1621353597059760200) (lf 9002686729286012026900) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9597722763) (lf 954852741669879836) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 116559910174766) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530437) (lf 1062977065811017832) (lf 119311307530437) (lf 119311307530437)) (node (lf 1103514964915290292) (lf 8707908120375079010326) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 114908697059465) (lf 963865988708352046) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416524441) (lf 7896071249239915102252) (lf 12416524441) (lf 12416524441)) (node (lf 123709622493337) (lf 7305793433487435923464) (lf 123709622493337) (lf 123709622493337)) (node (lf 3490065) (lf 134155988795496) (lf 3490065) (lf 3490065))) (node (node (lf 48929945346057) (lf 774711504548495376) (lf 48929945346057) (lf 48929945346057)) (node (lf 1613893) (lf 936833944040112140) (lf 1613893) (lf 1613893)) (node (lf 827427) (lf 7305658327697637818380) (lf 827427) (lf 827427)) (node (lf 3211591) (lf 8707908145663846449220) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 783715955024183312) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 774711505353801756) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449747471) (lf 882796796832153638) (lf 7449747471) (lf 7449747471)) (node (lf 1071986469458493610) (lf 7305739396888977145876) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 95117487743115) (lf 12885450816) (lf 95117487743115) (lf 95117487743115)) (node (lf 1089970077883973778) (lf 14362001480) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002017000365523092) (lf 7231763262812585050120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577667257) (lf 130853024677926) (lf 16577667257) (lf 16577667257))) (node (node (lf 1220629) (lf 954868679756505152) (lf 1220629) (lf 1220629)) (node (lf 855787295240175770) (lf 8265060175009817395246) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827027) (lf 7969930263337716285448) (lf 1827027) (lf 1827027)) (node (lf 3227941) (lf 9002983975657512042532) (lf 3227941) (lf 3227941))) (node (node (lf 828746454143238280) (lf 7084360451406527102992) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 6912925767) (lf 891797947900542990) (lf 6912925767) (lf 6912925767)) (node (lf 1990851) (lf 7969885229540465754124) (lf 1990851) (lf 1990851)) (node (lf 3391829) (lf 1044943973791891526) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10134610055) (lf 10939990040) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964941) (lf 7527082315773431414812) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223377) (lf 134150821412912) (lf 6510223377) (lf 6510223377)) (node (lf 1648378493627318318) (lf 118757322850326) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7527046286980976582794) (lf 107213927809068) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702591025301) (lf 864786797241565230) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 7674521149379438624776) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577847519) (lf 118759604551736) (lf 16577847519) (lf 16577847519))) (node (node (lf 99516339658901) (lf 963882483530252364) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058205) (lf 8265096213702441074752) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 1062924287440945160) (lf 6241755165) (lf 6241755165)) (node (lf 3522863) (lf 891820483057057840) (lf 3522863) (lf 3522863))) (node (node (lf 10478164998020038606860) (lf 94568200896536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 48933166964745) (lf 1044920335634071572) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 91268994875406) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 1098997064925085784) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (node (lf 95119098552453) (lf 7822194189957278826520) (lf 95119098552453) (lf 95119098552453)) (node (lf 59928820162629) (lf 1269808) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927463) (lf 8560181040999756775438) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122371432581) (lf 92369916755996) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026184060967) (lf 95669054717996) (lf 61026184060967) (lf 61026184060967)) (node (lf 8929188018558074372242) (lf 1098987171132375110) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 7969876227838769135638) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898505) (lf 107213927022636) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639449) (lf 963886879764824148) (lf 3825639449) (lf 3825639449)) (node (lf 53332287332377) (lf 738665114269679624) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227913) (lf 135253218738246) (lf 3227913) (lf 3227913))) (node (node (lf 118207768879239) (lf 702640711539064848) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953567420) (lf 1098963530357309448) (lf 12953567420) (lf 12953567420)) (node (lf 12987084341976450695248) (lf 107761535320076) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3440961) (lf 8707755023276515573828) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583082487970) (lf 7896125281440327368728) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 130306155323533) (lf 90170355744804) (lf 130306155323533) (lf 130306155323533)) (node (lf 197919140266056) (lf 101165002326036) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1155085) (lf 1376419) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 12080185396) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510599237829) (lf 1099008061853302892) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023667) (lf 101166076067876) (lf 2023667) (lf 2023667))) (node (node (lf 936828446616682632) (lf 918833290969448500) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 516123) (lf 963864884029227052) (lf 516123) (lf 516123)) (node (lf 778333) (lf 8707745983091911983112) (lf 778333) (lf 778333)) (node (lf 3277077) (lf 135255768875116) (lf 3277077) (lf 3277077))) (node (node (lf 48932092846089) (lf 92368640999440) (lf 48932092846089) (lf 48932092846089)) (node (lf 97926681079912863791333380) (lf 1062934733606715404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 828739301008605196) (lf 1892581) (lf 1892581)) (node (lf 3457353) (lf 7969930297422576746566) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1543577607) (lf 878307490117713936) (lf 1543577607) (lf 1543577607)) (node (lf 1044928033423917192) (lf 92369446305820) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6375923727) (lf 1044926383417786406) (lf 6375923727) (lf 6375923727)) (node (lf 7315497005) (lf 8560181044298291658772) (lf 7315497005) (lf 7315497005))) (node (node (lf 86321394720901) (lf 13690830915) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638464533) (lf 123158993305676) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 8781289765007005958152) (lf 48934106488855) (lf 48934106488855)) (node (lf 15638143161) (lf 13153894448) (lf 15638143161) (lf 15638143161))) (node (node (lf 46732801122323) (lf 963877535526600768) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362575901) (lf 8265006135112823734324) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 9076734907762302648328) (lf 1728667) (lf 1728667)) (node (lf 3162407) (lf 7969885243834116915238) (lf 3162407) (lf 3162407))) (node (node (lf 972878684850667656) (lf 7822284257551779889168) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 117661100425350) (lf 1062934733740933134) (lf 117661100425350) (lf 117661100425350)) (node (lf 1876069) (lf 936825696897597452) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 8560262142076933308496) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355901063) (lf 774708756306296856) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 7896071240443822080028) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750363153) (lf 891813891691561016) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911023) (lf 134150485868566) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 105564391891008) (lf 3154255887) (lf 3154255887)) (node (lf 9002857885867424759956) (lf 963865989043896366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 675614719486377992) (lf 122609976533143) (lf 122609976533143)) (node (lf 16510599358) (lf 12349079608) (lf 16510599358) (lf 16510599358))) (node (node (lf 99516339626117) (lf 963886874261880899) (lf 99516339626117) (lf 99516339626117)) (node (lf 532543) (lf 8265105227498765598796) (lf 532543) (lf 532543)) (node (lf 15101304989) (lf 6051171644292049518604) (lf 15101304989) (lf 15101304989)) (node (lf 3309873) (lf 1107994367903711280) (lf 3309873) (lf 3309873))) (node (node (lf 990895282651873428) (lf 10201137176) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535120437257) (lf 10066550806) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 108861181181966) (lf 15906676933) (lf 15906676933)) (lf 3473761)))) (node (node (node (node (lf 1597579) (lf 3178869) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 7822203197156533583896) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344827939109294114947140) (lf 13288824902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577847527) (lf 8560226076996030562318) (lf 16577847527) (lf 16577847527))) (node (node (lf 684626317392527492) (lf 810737553593761820) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 61026049810447) (lf 112161729380396) (lf 61026049810447) (lf 61026049810447)) (node (lf 48933972254741) (lf 1044949473161969744) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679221) (lf 8560181045397803286550) (lf 7852679221) (lf 7852679221))) (node (node (lf 44533509398541) (lf 963864889196724268) (lf 44533509398541) (lf 44533509398541)) (node (lf 106115288703145) (lf 7527055302971760164908) (lf 106115288703145) (lf 106115288703145)) (node (lf 12691792317210304249880) (lf 828737101985349640) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3457291) (lf 135253889826896) (lf 3457291) (lf 3457291))) (node (node (lf 963853893275631750) (lf 95667175669776) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 565315) (lf 698140415009931276) (lf 565315) (lf 565315)) (node (lf 123709890961617) (lf 127552744914956) (lf 123709890961617) (lf 123709890961617)) (node (lf 3547567) (lf 8560226106682844512324) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 123158389325859) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335525) (lf 95667980976156) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898132676) (lf 1044925283906158628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908965) (lf 118757188632596) (lf 1908965) (lf 1908965))) (node (node (lf 42333143965709) (lf 11543273516) (lf 42333143965709) (lf 42333143965709)) (node (lf 1369129474381430828) (lf 123157382692916) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134704738771093) (lf 76974940848136) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781975) (lf 118758262374436) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 1008913530995081268) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 8264952088618760306734) (lf 1548459) (lf 1548459)) (node (lf 778267) (lf 7674737322161552801800) (lf 778267) (lf 778267)) (node (lf 3375389) (lf 16375611508) (lf 3375389) (lf 3375389))) (node (node (lf 84122774184073) (lf 6641602564839673528336) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111747289221) (lf 698139315632504846) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 7674674273965792755724) (lf 1876131) (lf 1876131)) (node (lf 3490125) (lf 936857582734803014) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4764852231) (lf 918823943845543952) (lf 4764852231) (lf 4764852231)) (node (lf 11745468587) (lf 6641602571436743295004) (lf 11745468587) (lf 11745468587)) (node (lf 12322920488879407054862) (lf 1107976778201088038) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 130307900154029) (lf 9076897043945958047764) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112710479126669) (lf 14228676692) (lf 112710479126669) (lf 112710479126669)) (node (lf 93089501971846011145191444) (lf 783720904437121068) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151174) (lf 7969660047360073564168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1108019664322756792) (lf 15570108464) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 46732801187861) (lf 112163272884296) (lf 46732801187861) (lf 46732801187861)) (node (lf 499765) (lf 8265096207105371308084) (lf 499765) (lf 499765)) (node (lf 6510321749) (lf 8781623031379431981064) (lf 6510321749) (lf 6510321749)) (node (lf 3326247) (lf 8707836071577133973542) (lf 3326247) (lf 3326247))) (node (node (lf 221203) (lf 7822338300747308433424) (lf 221203) (lf 221203)) (node (lf 44535120453701) (lf 698140415546802196) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 1062926486464200716) (lf 7047258149) (lf 7047258149)) (node (lf 3178841) (lf 9076843033735778336848) (lf 3178841) (lf 3178841)))) (node (node (node (lf 40133852209159) (lf 864780748853870616) (lf 40133852209159) (lf 40133852209159)) (node (lf 90673421238057828838834188) (lf 7822338307344378200092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027432081) (lf 936856485035114564) (lf 14027432081) (lf 14027432081)) (node (lf 16040960233) (lf 7969732112650693017622) (lf 16040960233) (lf 16040960233))) (node (node (lf 96216999387271) (lf 117659019796566) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825623079) (lf 918833291304992820) (lf 3825623079) (lf 3825623079)) (node (lf 9076798002144061571222) (lf 107761266884616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 127556503011396) (lf 3162371) (lf 3162371))) (node (node (lf 6641530511650192507012) (lf 1008923977362178134) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1581247) (lf 698139315229851656) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 8559928838321111941132) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 118755846455344) (lf 3506485) (lf 3506485))) (node (node (lf 319523) (lf 123155503644696) (lf 319523) (lf 319523)) (node (lf 57730333810761) (lf 85222217875478) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 135249460641806) (lf 15369543845) (lf 15369543845)) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p31298 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x107489b51478eae0b028a2c10b05220b028a1c01b021545060e4913f807e028a891c5f1224544f62c485a6a24712f48914789907a1e2419c513b86fe0e5a0d5c13f0356127c01c8160a24307fc8905139839200fc04f504d84064132268c1bf01451336266854909a10f1e1d383c68ee315ec0fa47578ee21d5a895c3a722550b9617482e5069d44de3228658a26b0bbc0c151338c360f6a898c5c50b8e0092897c291020944b61d485ed2257012421e83c4887710ec216855aa25313c42ad51278d6e1752412c2030475023e4158824811b0234000808ea24b0e7c01783b8a2470e9c89150c584ce0d3a3d1d0c50f45448e02683c6a12718748495121852a08ba88fc2910215447640086329017202c3af511b897a060288cc551087d445e85a8800a22b0a5c11750b9873e179c24e83b88a070ea485c45018a02153c281511380f24182888c48b09fd443e34a85fb0ba9443624f83b8a21717ec25d90baa0170e9c805480b8f22202c31851098c2613741e95107a1d6016c40491058116440e3f7871aa203071403480a2a1ff00f409590e0a15307f485450fd801a00240cc50fb8012066a1eac3a907a943e612880a4a1ef01cc1ec42fd8d7a06720bec21b02fa0be617e833d05f143d62b985870b45413603c904ca1e705c42bd84ca9c7f13b41ea4b2386b20d8c59141a1834238dc0d98eee834306c40db8e3e833b068400a819c9e7f3cfc76382dd1c9143c666c8d0b05ba33e2111c201008e088a877c14302fd43b641b8765903a1d92875c6090c6943a62ff822a896b12d42ad50e793ea0c544f950e58f22202a108c1fd006609e410850e3828606123aac63503fa09e40198754a1c302bc076423d8406189c11e45ab8656029a2d4c5ab0a8e16a20fcc1e103f1437e1958390a1bb02bc07550db83ca0784075448d891a1a6a410c82d104143660578102a1af08141308024a1ab0df41c850d3802e1752868c3a100ca0f4a411c7511037206c41150cf86820d3414250cd8406188c2ea50cb82121c4a274c14b09d2125a864c0670271431e044874d8e9a43164168714a18720143bac8270ee94306319822f217f0424400477190561dc23d6c7ad10561c4a85ec4a5106a1f4641487d0a1770e9c85cc043078d0ede1cf83b6a16f1d2c85ac82b0f5942ce00180c8a16307f410850af80d2027a856c39f0bba0fd41db50ab8e461d3a854c2d70bbe00dc10950a78bba0fe431a50a5a14a047c0888df8a14b35d408c8d9a81e710242b0842081df03bc00580f2a13b42742ca47e386f21f8a851c3630cae1baa850c3590ac6160484fc597213b0e3484dc7f90ff61e6a1cdc589073542662af85150b210e6e1bf86f8831307742ca84a103d9060e0c1800d03110e6610080410bfa0bb41258228814f0e6c19d8398814b029c00480a48e0701341e14701800e1c0c380464b8c96104284bc0b1085203b21eec07707b91cee35b86f70a9e1a6a27cc8290e750f761d484f90c4a0f7284ac5f10781424e10182470475423e02d811b211e3b62848c5df04210f6e1d483daa11f046c02c805320c23b22260c4b30982156a846c6050c6d422e2bc8444a1131ab436f47e386b20e32382c7050fc614723c3c81b0f0d0f5e1d483d6a10f0e9c100804f00494216245855aa0e341c428e5083a0fa18d2840c25f05091cd64168734903320ac40c507f97b2156a83ed079100541ee2ff804f07891ea63f787a8a0f320b43a65077862a28121ebc4ef07ad41d630d906a87b713bc1ed507380960bc40c2475590160844384c7090ea902d60f280b4a0e3201c837c81b0fc541b61d483d6a0d70ea41ec50698c42419e31482aea0c30ea48305065a0762f2a831c6270df5418631483d8a0bf189c11d505d840608f27fdc14303311f0e2bb8ffa82f30dc40fb41738f8620f43f8416982f205a4012416782ce05cc012505b84be0aca0fbc57b03ed41662bc84c8a0af0ea41ee5055875218a41ee504983c24122829c2030c5208f2828c36b072d1e963d28723904e1c8a823c1e1208d204641e87c28f4f05843d3873790361cda3c0c82710211c463888780a09f20b43d1504d8c5208ea3ebc83d0fad1f1e39787f28e1b1c343e3476390661d8a825c8310fe51c2e38587daa09315f4823c36b03f141163d487ef0ea5410e3d1882d0fc13ff62be8ffca0831df44148742a07f18d481ec7a3105a200a81dc1e5020540e63be8829106940de12f82aea06b3fe441c5033816e1944816432186424002818c0e303f140be1028207069d40b612f828aa057019c050800b020540a6809838a8e831e54397c8330e811c3e387872ea04f08541b68284a04b0b8c811c7950ef720cc3bd502187560eb42ad501f858e0b8a80ec1e103ea074405b807d0249406e24384e2a0330ea4310807707b1405e12f836d069d40560ee857103d9404e4188794a0230dbc0b7859aa01f07e40fa836f030940362b886e8a01717ec1e350098e9604264158756820f041c00981088f3b1c443ce476f8e221dba3b6c81d0ed91da641e8768a00f050c01250058916132a418c8331061400e05b828aa0030d9c1c84fff86da0a1a7fec1e101ce3fee1b881f89ff31c3c3a34ff783ba02f40f7872b824e1d04419872a9feb160c2cb41f783c205c40fb459b83c207da2ccc59b0a6e16621c7c377071d3fce327834d0ab5) (ReplayFast.packedGroup 6 0x468404452298c120fc4016864d8bbe487a134c64d04d1489e017808aa343440c8d052258bbe181484191e8a1cb43948b0c02900aa4582911c23f2099488602783c6a43f4394044521d89d6139c2ad47378e6e084a90dd1031012423290cc5dd2421485e25e8702a42b17ac1db90b1082609ac87052138be21fea262c04d09891fee02487faa4230ee41db920f8ace121c906c4230f7a1e32905c243238544563089114a41309342f9920785d608a2902c07920e9480e30887eca3f30b648fc520180ee41d28ffc41323fb17ac1db51fb8c3643da8fac6110052043c8fa51f98bd2084a8c1c5eb2305193e206864e8e6f1cdc0b051f78c22016408b91f5854647ce04490cb045d47c603a91c2a3df0fa431950af838a42ba8f6c419161940fe81f83b6a3d7019c09580af225d47a601982732161479e01c82d704254796020824f2201478e277918aa3c317f411451dfa0fa18da8eec2c1218618da8edc54709fd47662db906aa3af0db481651d581c2110a8e9c1950299474614a8af0a39f01a40e180a2a39b01ac8e151cb807617ac8e382d723931eac3848212a38f127c1dc51c5a1061f9a8e1c61d104947062ff8228a37f0d1414547b18bfe089a382d15f09ae1c143d851bda15246ee2ef9082a37301b405051b7a0f2200c31847378e6e1d428dac043014146ce0b7836f0afa166a8bac03b0bbe18cc401904f20f20edc858841304d643fa85fc5df0c69152e01d83b9042612648ba44498c1642fa221c4430a9611228d8d12f0036067a897c61500ca0424897822ea35f0aa4818c62320b93a0615490309cff39fc26b8e80a07b40f488444b99006413c23490ac896312e4258515f80c6457a8d6c5950e661fca7a5c2670ba939f67a58e7ca3571ab426347a58bc602ac01a827701921e941db50bfa17e456a31cc63922b546a682791a7900618da8d2c80121d5468e32387eaa343202431b4639821218e28cfc16b029946762ed8634a21300d4884519b8bce0ee28ccc18f159d465e0c783d2a32b177440e5193808646462f883c49d833b0475e4f5186d6166a740c4dd1ea139fe73f84d51d01398e7318ebaa31f092403580a0a31b14c41e34f4b89ae13647a54639900218de31c85ad0c6d3afe09f803101561c02731cebf09ae398a262c4c52015462e036906ca31301b441e518788d626ea05ac40f0169461661d855aa30710641db503da07a443a85fd0bf221d45ee88785dd0072200c82783b8a2b701748ad51558c1608ba887c5dd0c6544363109056a213106485651078dc61a5437050c18bee0f12760cec107d23aea066c0cd004942862bb81f4a123153c26550318c4608e2807c5dd21d53fde2ec8630907b186c82b41898aca0622419c06720d520b61f8910690571bf4850482983c2403a413c3611fed207630590c08fff176431947fb874e45ea3fcc3ed22a91fbe02a915a8fdb016489047eb874e443a3f4c3a122111f9e0fe909081e7119c07941ed83ba07b23f2c57d2061083e0fe820e841b07f4106421383fa084a0f7c1dd03dd07c60ee81f083d307740f441eb83ba07aa1dac39f07690eee1cf83ba87a70e841e9422f83fe08ba3cfc3f9221905063cf81408e931e7c3a447318f3e1cc23e9c7fb0ff11efe3fd87d28f231fec3df473d8ff61cf238ec7910e391c1e3f787068f671fbc3d940ad903a02b23dec81d0f791ede40e87b68e5b2074396477d90521df2399c8330e651bfe41986fe8f7720cc3dd478b907a1e2a3c1c83d0f051f2e41387ca8e4320b439040079056001a2dac7ff0b6915163f685448f1f1fa42a2478d8fd615123c5c7e50a891cce3f3854486731e3c19c471f8f1a0ce237fc78b067105063998140815b1c7c05640078dfe001a383c707000d1dc60f08770a30318841ea50f58a4243d287cc1cd21f143de1d490f6a1d3080487442118bca0842274c3ad09d1192e1d5864a8e070e9c38143d780ee0f5a84ac3a721290f6e03b83da8f8707843e1414d83c60532134c20504d108e61018238846f080c11b4411875610420f9c1e103e507d60f081f483f707840fd422b840208aa114c201045108961008224844f080411343c3874e0f0a1e4c3a707910b3e10382ce892f0eb424b500d86ca40321e2c3a707890f061d383c0a2ff01d482f509380ea424a8bec07920a541ee1d3907aa2f710cc1e250a7891613ea147c3f9214d0a26144833f051d410e85c90430a3d443601c910ca2f301b48bbc62120d544ae2fb912a8e8f1d1c19c87fb0f1d08ee1018623047545d61688184a2e71fcc2c9475f8f221d7a8b8c54909f543060ff8297218145be0219100a14f00e4853903d22191f6e2a287db09c545b685f8634a2d7002c08251698406189c11b505f8406417a71fc6251c7d459e3f987cf90661f3a8b2c2d102c144361cf85dd2219458e3a08388a2bf0e848af505580ee4152261c07920a912d626184b487730e7c1dc5161821e02228afc4d707a544560ff9114a2bb15143edc7db10521fa28adc60b224145662ee86050c65455e08d8088a2ab176c87550e58e3a43943195153a1ca1c728a8c7a3011544fe0e3913ea29f432c042512989ea44a238dc71b05821fbc3bb513380ee44ca258c4b10ab545362bc84caa297186c1ecc3a900da0f62407c82d101d452602185f1217614c4051472590561c9289bc2770bc6)) (q (ReplayFast.packedGroup 6 0xa2c9928c59176e19a40f283a70752321464980350c2a019420a8c4104e617ac85889090e95105662c83a91926019430a83a7190a00d42de81e5044e08ac20a8caf049e2e4c08d83e501121c4c484c109113b4484117911f17ad105662c83a91926019430a83a7190a00d41a681db03c20d1c1f185dd17e232843d487b307720edc88483d30ace105424385850e661f1422f80f5052a0ab444e80c512113286032861503ca1d74404915b045e47bc5eb8291194232de097810097e30e9c64283a919260f8c3168c5900ca00d45c9825902360bac176808917e232dc38a904f23354c962ac81e30a9a07941018025074e0ea42de8447265a2edc6428c93006a4c9462082270482090c5c98caf02360ff499ac05b0c124cce2ee921ea64b0e9c6428273123610646509325265f1a0c65753258752324c1d3932519094cb62a68559074e111c1d4932d04ea179448d932f17562eb401d9333176618241f191c4a66715342ac83a7088e09d448d932f1756105c3418baea65f0e9c019841d083631fc99793318d06320a997c27507520e9c63e85e50c1246dc3f3532d8b7a0ea41d3932d04ee246c20e8c3918fa089c12082431716320c1f88916a65b078c0f08bab175a2e8c2f18227047e09041218ba916f62ecc01783fd00b6182431988031012413c88183b9011612640d281b103022e72995c27517454ca60f281e3210e2eac3028203044a00941d485bd175a089c1f18459048218cc5cd8b7b101200bc02d9103011217f6086903a844b07940f190871756009c020804b16f62e741fe917b0c66128c4048bbb220617f499381b1175208fc112532783ca0234138810d02062e6a992c3e3122d08961768224a64703140f753218cee41aa98fc65b0cc2175298ec4670ac203140f7927326254c6e2fb85f5098d4c6637e856320521baa98bc20504060ab298ac56525214be617892f884cb0994159443f874e0eac21f53138ac24b4a3eec45d0e1b1c343ee53118aca4c22987c56526121f1c2ca530d88de160c2b293090f8e165a398c7310ff94c2e07181faa5d71494975530986c202f40f753079f3e35441f28fb8a60b12f422045a38b0e149c2d15303890e143425453018a5a16a297fc16f05f14bc61aa82b725e14bf604e813ca5f711fc22152f98bfa08aa97bc6bd0c861b8297ac381056b1af42c586f685630ad41a282b0a5e705c43b852e386de4b8a851c561252e428a978c25d04f94bbe243878aa5db19e497452eb82e21322906c56724194ba61c086f8a5cf037c0fa432186fe0c82966c6a105c50a8619682a0906b4b3441a52e588fa16a213dc0b704f54b8e0b781f28edf0a943b7845ea543053c950527b86c249ec350874910764b6a970c1470d2e125a96fc0751ff54b762fc8224a09311ec2ba913c8ed31da4152477981be41222a0c2e30ef21dfc3c487bf0a8212a296dc6570ada1bb296cc5890b494b5e2b690a2866b0cd417152d5813a0cbc321825aa5a7102421152d18aee4b3e2c484810b4d4b363e884a8a5971c1c2da52c98cc619742ea52c78a5a4a7a962c35f0d421ba2955c37101ba07cc0b1816d0122027486b92aa819f036406752c38a664a7a067c0cf00494b062a88444a57f17dc1e352bda0261baa95dd26d083d4ae6204841ea56f05d426552b5858e40e61af90390dd14ace2fd83c4846f188c11b52b18cf20e04157807105654ab61b892aca55f1d243ea52ad8aee49a2955c0dd03e60a2c142816d255317e411452a786d244ea952c3650ae2194437552a3842a0bd2950c69d05ed4a7e24085a8a53b161c29485a4a537102422f5299865a029a94bc8390fa61642938c24b24e14a5633280e105154a4e31283d4a52305640f65039a0720b8a947c349050d4a362c49276a51705ec2cd52898646029a943c7d109494a162c385270b494a0e1be8396a503063c1e684e4a4ff15dc7a842d5858e1e2213fc2d504fd49f69398420a4f70d6c2b380c502be07c293bc52d24ed49e629792778ae6169293ad27303e11dbe3b787c8a4e71ef43a252718082028a937c62507b149b63c88838a4d710442ad526981ba07e2933c72f0e71499626584c724c7013486050478aee411a3d6c07720d91c7e02c83ef0c2a022c3d683d2861717ac8f443078be60104113427180aa0454042426d8362479c3a6808c815b07f41d087150e2641e485a90b107a609c4136830b060e064438f8701081602b2803c06f200d4986090808ca4bf1854117525da3d2046c863525ba20602320a2c145059d496603891aea0e712fc8395257890e12928a1c06f2286068a92ac02d0236431c918508f8116423c046476d854a1db438f52538c1642fa928c08922062024875524f870e029c582524d8b121bda925c07322ed45468a890b8a49304f44dc518d8be6013c8c6519b8946466a3c6d04f00b207fc01785dd0e020ee41db840b0ace117c386878ca48f17fc3fd4e8180e23a023b0c60b0c690a861b583908537177c01680550e2a1c4c83c81090fce084c3f79155058e0d6c14d82a10f121d8413e524580560fec8e35243880618da920c2d7041948862ff9220a47f17a416e8085247b1d341095209809648222a5c5eb0a9548ee09d80eea4730e1c18e5237809617f41788228a46b1f6426f523380920f0a918c5df23d148be2ff804f079148b68d0808ca457) (ReplayFast.packedGroup 6 0x47a43a5875322064ca499d844508360e8402d925d010a0f941f58c7f194a013417d8beb05ba297c59380bb02a2001a20dc5590a9a111499485e523d21d4c881874f0e461d2c0fe811b04ee01f40138341069a0a2c6248085083604dc9258c970dca326a20dc02703c2270c4c9884d08362e4c05d804d000e05445f54c4980060154064841b18914cee3418224a65317948f4874f0e46046c13b802726520324001925d0d06046c13b807d06820d3414585590a9a11144e1813724961b44996d32d191a1004647532d87d60fbc64e5329804e4ca4026841b082617948f487532206425425d868317d632740d9908f04e20fbc624cbd124963232407c22504ee10541a0834d051615640f1854d03ca203c9968c49210e012c10d824d088e2fd499d841d18ea313c18186c519154cee0f08a63164e15342ab933b02be2ce436884c8a6772f9c3688b3307f62fb25fac54d0ab2111c0f08557099e4ca45938a6316721a840af8bf4989301f412986d31892311299cc3b7266f1e8c044532d84ee08941a0834d051615642a6932d0d06111475e841b15cd31263728c48a65b09dc1128341069a0a2c2ac81e30a9a0794843844715ce4ca63418b92901f046c13b807d044a0d041a6828b101e3a044d78683026d203e1128243101e32be0f28b298552042a407c225023609dc03e8683101d1e9620e87a4901f0d041a6828b0ab2153422281371d7a106c4e145fd89460b745944225869a0d1c11282b3052210541a0828b03ca17f49948027195e203c5bd804300822eac5db8ba30bc60b04858932ba0f21dca407c27705821dcc4079079226e0844992d325009e010c5c153259716010461c4caf8ab215345dc8b9504ee010c2238c87083a2b9c04c89c28bfb0d341a38225055e0acc1488415004e4c945db8caf0bca42c43a7877505820d341a385fd05654c961a68347044a0abc159841506820a2c2ac81e30a9a07948438447264a4ca60868102a64b012c0f281e3210e0a440139325265a4ca4995827705821dcc3bb880f220644dc0428be7034a069c997d0fd18014cae5d583e526554ca60f281e3210e022438a8717209e1dd4160827717562e742f1924523362ec45dd93290da22eca996c2911772321c13b841d15ce090c65883fd23b94c960f281e3210e016c9959325196e3252995ccb717594c9613b82c10ee6203c89b8c7d196f18a487b4caf804e15642a9854d0aae2edc5d18c43023632bc16087730eee203c8819137187201345f19063010a016c65b506383c606940d38b1f83322fea112c225163e304265bd0f7230932be30186290c3a30ec61f805b0bb20fc490f4c93a2a6022258fcb1f044a30a45db82110e9e1dd463581e502162f1258fcb1f082a08946148bb7004e2e8c5bd85e521621d2c0848c93174a328602c911499272e8c2f28027216241e44018c931766187482e4c938c0a18cc1f8917d17592c7e5d0854d0ab21054021844706820d341458225185219145db81e5163e1794108874f0f021dd489b8659172631ac65b8bcc98d70a6408882c0963f010c0f28c39083a2c7c5738299013204045e34c4182a21c1a3abc10b20fd0896614854d0ab207940f19087088e10540258041004e0d041a6828b0eae31ac5d58b7b173a178c6208ba50472180c30e8225176531ae0f2827718d6107458f8c930216246a649c553068e418c11c4c6b84ee2e2c6358c4f047218a430e8c7d19060fc45724c6b852e2b7a3abc04b008207940f19087004e086c635827719262e2c5f3811b1942313c14b861100b20b043ab822e994307940f19087047e090c63a8c830362181465087ff22a6423a650c3f122fa31f2649c27703c210742f19137163e298c5938815052e1ea41db83bb02be2f945bf824307fa2fba635c04b008207940f19087004e2eac5bd8b9d0bc631045d28243176618141124c4183ca0a5c3088059045e1d643ae904f220649145d8810b173611641388bad034e0f5c5cf4415882a2f5e2a983470df12ede5eb932b176d2f5e13982771881246e48d8299052a316a48dc5590aa615342ab8bc9052e41fa48cc1e5021510561a0834d051615640f1854d03ca10546358ba7123630dc13c891917ae111a48ccc3704f2078c0f28919083a31841d380250b7e0f1248dcba718d60d041a6828b0ab2078c2a681e50402421c44e8025088e31841d4841d18c6257c1f183e518d2093c5c348c1989e0a545e6489d83c6079448d4415882a0d041a6828b264a15640f1854d03ca230413a8277174608048438025088e2eac1d48bad113a2e4c5d78c8587be257a44ec27707522eb40f281e304ea2e8c8438bab0a9a15642238ba5069a0d1c44e82ad17360a5432b892c913b019430a889d16f600bc1f28c5983ca042c81d8291021a47ca5f8d0cb0111246e11382010b7a0092460c341069a0a2c460491983c6079448c891b00492e4e5c9841b082e2eaa5c9cbaf083a31fa48bc1e303ca22745f8802512362e4c48b4bf19232244c5c9c465184123060f181e511822e4a5ebc3a7172722f401249098b6218c244ec12f207510561a0834d05164c942ac81e30a9a07945db8c59082a009410085bf0b8e31044848c8520d6324c1e28445113a1d6483c9231265d242662c820118822edc2e3830b0e96042444e906b192522760f2861500ca227220ac341069a))) (q (q (ReplayFast.packedGroup 6 0x106481e87ab12be2c3453d86090e3a009410d908f00962d640ac8be88c072e040038c1700a2299c64980290ab2078c0f0854d0aae07941d48603193a2c7c61e8201210e009464084410096442420c84c917da1eac53d8b7302b61c748474b1fa4aa489402c8055195a31546578bd28c07001c60b80511702299c6498b4720a630445338007182e2e040288c9321722d1c82983a903c607941009087004a012c3018c8717ce2c7c84645c98b92199a58fc029100620248279103211e08940d2933f17f5180e1d480290c06200c404904f220643bc884908f044a069499f8c048c07456488786030c0e2c7c65d50b9968e468485c50ef83c607941009087004a012c5f5910917cd2fee0f181e517f630148439109180142e6014908f22c202240d2805900ae4cfc5fe8caf1785414e0148273246249543a7875300aa015c3ba91030582423c14881a5267e24645e14c93968e2ec46499053174600b48d093270112069402b90b8a0a7324c1d481e303ca08042fc9087004a2eac013804b173a414c9938225034a42e699f8b9ea0a71c54881904f1012466c8ac910f17762ee4303860b0c8e2ef45d286952199324e0f181e5175a2e64304805b210e2eac606c02f26652d1e090811b175d299e5c08c1714ce2d1c08d8ba0968f001c3408c170ab2154c2a68557168e2e646069185244a3252606c02900b62d34044921b18852e665d18bad169b016c9144b47800e1a040f181e5210e2d1c5d58bb9175a00bc8ac805b19252d1e0f281e3210e2d346438c950c122d1a5a6c1e503c6421c3028c1d168f00a4887880922062c76044805b183d299e5c0862d000e1a0460b865114ce40ec60b834d068e0acc58e89c720a6246a58ec11502362e6a533c34d03c20d1c0f2848108fe41ac8728629055e042c48d8a6715e22d345a382570436085c59e8b1d06ba4c725cbc13d20752e265c68b9508962e3a5c2c06510392c7e276905680a3305c0f181e500a22c7c5bd8b8b210e2e145c14b1f982e2c7c5d58637023600a4401880920f2440c918908f011230e40db805b00b231d463e9223189d2c7e60b81e303c207948438b1f1746177c01686371006202483c910304264c9c16881a5035e06cc5cf8b9d009a43ba58fcb8503ca078c84391a10052078c84781a5035e2c7a5c2d1df24612dfe046908f02422eba028c051182d0bbe02d83d280a346845bf91a7235200bc2ee83af0f3e0ee485c849918320bbc08d908f01120694028805903c2317489a8be480a30bbc08d808900b6423c0d781a503c607941018b85047e2e245f4805126852e260f08b8885df07845ce8bbb05de060c0d281c10116015c5cf4b8583c2046c8478089034a06bc02d8b8517134b7c0c182ef18192e168268be896ff469c5bd8b8916fe180c30286070c162e545cc8b8520be417492c823f05222df45c1811104e647725bfc0350bba078c0f08635051e200c5bf904f20f20ee485c830b09322e5c5c182ef0096061a8d3c5dd03c607848d38635051e200c404904f20f2440c9a08b7b16fe00d418583b921722e0c24c8b9700960bc40c351a7a34e182c30481e303ca413c83c879f0c6e2024881934116f62e345c28b7f0616080c5c1804b26870ea40125341805e06dc8479326a67f078c277819aa67b17742ef8c61009e30da99dc21f05094cc62fb932988620f12992c3f520794c8602d9131836e022a872c1e303ca44c25facbcb08b231b25c9c4591795203e4078c62967317043334a638d0a001a4e1cc6308963192407cc65089a2f2a3aac74d010917f64078210800f001c60b4415823e10644e14007800e309a112c057034e0212003c41506820d341458225000e298c5fa85570a9a010c01f84c90ab2111c2fe82770eaa107459c8b9317da43948bb8be89727127c61147558aae1534021803f099209dc9928c810eaa31fc5c9811f16662ce44e18519012e28523aad17718fa4cc42f2860907da1d52928c0ab02220322872c5590a9a0ebc1f0844716652fd60038b8094c70d041a6828b082a08940038b810bfa010c60e854d0ab2010c223803f008209dc20e8a6317e9326e311932104712fd620e854d0ab2111c1a0834b22ee2ccc5f483e317de1b4417d8bf494c745dc5998a631893307c1f18c24976f2b9c593c0991386047c6104a638086010401f86d103c2298c1a0854d0696155c17d84cf164e057c59c45fd804e15642a68b7b0086010401f844717562edc5d18c49176617f43418b930da22e745d5854d0aae2ec4264849f167117f65ce8ba317560d042a6834b0aae2eec17d84cf0bf931262f187e720f2200c8bb8bad07c643aa003c0071741106e02d81e502160aa45d2861518b1001e1128415004e046c20d8c4900b6001c3d28bd512320a441548c570c2a08bc62c875907ca41e46418211009e30fa3d2c05b0bb20fc4928400780b60e8408d8277004e02ac64d87a51906013c0268c3f17de07f4108874b0e9e1d4c00387232206031c0a880848f4b046c1f287a4993717641f8860921c931260139177023609dc6488c490eb21dcc160829112322f3c8ad903118a131262ec855903c6154c2a6855703ca413c83c8211230a421c63e841d07fa0eda426cc83189e01643058c58901f1d4c881908e8837046c13b8225082a009c1a0834d051615640f0854d0696203c10481fd0bca) (ReplayFast.packedGroup 6 0xefe30a8295179a0f7c81e8bd4843f24b420c844d1799032e2268b9a818f30840f281e3210e15642a684410402000c020802500a22e840f281e3040201040129087183a02e620c8c8480a30ea460f4003869a0d1c0f28a63244a000c64680cb19460144157810b08b22f42028ca6300062e3c9128c8d00b629ec60b8b47175e014410f834d03c60d040f2820301720a1475e8273077e091c63c85af018e00941d38c7f07ca32b2063c05b018e01341f28c7e8b5f31e45f5913508371d5492043bf9d7a09cc646820303c6154c2ab81e511de00941df909320be14146028ca709ba2baa1dfcebd04e6323402d8341069631e4063932d0da2329417a82d915c1031e139808924ba1c542f5907918fe49048a740b9982e298c0289225043e1874065834d068e090c11c8b970565000e4dc8a7b0172305c0288a63244a087c003846500060efc20c8bad08362572001c0b9137229ec2328c1714c62d1c0289225043e001c2ac834d03c6154c1a3854d0aae07941d390870cfe257438d9185192a09cc2d7844f0ee61ddc5e7872120f2440c085820d01122dfc15780030406031c0128159009a2fa238dc5590aa615342ab81e500b6112c2268c4320fe09cc085808905221c6a4aec95d175929ee0f181e516fa421c65d40b9817226e69128b8d0196112c5ca40cb982e001c0288a63244a19fc10f40b9800e305c0288a63244a087c2ac81e30aa615342ab81e5168e02e41f583f7265a2eb463e9123210e2fa48c28273019616bc33f8c948b5f079463582c1223e2f3a065c0290ee61ddc390907922060324065820d0006056404240b9982e298c0289225043e02e42d78bac92bb112c5dc441b889a106c5cd45af800e0ed622591de8173305c0288a63244a087c0038029076a42ac05c83bf98fa19fc0aa40b981720ed41a0834d04120a1459983a706820d341048285182e298c5a381e303ca0efc012813d10950efe1a0834d04120a1460b802914c62d1c91281e1009a0efc4e08a61166a04dc2d78be902b6057c046874d041916be014805b0896497404485ad0e2a41e41068c5902be2f948d78bf2876b305c5318051244a087c00385590aa615342ab83b5230a112c2d743b5817200a460b8a63168e001c0289225043e15640f1854d03ca421c220895d161a090c628805901121c5438987210212494488a83b48eaf321c3ab8bcc92bb016c53181e503c6421c05c8029182e2d1c0289225043e001c044844b0e2a1c5c390877524a225741dac243076925762ac8a630a9a110460b81e51372451409b47579d02313a1dac67f0ab20d342a983470a9a155c0f282af0ead05562258c8681730ed438981090e2a305c139802914c6001c0289225043e25740aa844b017216be33f8c428173112c1d0904f04d600a42ac81e303c2154c2a6855703ca421c220867f190e0edc2d685af0bce32e42268b7b20fe2fcc62c8c5b048602e20aad04f04e609ac2ac81e303c215340f28c3b210e110463e867f073e0edc64a85af0bce445464b8c5116f6090c5f480b994b202e40aa495d982e298c5a38051244a087c2ac81e30a9a079402d805918a230ec8438243088249221dacc1704e609ac5318b4700a2489410f83b500b6016402b8c511876300c121889d2126012c63b8be9036202321dacc170052298c5a38088843f15640f181e10a9a07945d98b91193e32440148b4707d60e8402d9229043e09cc61f8201210e11046418a7b12ba257c05c802500962fbc0aa8715010e06940d3906682ab413c38081550769087e5d98b91193e32445a3922900b60fac014855903c607842a681e525f230fc10090870882320c53d8b3312be0094025821f17de2d640ac815f010e1e8c1da52f9a452016c1f5802903ca112c044925d19621c542d6872124a22f5462c810b0552315a914c05b07d600a40f181e50832320c8438c3f04e6022438b8775089a45145ea522580a241d461250ab87ee42ac185521b98ea06dc64051df8cfe2ee28d4c089219644528d3c67f000d453e0268beaa26b2fac0d88c78a1df01648a79114a173328c1fb8c86a15741148c1508f826626c2531c05114c630920e5c1e303c2012c17581cb02fd419e87e8c08a0a70abc48c4cbb805200bc5d54cad8bd649725c5d0ab01912e0e5c183ef07ca32025c1cc7d07f6323a5bec02d00522e8a5bdc04b25f101460038bd70d020142301d17716f60ff41f8860296f72e341f18b8a80a3001c5eb864700a2305c1a681e30682079464985f7210e0a146568b7b17062e3c139803324620fa43a78b8d0e46492c5be92510826199a656c341069a07940f180511926421c1428bd7182e100c1f88b47175e3af46468273249604dc4ce4c9399260ff42018c7e99272e3c1fa8b8a987b08945f54bfb8ab2154c2a68557230a32542ef92310c0a46da5f6c34d068e0794085906721ed2ca638a8084963f11645e64a6780aa015c5e983db1785180e8bb8c7c84374cfc6004051982e2e04028800703ca299c5a38c930052180c10d8b1f0c12016c5a68ebd089611346218bc718b2042c1548c34963f15642a9854d0aae461492a922500b2015464a8c51235e2f3a426cc7d169a30e210dc029168e18b42ac81e30a9a07948438441043631f463f844b089a321c5e68b291099086e014821b266a323210dc2010052078c0f081e52212)) (q (ReplayFast.packedGroup 6 0x2e9c5ff8c650c1600a420191f722c231b438a91030c8e1884827880922120c346308c710fd64674637508f800601cc3bb807d211e31a48d381371335469e5d3800300e62f2c03c8c4b00a601f461391bb23ea469c63651bb87fa46bc630508f80060d1c039834d00f20ab43bb807d234e246c84751af886241ea8d3c00300e6453e613868114bf04dc52f514798a60a545e8514588b211346588681193d44d63408c64a23f0ca40ce50ab808e42aa88dcb47171d298e0268a62a18f001c8c250ab8bf20a041134b2794f62c9c22c8ca2a15310dc86d5067a0764186095800299330c3464c5053801200f4001503d83020bea807c06718ca2c9c5e54cb98006019c036880e8e6f17a416e8736995b45840558ca78e4a1c4a652c0490866436a64dc34d068207840f280eb01de011c1434c85826200f40504c7983c607941018079004931262f5803b176f431c85847258e4a03ea5d1c4030c1619325ccc44d183d24660398918972f324c9998c7e972b3194651911518a52e462b883650dd52e3609e810696ff31a41f88c6296f70ff42028c80968f29ec593c44f15d7113464a4a7b8ab2154c2a6855717a241fc2258bce94c7078c0f0911a94bf1ddc1a0834714be26ec61983970dfa26d252fc5530a9a169a4dfcb99176526e6918932b0581264e14b9147222925763c487f0925b1fc42c949178d7a13ea489c1af09ae1c7a3bbc003182e2e84088811b178a019c5c04755807617ac496830a80a31d5402883e307f2323a3aacc7d19060fb4640405180a23242003cc4308b22f1a001c0070006154c1a386810df110562fb80432651061e6248c1c80a30f846554003800e061c20a80030cfe327a001c051030e188c412800300a2080c3bb841518fe17745d785590a9a110460b834d03c60d040f2824504820a144898ebd23d241e44018755004a0ea4646875787c6403a3aacebd18f20d040f0834b007e02645f582f3164e0b5c52f80bf137d10562ac854d0006014410187770882305c1a681e3068207841a581e51742047c3ab8249048a090414289170752009401f809901360bcc3aa841507ea087c5f38993130e05644df4415990630fc1398414922f245c6418c3f1922106401a82730bd642c41ef892da08a0eda48bc5590aa615342ab889d122e442481e87ab0c121c249189184922f31f461c8609106746ec91847578006014410187771066245c3ab889d87d20fd463e4757922e01440c386690006080c3bb822d113a31f42268756913b07940f18051040622740128c17030e3a045d0811f0ab2153400187770882106409c8860913b245c60b883300a2000c1018777030e3a045d0834d06820104142889d22121eac3849231178e113461d491780a2326c0c3489d8082087c5724833800e01442ac854d0006080c3bb8441030e19fc7408c1717420d340f1834103ca320c20c8833075200940208285187e09cc5db483397aa11346484187800601441018777182e078c0f08833113a0914120895d122e2e8c5d98bb917562ea401d85df07ea4564401904f20f20ee410990a909320b445ce803f030d245e60b800300a2080c3bb8833113a09044ae9061125a245c063492d8ab2305c00180510a9a080c3bb8441106622741a0834d04820a144ae9061125925765d78c7f1946327c75e830b0c0a17748db489d9842000c028820303c6079444e8041004a0ea4460489d982e000c0288833113a080c3bb834d06820a1483085590a9a1104496c95d02aa106459983df07ea32420aac15518f92276135889d125a244a44ec0411139256e5d98273187d24b6496904d018d24b61e5895d122f09cc2258c4292272ebc1398ebc843f087c5d54833869a0d1c028861d0006092411c82b3106623066108c1f0ee7112c61440b998660e1c60c405180a20efc02880b92496307a063c5590aa615342ab8bad04e64612028c0b9018e30840018c17000e1dcc028891b0cfe16bc019827311de48c43a787530e461ea448991091181244e2fb8043078a104c9288bcf00861c6a477cbd5052a315a2d7cc35052a2f1a028cc170ee60d1c1a682ad01720d04063828500a2171c483827320d630ea028cc21182e1dcc08f8347069a0ab405c800303c6079402885af00491dde0f181e5074e010c0124773868e0d3415680b91842000c60b8bad174a2e6c08c82950b5e1c6e872906a8b5f15642a68043088216bc4e48465138d16be04c8af108ca2bca05cc0b9184211345e240cb889a2f1a05cc0b906820d3406382851842000c60b80070ab2153406583bf234e16bc220871b07d20f7c641471b823e078438d8755013247b460e475593b2265c06289c08e37078c0f2871b004916be0f181e5008600942d7871b922609cc60845af86820d2c1f483e7257e30fc65584bb097a09cc6598bef05f60b7448543bf869a0d1c82940cb87962e945d180cb176619fc4ae40cb8c2a01940f283e924a62004084911f045d02e61a080c71842305c0038553068e15341d380b917562e945d183df00ca185401d844b177219fc5d9910f100620048279079021242b43f3822f056e119c1cb85a712b502e60658341069a031c14285590a9a0e9c22080111842000c60b89170172087e1398c3881970d3400385590a9a0e9c2208c21182e0d1c15680cb043e246c33f83bf18ae313c30483e92079) (ReplayFast.packedGroup 6 0x318211ac10d184e07840f2823501d642a40748413087a3194135828118c242b461b87ab08a31c243f34235821a182405b81db03c20124023933d18c230dc11a80ef04d61f9c3a58753216a1ea41e983b7081216142349218846b01246308609184e10dc63284b9221d05560658c2702aa043411a8c6318da016c326802708a1193663690a91385114630480b7184e076c0f08049008e318461b844b18ca10dc077826b0fce1d2c3a990b50f52114211ac10d184e15642a9854d0aae045409082350c9a41fc65190a9001240ea326c609184e07843268b0d21b603bc0138049008e09ac61c85df23891936304805b016e076c01791591006200482790b508a30f4c22a8451243108d661381e1192a323421b90a9194a03bc013804718fa09ac61d915920fa1f9a0aac0cb03c605541018a5f137e3254302823522b220248818089011a014c02b81a50332300a11acc2703c6079463e83a70092009411a80530c9926fe05b8c2703b607840f2805b0c12022438a87132206413c83c90b510120f4c5bf8b9b171a321c4df843d0fce2e7e13580f0971b161430485dd23de2e341db4b9b8b0a182405b81db0092011c6438c430bba47f48f78b8d881248425bfcc2708b2112c8ac8b4d16fe0124023884c96ff2c340f081e50f1a03ac078812d16fb0a0475e4b0d886e10f463f4a5f8406309c0f181e103ca009c017802d137e08d422c878d00e200941d3884d050203c421b844b18fd08d62ac81e10aa615342ab81e5230a08d463e49bf83c20794643823518851e360f081e5179a08d45e344db804e136a0c8c12d20750556065834d068e0abc0aa8c6318da11640c88bca89b700bc0168c61186e08d621e81cb850203c20c8c9c3025a041a0aac191019630a402c8c2703c2079488a881d13261d742ee826b2206022401380f1086e10f40aa8c7e8323032c61381e103ca314462d8b4d186a0a0402380f1086e112c62940cb984e000c3bb800900a6072c0658071046a26fc0c88ba518a2316c014844b0112314c881880926622f6a0c8c003019601c411a8c27039626fc52f806f032200a45d38bad173e2e6c5dc8b850602176c5d486c917750646305800300a600243bb8c2701121c4c8818109101245540c8829713864cc48878c608323000c029860b0eee022438990b50e2a0d341a38071055e01bc07a800900fa309c0ed8c9518160e841e9858509b60644083813d08c64cc43c68c8694bf000c029877718d22ecc62b8cb1005246a24dfc00300122dfc4df8a5f192126fe1f88b7c846b309c3238003019601bc03881cb00a600243bb8681177a26fc11a8b8d05222fd43bb800300a6072c065807100de08d45868bb3174a2e6c30491550d2a04245dd880123392c3600180530eee00a404487130212000c065807100a630948aa8c12937f000c06580710396005c00c877700fa309c0f0931f0baa17e43318b7f04ae26fc52b8ae5018a2c325dec61f177a314464c8c02977b2e6c0148bbd18ae30241868cb4977b0fc49154b9b973e2e941868bbc971b032c613868100fa2e3211acc91175a323401484032455032e0e580cb046a32445e78bad184e2df48d0916096fb100c64683fd235e31f211ac235184e2df40148b9b08b211345dc8681175d2df600183f100a61ddc91547eb8bba0eda3f4c6150fd908d65ea9145184d032e0e5800300a61ddc6138b7d16fe022438a90790196324463180c70fce30ea065c7eb0eee08d40658b4d000d032e6138681169a032c75e4235800601f412b823500ea1ddc0298b7d184e072c5bf80890e2642d438a9079002e31a461f8bb317aa3024185925d08b21fa464185e9196232d48d18cb296ff000c0048b7f17b22fd61f88a5f94be0fac64f4bd999222eb42018c8d0d022fea52fc3f107ca4cc464147eb83961fac2ac85530a9a155c863895b219e1ddc4df82731509256e5fa8c628fd701f48a7421f8d02309a0e5c00300fa01e403981cb04ae297c03e800300f2072c12b834700e60d3415680530012309c3409331043e315c61a8c4b174a1fac627421f8006014c10f8c6d1962310c5dc8c870fd70ff492a421f96fa433c00180530eee2f643ae910301121fac1518adf17de087c1fe895a97df31a41fe8c6097b3184488a822f0e4b0a8c5e541cb800601cc03c807700a61ddc03e8c27211e09643928681235e072c6368c6118962f2c6348ba707fa47d20e5c1cb17de2f645ea8bc9232a2f325f7cc6f0e26440c084880917b61fbc9018cb097b7315c62d9159189d072e61391af19761fac5ed83fd16f6313c60081cb0fde2f9c3ae910304492f6e3f58cbb176630244778c8301560fec5f747eb97aa0ff45e6472580fa000c03c908f04b20d1c039834d055a01dc02980090eee04dc3f58bdb0e4a2f542018bd08e4b01f46138c710806324c2028c05175e314c95f8c9d005202ac14a84bd0e4a2fac389822498e32ecc60488ef193e00a4055840117df1c946558713039608945f74bdb80e601e40298bdb17662f544778cac97b701e40398bdb1236271a5eecbd1175e314c63780ab052a329a5edc017184e191c2fc80190c421754039807700f2014c6388bc917862e6c30580290112440c404830d0c662f742ed869517b531c603c8c6f0e2604248ad8c1298df45845d047eb800601cc03c8077002e309c6258bcb18d2)))) (q (q (q (ReplayFast.packedGroup 6 0xfac63f41558bd609b206dc5eb23cd03660049075019701f4613834d068e032c06c912b17de30941f8840307fa324c5bd8b0d18fa036c0048027008a180c5f38c8717da0acc5e6811502aa43bc8be8c4e82ab06940d3821a81b70ea461381e103ca31e485480f1189e04b413582810c162f3461c87ed005a40243f340d9984a032c03e8c2703c2079406c83a902aa0644013802f005a00ac63c8b0d01b603c42d78b7c8323055406c80cb184e064411a829b043e309c1d48c7900921a0463f429b819603640aa8191046a0ea414d8c79009201140238c610f1a043408a903b17990a6e06580d902aa064411a8c2703c6079414d90870b5e3af46518c6518a6177c426429b989e136c02c8c61179a045414d80888b5f17dc3fd429b98c2246c4df4235984e2c3405b81db03c20794004805300f201cc07890db0e4a0a04086933118720224627829b179906460aa80d90196309c0f081e5075e08d40c8800900a601cc39284370d0242a4078810d04d60a040448c49186e16bc4df472598ca1fbc6294191846a05546138191043f1a0462980590e4a182c10f8c590fdf2f4408a8bf10fdd1c9689a8c26832308d42ee83af02aa03641d480cb00fa0d341a382af0322312c6328c6d00b2297c023825717da1c945784a5f984e10dc0f181e103ca42a401280f1021a08041358c49186d064626d891b032201544df89c3822a02224dfc71322060424404915517b506465e48191109b016440e44db80fa03d481d8191021a04b43028c5300b22e5a11ac15501b20ea4065807918f2011426d810d182e045411a903b177d08d6326810d075231e4023862900f2177408a8191046a1814401880922f641e4881849f109a022c81d8a668c9b01e48bb4639822a2f4226dc0cb01b20ea463c8047008a17740aa8c27137e136c5f591590d022fca26dc0d9075231e40658045008e17744df807902aa01f461381e109b61c548279079138618e4657821f1d7a1f9c135923a8c7301e41a683470c720acc8be463981ea08d226dc3a918f2011402385dd137e18a403c8089011a01540d98a67195e08d68ac81918ab2154c2a6855720fe0644651415581b2032c11a815500120124022804709b618e43268caf0f1a177431b89bf8012200c404904f20f2440c1dc8089011a015c0d2884d21fa2f7a426c84d20c51e3661c8be70bbe321c30286331012440c0468225034a4cba326c009009218e402380450752309c3c68c3917ce2f342ef805501121c5488190791012084c31982dd0c0e18146448c8b0c9a321a3c6c0090c72011c0228463075201f461381e1137e42b4209813b01de09ac52f8715220641e440487e722b2443c5f1860723361e3252fc08900aa2f124dfc7ab0e3a0224046805500ae069487e8bc2909b0574109478d9886311c622864d8c8e1a542fa90cc8c730434090811721b22f2a26dc1550012136c0868121022e419226dc0cb02aa0114004823501b2136c044808d00b2015c0d28be517fa4cfc0d98c5489b7032c0aa8047008a0124007823501b2440c40484db0c7201645d14639a206202438a904f0752309c6278bdb17ca191c310919b221e317430385f518be1a542ea44db987230d42ee876082ab08d406c83a90196309c0f181e518f20554209843d09b618e442680890e2a1c4c82781090c9a42b461c8c4f04021fbc01280730f1921360f181e500a601640128201186918e6065823502aa136c06c83a918f2213431c44db984e07840f2810d024203a426d90450c992136613843d08261c54881904f101242b49298c4e82ab03641d48c79046a032c0f081e501e2436c135810d02aa1f9c3a991030c73022425cc0591825055686d810d184e07940f080f105020ea463c8c37186a016430580890e26440c08488090fde45548878154846b03641d480cb00fa309c0f081e5004e00bc016802b097231e409080db087a03c41358281186a18e48ee81558f1a0a4448c40db98722f9c2fc90ab050208ac175825881b3032c6138155046a0364013802f005a036c228c43d1839036e0f081e501e20a048958c3881b3309c0f081e501b2036c426810d01d642a407489c304d60a043d584511d79213606d80d9184e213402d80890e2a413c4df89c388261fac58649bf80b6022438a9079184e07840f280f104d60a043f386811d79213661381e103ca323421b90a9025a03c45e7826b0502015461d80890e9a1f9a06dc0d90242036c38a8b1c81b7048405b8c270ab207842a9854d0aae0794827907901b63074856841301e209ac14087e7137e461206dd12b184d036661380090092011402380d9109a104c06d89c3209e1fac63e8b0d187204845a640d9808e0114004826b01b2270c83c87e71821270e4e181e30e2a1ebc044808b022a069460f860907a6134c81d819b177e069c5e149c383ca016c02c805518a22f3c1548100909b011c0228049016e0784077810d109a1c54044808d00b6015c0d290fd18052136426904f0bba26fc5f48c3b04da466c3cf8c77192e1b5464749bf83b6016c30480890e26440c85a8809171a0f4a11acc2703c20794631805b046a12e404487152206413c83c880909b61934078933d21d519362098437087a31948568c6089b7309c13582810fce30da25cc1e103ca136a11ac05b184e07840f2810d046a009c01780eb087a) (ReplayFast.packedGroup 6 0x31e0289053184e078c0f280c7000606445e28c21019600941d48b988197305c5e2834704064c5c49482951825031e0498a8c80a3014c613834d0aa60d1c2ab80d900061ddc036806b00ce01a415684fd018e267c0658c6918c62ffc633805109ae2772065c05301b2000c3bb834700d60d3403382ad133e031c0368c2711de2694028c051082a087c1f483ff191d031e06c800300da154c2ab805300d213f41a3806b069a019c1568777184e19fc065891b018e093c4d840cb80da032a063c00300da019c1a3806b069a0ab43bb891b0396271c4e683cd018d0366613905301b1061e2f5803b0471014e0ed805300da414c38d40b9813e02840e6825480a7001c5c080b900a6307c610844d20ce2f12029c0b920a60e4c6138341069601ac033818700a631446468bcf22b60a5408c875b04361dd444e82c10bee442c85d912b04d6031c25e82270456092c17b405380ce2f141c980b9030e01ac034805320a6309c0f081e5076a2a3410d80930eee046489580e901d60a6c63f826b08263af42ee826c876b0e8461383e307d231fc6298c050bee42ec89581ff22b612f45d787591d7e2faa10dca8d012626920c3c067101d02e682980b9184e0d341a384150322086c001806b00ce0ab41da8187182d0ed60338bc4830f01ac0c38c1323a20a5404989c6872702e4612429b83c2079414080e884db00ec26d4239a3360b748e4421fa28e31920edc0071701072e3bb834d068226f44d8824f0509064609890a8826f00ec2f590b08197318c6368067172502e631d8c270cfe1a1400380cb000602e409b80d9007a2e2205cc3bf12b60efc1a68347055e000c0f1834103ca2e2448d803d072e064412880b9124a249c012419183c6079447888f3004904de5c48003069a0d1c0958249056608e2065cc270cfe1a1400380090196036409b806b00e2446a09bc137201e2e1a09bc34d068e0abc5c4806712360d041a38093072e1b5c05c8aee81b307840f280e90cca03aa065cc270cfe0d1c2ac8685000e0d342a687771702019c03582ad019632e4220891b2192271c4e4821f08ca328a065c017001200641a5855722164304136931e800f309c1a585570196036400381cb03b604dc101861d0d0a06441d390c1257e4c7c25d826d8d961a6a09bcc27019619fc61380d9000e072c09b81db97064cc49964137984e036400381cb03b60d341a382af182e032c03e8725032244ac89180030eee014c10f813700de0a6c3ae910304da00a40158b9c853744545ca83eb18a109b613683eb17d20894601426d987a301210fc107168e29ec22c8c8c84370434854877683b732541f283eb190e4cc465141cb982e0364065807d184e0d341a383a918f2076c001877700e60ab433f81cb026e246c4cf41cb8752036463c81db0006309c0658077000e4cc40e58c4f17fa0fec62a86cb0dae317c1828c4c8397032c60b80070752036463c81db0eee000c03b8073184e0d1c1a682ad0cfe4cc40e5861b1236154c2ab821b043e1b3427f83d4843f087c1fd8c87243643ba10fcc07060231ea10dc77700fa0d041a386d7072604cc05c89c483b7032c8fd8c27019619fc0038c2722561c9485c8c2107ee113c5e64007984e032c3428007183e076c60b80d90196309c1d48c79225a09b410d903b021a12e460e83a918f207940f180250402087c0f0802f01121c5438b904f0eea316448c85ad05220edc20980f104d60b0210fc21f189d086e1d480d918f2086c02c80551791086e1d480d918f2305c0f281e304da009410081db0196309c896867f0435087e0f081e5186a087c14d8c4884db076c0658c27225a0ea406c8c79182e07840f2805300ee01cc31c867f1236086c8558281049a03c4209826d005e022438a8713209e04241db8b950b5a08bc5e4844f18b509b66008c4f060231d210dc63904da086c63f8b95005e2fc2136c1e103ca310c643802d18920224135871501e2413c8ff421b83c2079410d826b01e2104c10f91150eba440c044844f005e2f3210fcc35189e00b499b91fc8437264c61a8c49189d076e06c8c17000e000c3bb81db00a600646468c7900e62f720edc00300321ddc60b80d9184e032c03e834d068e076c63c8073055a04dc4e3867f1235076e00180530eee001c60b80cb184e2eb401480890e26042433f8053192a44546288071168d001e06c80cb184e001c01481cb03b60ed45d741db800e00b46088c2701b2001c01781e103ca0a0422880f0839700b401781e103ca4cc465d8c39086e072a003c05b01b2309c0f081e50c06087c0ed9331086e42a409680f1021a09ac1408007189209b20edc21f0c060f2c60b80d90196086c5938c270b5e080c05b81e303ca01c486c8025021a0e9c3b9805b01121c4c85a8715209e076c6518c7f1d7a183c8fe85eb07a6102422a92108b5f090c855421b80b60d341a382af0436041c08680890e2604242d7421b879629ec5a3821b18a518e609086388f1b0064869460380b61ddc04487130212000c60b80cb00fa309c33f87250c061ddc09b89a48e4b309c34280ca8c0701c42d7cc29222a304a26dc3b7208a42c214dc413173d09b658f8c86846b036c0d891050ea5036661380cb01b2087c34288c0843f032c33f8c2684370164116811501121c4c084911515d62e520c8c19107ca0fdc646419198fa)) (q (ReplayFast.packedGroup 6 0x25c64b8897500492f56356857b19292f1e0538391178e2d165ea8c8f168932560bd8c889927095412d806b20b9324612e8928991f0aec15c8b30991b0d9c63e4c8b80de0662644c5232009321e809838c9907105c4e6492986c624a4876827c9903190c3474c7f8a561b8262ec74918b931f61bf83948e8f07743a34c7b8cea1bd2327c6710c9d31e657c82b915d931de234812698eb189c36d4c718e820e2a093c0f7024d31be93381bc98d315ac6344c6d8ad60d5c634c15b03d92f0e5e18b0a85e30db4178828103f5319e1e4922f00920a12632c011004606020f5c0bf03d528861b28454872328841c8837f1591318e1b2901498c3124435c86a717dd0c0e76983031ded317e295850098b70f8c69f43919442316c58583270721317641d86ec98b70c8c1c84c599d9237c41518ee2872328841b683911591315e01e809e98ab1e0c39f4c5380d2067a11bc23722d21bd239cc7cf0e7131460358824989f36e4690810f1c0908f612d825500d608f2626c06b20612e1e3318b86983b143480d4bf581062c4a510cc1d14412f361bb8319071528865e682bb15d62f0c5108319064e2fd2625c0a519f52f360868bcd178d312618c8a0e9047208c3514c4786920bea622c3590dd1193e32d864e98871ab40ba82f8987f08541444c3d8d56087417c4c3b8cca0a2261cc0bd1b2530de8b1845497eb04345fa4c1f86ae1152575c32915d5304e321868c95d7307c5758c13057a2a92609c67908a24ba42c5929318263b622aac5490aaa111a61ac6511853190c3434c2584be0e0433c845117ba189c81b4c23a06a1562610c5472581307e5758c1d821a2f3260bc36d04421aac17a4be580ce02825e4c0e717c92bae0868bc88ecf1a74575427b841209ec0fd470f824e1c3c3b34c1395a20f3456e4bff88da0f3422e4bc7978e2ffa605c643042a09525ffc10d17fd302634e8c078a4a122c8794c058ae21baa601c1e30592405a5fec57106ca2ff40f64c019eba3a9c1808f8e82ef05dc9854bff820e37c25fed03520192fee97887650e892fd60838bc71be52f265e381071be638041c38bc8851b0db4331822105192fce3d884cc977715b432b8bba979b114435d86790702097c5e68bdd256243648134bf186f22aca5ecc349067e0d345ec4bef85961a6a491c2f505ee012c11349219242248c2ea473d8e7a1e6a5f6c2cb0d4e1cea540c56d0ae22a025f5c2c900492fa61b69017205e0b2c2ea4791857209741b1856d0cae030413e87670f222ee25f3c8370f7a2ee25f2c57d03f52f8e15e8aec97bf1c3c3cd4bdd855e2f4c1594bdb82de0bea5ecd02f1e960d3a5eac2bb057a2c825e9c07110492f468528d931db6044c6f84bcf823a364a5e6c38120b52f2e165834e972b2e5417d426384c617525e4c1071be22f1e07b8ab2978b01241e44bc385762be234bc6970ba92efe15d87e2977b03dc2348128977703045dcc46925a509f632b827c975f041c07b8df0975b098c3274ba986ee40a25d3c79d071519ee33d864e974b19e43434ba38f3a0e325cfc76525e11c6e10a871b05e52e761bb838a92370dbc48d4b9b82ea13325ccc3191da92e5e2b89308972b0d241464b9386320e2213ec0c104f92e3633b868697130dbc2cd4b8786da088412f82868cef19cc33b85d497071fbc9554b7f806e48fa1c9c3e307251ffe30587fe96fb0d6498c4b7b86c24c725a3c05922612c9e1f793208bfb00cc2fe4b1f8c1247ba58ec24323e111261fa8448901f15ec40740d98bd20362586c48b25d52bde2339312844b00ac1124af186ba4a42575c36d254529ee01b924094cf00cc8c14a5f8072471a0efc05d224105060ef814091830d8446047738a621dca2acc3650ab127760368c84939b00ec8fe49c580ca497a4dfc077267d26f62b492c492b700e48cd41c183824b7a494c36325b5249e1b89268923715ec9454919875238fa3f2c1e10fc923ce1b581f6877f17e41df47b1809e1ec2183c24f060d23be02790e8918315bc991489da0f644ac142484d86ca15c4397883103da4a84806482d8aea11ec2d044558ade1152407c17b0d5a132a3f7c0dd25c51fb606f92f28fbb16042b285948eef10242b385448ee7151c2a787258d5a4ada38dc349067a0854143463986da4a3c17a460386da0c9c10a928f254515662b881ee8aaf0dfc5604553868a0cec332828a8a9b13546f4454b8d7a1b7226dc4831bf112e62be81f888ab02fc0f74451870219e437a44398d76449a215c21504b50efe023828104550ed621584390ab50e4e01785dd105a18242ee90eb005e200c400904f216a0ee428682ee8537161424387dd09c109b601685df105908e602c9154843f413c83c854a843701ac124914883b700ec2f583b8839711fc8c7419180d2050c0df819e81b30b7410940cb801241aa063d16d045d014e03781a280a317741fc881c800f001c5c0805100a6019c830405380a6309c063819100da032c6138053018e064403680d9191e2f4c6408415089a327206ccc2700a60144063819100d6024c034806d0396105406c41cb8aa6155c02984fd068e0d3415681cb191a087c60284d715ed072e61383e707fe2f3c648867f089e32520c8d053000643940c8912b20d6072c6478c8d07e631f20e5c1cb19020f9c63f41cb87c20f7c64e40d9983a032e61183e1183d) (ReplayFast.packedGroup 6 0x3d3e7a786e51ea528ce00a8a32a3df3fac24e8fb4a3db35746b286e51ac1479e3e385929e8b153c2d2466f9e9a0f847a2460d8c1a19ba8f0d1670b25477e2bb81faa00b15cc2909004972b0db410a8b94a3bb0e0437a51d38c360f5241ac9bd0d4220d28e8c35d03d907ae2b781ea98170c9c6054b27805a2c9a33dc2670cf52a062b18a8081b300dc06c449586ba4c52166c2cd09290d361a680070ca20d0414540ad80ca02b28d8c06f2361472601d9214a38f471c5b285171451471e28d85151455124e1ab8492a38334cc1fa8d5aa34f0d8c37451a386c207ba5f9c1750d5a2fcc62151058a56415a621c329188525e6287851512f1124e63881ee82cb05942495003a06a4b5a426c84d0ab20d248015087a10e4414665811b1ae944c602483c4989f313c669d1a319a6046c6be4bc5887a2f12575caeb2262332c0908df8a19343248d3812119a546ee69283e31a4d46a67c283e51f15469e8648e1ca30b3e4c69991851ab5468e0888115198d46861b081eca33f0d0c19d82f4a32b426c1c750dd828e06026dcc20123290c9619290dc891f05d46dc42c9891e0b227cec3fd1f39466e2878ad89f273e4c7d483e51f8146561028286a30b0f8c6a04f9387e20ff47c950e5951643944cd5135a442110a35fc3a90c4a1afc82b4493892644d28c1d07b07821c0c2fd82f88bdf17bc2f982f4a2db17c41e35169a2d228ac2888b6ca2d3145c2848a2ca2c3412c37451558aca15842af8a7e9983330468f811f1a5143b64c1851713512f3e8768bce8b9316ec2e4514f86ee4272890c2012241452605f8a3ca28f0f1400785d4920f212c429892505722442425c907109e0adc4254907857a0aec48342c98592467a8a2c5bf0b9a199a89ac2c923a52ce62db8b3885db0bac176513195d6045408c8d02a25b4c6c333512786761bea890c20304a53ede7db8fd707e2353a88dc5f707812f162fb8bc4a21f431c5455105822a044465f4113a20a044c6cd810f1a05044e0898117197d44260368041014144166fc8d75023a332a575cdf115d63b6a87ec379190d2b8e8698ae2a1db43b46cd811b1a0543b608f8121197d2f3e76d8bcf19f543a62e18496829b0b240b2814ca1cb0af45424adf8fae42e24d8c9b115bd0bb683d82ed09992fae8178beb069d3b3e14c82951d9d432608a81191a9d2b8e54d8aa90572268a56fcaef21922b8a4d8cadf1361321e1ac8c87188912e606f84b8a1a7434c54b82bb1339434e15b82bd133d433e057803d01d9433608d90eea1930ae44da50c7950e0adc5424c978576280a4d8cc9713612b7e15e82bb15bd42e62c084de992f0adc4d746a58d4a325a856c28b00964aa2111c7b125ba088c22150238a62059c0ec4c0586ca1cbc4188559180a02dc81150ab86d644ea822d04501b52c362bd8b0c846b00bc11a474d81161d3485842cf9c7e0b3c2ea40538bf208aa00dc01b00a542a63728e729917006c6454bf597ea27fa852cb03062a2c2a61ec3271879423e2bd84c8a10f364c67d810f1be142160058009020541fe2c586f88037006c00a81008d2f408434b855a859f1e3400f81008293052434c82cea0fb0cbc0eb506783ba29320b6c57d02da419a5e4c37117912a0e0ac8a8299330b1c64c50618d3a141c830506781c607d2832c315167d418e1ac86eaa0c31ac436c46bf8d721afc98f505382ba4c0a37fc25d06b61bfa820c35f0dd940ee2db85f91925405618b82e2968b007400b8b44995f32bc80a503384320a22818c32f202f190c12c4c9986ba32646554e3f803a005c080475f8ebe205a3b5c6bd1c7d0c4618b83108a7f0da480b42a5854a1dbc3b5853f0dfd408e328828885ab0dec16a501ba0822bc264fc35d02b2327c578501786fe437a658c35d195641046585013858e0b8224ac4950d35403e807811f02423322807cdd702363562800d079216130de15d8c3699674054806814f19653276163831519392a0e0ae8a829fe732ac81a89bc9e970c6c6388af0842f085c04d825a9dc740d45104ed58402080c12a4ec984321aba75fc40908d2117a64cc15f19313a9e1b490de9c7f148c8884e0586d20e5a6dcc53103a934861378788997715bc5dc4cb38d3a32224bac9750e850a9e1b28cb281670a9c0594cb98d3a1b6a65ac5f304511236352848c99671cbc418901505b64032658c15f25992f4e30e8bd2995f0b748064cad8d521b8a655c35d0ad6057c0f64ca78f2a2e72652c3650ae21cbc418855920661baa651c04f2381327e3a1877d05bd32761c4902305c1326682082e2992f1aa42ea4c5d8ae20d9462e8558808f0a2c143804723c131e600e800f01d52e667f9878c95d7045c67d4a33801206021c8c2b3055e01c486c431f80260024076426987222e64575831f021a0c9c1c0867904d20ad437a80a5033a1b3c366929319ce34146838d0117ea0fb45194b9986460e4664b8c7907222e645524c9798f22bae5758ac898f30c7c1c0900097332b244ff82bd173131266248b0a98eb0ddc1c44bf5831e2b725e3c63b18e92d160819316864b011402382f884770acc11d82ac863f0e445a28325178e0c7c1938bf4989715e48424bf5821a312c134cbf5141d02ce0598268864b2f1c575832516152d161918bc6863f31e418f8b4482ef15f41b78176992b124c2ad4c8f86aa0e324bac4f90371))) (q (q (ReplayFast.packedGroup 6 0x35ec6d482750c6e2704572880501ee09143ba8dbd070e0afa3e0c06b0fc2141c1f683f90f8237123f0c06b1b320f8c3848dc70f83010c1e291b50bf60914371474d80d6010412080a08e131c240218d968e1301ac04f852f0786365a0f8c043013e14bc1e141eb890211ec0778d930e12120423d80ef0d061a0423186690e9a016c3f088170c1207c408a8da103d636420f8c60900b601f407789c113b2265c4db840906c2095c83d8c0d0ade10846e587c10f4a1d2401581f083d717643ff80c710020ae485a81eb21a1205e23d84810d06204e0778d9e8fc30fc46cf474d890211ec07786830e9a3664310917707aa004c00485870c96204c5d988171bb20fec3f08dc8902f167c90e481387fa1014409859f0a420f0c5d5921c9027161c6e38bb10fc30f0c1e284b50f1b17ec802474d890211ec07784630e9a27044ec89970812195c2b784230f821d24460474d822a36649258d748e13120423d80ef2226366423d848101de364c23d84810d021a0c0778d9f07e2182423186690e1204543a68da10bb218cc40090b505de07ac15e82b91aea0aa40538b408e9b368408a83f10c1219a42ec8633100242d417781eb0e9a08fc7408d7483d716145998a61081215bc75f81dd0f8a1cbc3dd873303d61084243917a8e9b09d492c8d768e130fc45a689b713822764384823f0cae36aa384c3f100fa096c83d80a713a61c243d2802f1b9a0e1c6dd47099bbe0e1c6e047058646435235cc36b03e5031e30580c68d23056c4ba8c688cdf199434541898f2a1e6c39788310fa60624806461986fe1bda2f0c02f0bc60ee227ac2750e9913c638284d70b66147435188210fc11346034803f09a1034632180d0891f13d494943dd8b661a8a131c1df24a21c8c3ad4167a1660212068c61901a2002441286cb242203440b3804d008613c436286cd009e0be4024802700120f7434286830512098c24785e11ae635bc69182d904ea2b822f0c5e107de016c7f78f7f1cba377408d8b7e8bc33de47ac8dd5219a3f4a1eec4f105f217841e583dd03aa28147f191f5080235cc16c8d168bc317843378fc707d63f6a337c3ef08023efa2f0cd651ab20f9c6a644f189e235940da8ce489e306dc0d88e5c891f345c7a983ef1e99059e06880090c321b2c0b3906b088b19bc7df8f9b07e63f1a0b3c0d102ce00f4342804105121b14366803f05f21b2c26680092422098c222848f09e20b5c16c8e6089e32c0457082751fe1123e7bf8f7907c23dca131c61920d5059e30c80d100121b2c0b385e120d613c2068c63f0c321b2c068848f0d8a484413185e109e241341ee86911eaa0c0474d469187f647c2278cf9b07f63f1a247c6cb0c321b1431f921101a2098c2478fc7240a0f748f8448f8c7e0f1436586190d8a484406882630bc210040db848f086210f433f8fbf1ef6403c6eb8fe1240a00a48778f5c891f18fc1e383c50af21b3434892130d0611fc21384f11ef23f446ea8fd3005209dc08d90ef1eb245fc4d789850512123c65a44f18c7e186494990750d7213c427a8b988d233efc1ee9205180117866a692051a3a48441ee830119ed098e0b383a7078e0f1424c84130f1a0f9c1f78d731ab2484c9988683199235bc6918d7104ee178432286591026205c40d870923d2345c1008cb5044e0b441b686a305161a44131478d82ce35941f5805b1fb6484c998868308fe37747f58f7f1fda09dc08d89af132611641448f611c521dce038920a82cf059c6b283e51f59059e1f083ef1a79034636580d102ce3ca435fc3e11e1119be3378fad07be3f6a337c3cb07ce47fa222c66f1ea5072e06f844282cf18641ec8f1881a318fc90886cd074e0f1c1e28579039603443b9847f088a1e34036921b0d7e00740538166888b11fc2bc863f0cca1114144840d040210e23c6c6c51faa18fc30c83c50ee611fc1e383a724220c1c48182d90bd237540198579093247e43a8881b0d461a445f98c430146005c3c6931f081a11125f9c8f515c24c7c13c8fd08ee746e48c791b51eb201a47508301242103460e5863f078a0f1c365921301a2240c1838cb501c237b48dc80a517ca386c7df8773023220b48c340d1839618fc1e2921101a203848dc918f236a3d6403483011d4103460e592130c7e0f1c90886c50d9603448dc80a51faa3efc5f982d908da26ca068c63f078a484436680d1014e3c640b3c63f078a0f1c2bc83a70d8a1b2c0369189014632240b38bf31c0723dc18a88f49bdb452c7bc4903a2963d320e5c1cb12060f9c9098f2092071b2c79441cb8d96186431f83c51bda377470181cb1efe31447b08065120619fc3328fed060e264c1398f5292071b2c7ed863f078a0f1c2bc83a7088a1544206882d0c7e186423583cd1636240c35c85d4839710540e586831efe3fac7b08fed04ee01944c94e03821a2f9471481111efd37b61f38ded0c7e0f1403491b508fe3c826f6c6cd0c3237b46288c009bdb18fc1e2921103961a0c23f8be51c060c0475984591bd9380e7b284591c05486e31f8619088a4a4c83a840d0d721e328abc02922ad48660168088a42b016404450d18c2a4342908c6cd1ded480e7c483e11f0547fe7d383e11f7d47f628487dca3ef15d496c51f59f8e0f7482691f19d5a0c047b051ef8a9e16827f8d1ef1fe13f8e75e8fe305b23e3a821c49d2085) (ReplayFast.packedGroup 6 0x243a49fc275026d24864a583b112a1243e1d38efd121e0f8c791490f87523c32480c3a91e1a0f3425f8900920b063c472488f9f260fbc20283fb1f2921f61f083ed1a6921e64bc897f0a1625f225fc58b176d111e1d38447097e0fbc433c3e119fd20fe1fc8d42897f111c25f83a9074e0fec77c44bf87523402223c3a9074e10fe77e8f0d07ca3412181c44b1e7505460a8805f060615dc454430380be05441818b40873b15d421f430383c222a202fc8d500be054658083a91e3224841f08b331e51017e46a85c507520e9c6008303181a3be477d8eff07e20fb467f8efd1846111c2cc87f30e5e20c4631900d17221a7402f81cd038a3ba473483011d9631441d38c0d07523be446a8c0106063bfc1f684470b321fcc3978c6307e233fc77e8efb184620c45c8900d0d3a017c0e68ee9038a39a41808ecb05b6053c1208ed7180a0be413b890e80bf1944018814f016e0e9c1d48ef9073a0064008809f014604bc76b8df504ee017c0558c5b097e1c1c0a9815110fa2e5443c44bf83fe07f46234447984630341d383a91df2235460083031dfe0fc467f8efb073a0064008883f187e219c0978ed71bea017c05589050146223c62d84471c7200c462044478022006446a83a7181a0ea477c83031dfe0fc467f83ed1dfa30fc4338905014624fc61180b703ce319425f844698b71d743a9915b2462311e76582411d71241604e8904987f30341d383a91df223541818eff07da3bf41f88cff03ce0b447f9897d188e30fc71c4c47804600440e4817e987f0564298888e984730341d383a91df2235460083031dfe0fb477e83f119fe3bec00c80110ab2365c397874902621fcc41d9139013e16648068e39039a219c16d8ee8981b235460683e306063cca606c3a91e310c0e1d48f19160200441f283e11e52343c06886d71e823bdc1819101060a39ea181c2490605300649088d497330ea41d389711df20fa477f497187be0fd4787492187520e9c78483df1e31173e1fe8c5a888f172c2e285bd0046006400885cf003e111c4b88b9910723fe463188c1029e24841b68215188e409a5ccc5cb0b8a16f42e78b9125ae194461f8920888f0eac1d383ad0af2133c223814f0ca22e646314bfda00623025f9cbb514411c161b3870496672ccc7904bb787520eb448b4bb5817e49f25d9c40925751f463a187d1094d2ec61b383969757160c2ca486790ce09a449f4b99a06a2e425a6c69d029e2ff25a0c58920412cce619859d0b3e4082596cc231721127e24e849f17f92c061d38f088fb70ff42ee87da89eb179427a4ae59efa13747444ae1807217ac82283ba94b705740ac8a5a94e701ac89f4a6180aa045c20180889383015c4e04a05a16a465a4ecc05b005a2eda4e0c02d035a022a3d3c4a312b60b6c3d349af86d64a0a3aac4190ea90c762f1831c932f265c73584d91e2d265e26b84d51cf1264e2268dfe8fc317943f049858a621332481c36520522e42410c6372299115e305812108ad205e14b82389027046c02c91f2863b00d418e480589a606423edc8031002202482790b5220618240179125057e0bbc1db84870b0a10242b387da8fff016c01581b101151c2600690fa8c6f012c90345d780ba264a15fc057035a0afa28fc5dd07fa449222bc63322a64852229c029023a022218ec41d076d0afe1fe922683e3176c31841eb8c2a077c8048136818f1a0c063848108f6204a063c1eb090211ec0778cbf090211ec0778d930d061a042c69179057e114c03381f108ae031c6ef8dd31b66372c2ee85d70639031e077845700ce07c42ec851f1baa36d46e6860900ca031c319829110062004082904f216a002c04f86370bae377231bca5f22be361c0df8d8c8a3f1764077845700ce07c42c686371b220c7603380ef0c1618cc4018801100e413c3c3906f063a147c6e28dcf14be361401f81c7013d147e85a860b00ce44bc005809f038636748af8d88863b019c07780a71b3244bc005809f034a36746ca851f070e0c745968b6324f629ca31bc5d901de115c23186371b32175e03386090c662004897800b0bad18de03380ef0e12369c02085d78a66027a22bc06703e2115c2eb8daf07c636b22ebc5d71b32182c2ec83e3101618da3f0c275216118de03389c505220414005809f215e07346c583011b75175e2eb83e307da371a2ebcdc507f2373a0f8d07b00860f141e191b503e2027c2fd857304aa071c7a284ca88af374c1f183ed1b9607c46ed4453857e45e4240847b01de364c34084530c6e1f8402183c508ae175c6e98db30c121f023f0cd9907c6365a22bc5d922f2115c6d7860b0f81115e30483e307da365c22b8db10f83202c8ad46379af60f8c1f68d791afa115e021852d0785114e240847b01de118c22b85df0e12182c22986331b02200c13a90790c6d1c262ef8db31b5e09d430490830c6d115e23d84571b6636046d5845320f617746e544578bb2115c6d78d7b08a7017422944579aea176402f8d9108a70a5406342bfa2f2120423d80ef1b261a0c34092590e9a1f0415f8d8f0c1203bc23185df0c66200c4008807209e41e485a906f0c6e09d45da8d8100be0f4c22984570e1200ec1dc920f13991c26035858d0e12372c6ed80430786027c24c81a50a3d18de5998a61041e42c409b84090ade0d7401b927508410afe3a68dd51ba6)) (q (ReplayFast.packedGroup 6 0x2faa352c0030d4925be0018be892bf000c5ec4439800610e24abc003259119de00186769297000c5c6494580064c7a0b4c00302d1033e00180ce9243000c5c1490f8006435a2eac0030ba90096001802492030fdc64148fba0d6170420843b5a0d641b42e084f709e60ed41e2911b0016104426048eba0ea00248c848e58b161af437948d9825e2f921eec5db07ba4672303c121245907c630381f091ab0104487486791aa219c68048d587f60fbc77c43b9876e48341dc48358ad220d2456c0430785087e0a181bf007e087a454c79d114b0c545ce489580d609248a048858c3a092462847a3835227ca229ca670f46114a35ac0592431023e04786b48dff1bfc3ca48798c1646da435c609217d21761f589d890af178c01d82752389211e0988c568d2f04442e9462f88de3fd2263c48b0a42131a2e9c2731371033600180d70199172e7338cfd034e38da2e2c5c50b962c642888b168b97145c2868b1a8b8b282c5078509141916f68b48b6f16e2143451744bf9e02128c79a44458a8e40421d5c1fd0bd600ec9654347857a323a02fc5631151000e02f88d5088a000c2e985cb0b8a16f41d585890df21bcc1a386970d96167c43543a98b121bca1d3c0f51d9e31621cec0dd0509017e02f88ea82a30dfc37a4023839a070c280401f87d2100c697400380be23ac43c8002802315a4243815d1069000e001805f11d611ec1ce85750ca2001c5a040038022017c47589010902167c2ce80032041004600892a70022172c2de866712021a3c00cc6d7014d004602f88eb0022007c00c894b114a008c0758857017e239423989448203457460e40238032252c01184651289008e02f88eb090224041d483a70a4e14b425f40198202017c47589010a662174423805f11d618bc48085270a5a008c00c8150804731941d488ad12de257c44283cd1c75006600c802300be23ac4808527033e225400c85c50cf2417448083a9082e2364482867f050225c412a88fa920b3b841c38ef291b30ea436b897111a9225600c85c50cf2417448083a7112a39a476586cf061a3c1a44ac3a710c325f4784485d80be23ac33c84810032004400f80f1022518be02f88eb090224041d48011074e007c599884701e209ac77d8f0b1db60e1c776885d1e3a19fc1408f1b10d63af42ee86090c5e00ec800880290bb240432886d70d1d211e02f88eb0cf2120400c801f0227042c09c410180be23ac008801f01d60404472884711b202fc44a410190ba118c00f801101d6006443086790202027c089486180be23ac299890090bb2184232885c91cb24046cd859f0b3a2e8481048df813a40c225fc8df097e3e4246fc9211289231e2c68482917734f46a683e31ad522d61bc838c91670d8413b81ee91530d6484e48738aca3322435cb9907520e9c77d8f0b07c63c6a2bfd1e7195512fe25f895685430dfc15044bf879a25121d6c3f11a61066e1bb882a80bf017c25f88e511760ea40cd86fd1e31066e1e688d480bf017c45d80230032007c1d6819b020615fc423887310d6231c07b82bb1be121ae22886cf06322414733457f91760eb443988e50a221bf4794444198d2056c637405f917611042bf83ad10d622ec37e805e90d70064011819f075222a445a886b079a1bf40c78ea08aff303425f844111761bf42bf847f0752017c45488b508d60f347df457f91761bf425f844107520e9c02f88a9116a22cc45683cd07623e6a220c8bb0afe110425fc52b097d11065e6844107520e9c46a88d911ca237c1e683b10dfa3e6a2bfc3ad0882078445d8023003215fc810819f0aba15ec2c188d911ca237c20486fd090e21cc2888905181e46b22bfc57f088222ec2b188d911ca21cc23385110dfa164c6b9c7fd0f3a2b926b8c3cd08b535962b186fd18890ace1c082b29a3b05cc2c84d17a1360e2a468c4670b2d22ee4688d17065622ea68bc0a711a1209e2b2882699ef20941584ce581ee3afa664c5930f8e125265fc18f0d212e6e356853117352f360b885311799316e65592af0951311e10a8c9298832e548d48d2c875b0ea40118019075a162c35e81990a0930fe3508e449847037c333444187560e9c2be847f01be1102606c53112010ace33c82b2980315f406f81fa979b0e9c1d6908e976f15f49734b95a3760fc41fe8f8096030f946834ae586b22f324b4c327042a0be2442c96902b622124bcc7f3106226f2487c24f0451000e00c801121b6000a43cc1e110f1240622288d490f315dc5a044fd95ca3dd2223c58709f9111622284472532006400885ab0145111622288d08d7f0cbc04f4445920211144bc890f10f21afa4bfc3871db125f677483871dad243e4be890e90f3111c00c913f0022473c050890107520e9c36986cd09021334280887892fb0fe41f083a91e1d25e6480844707521afc128890f07c20fe4787490f87520e9c77f83ed1df11afe487890107523c641d386be92a315dc2d2490f92020ea44878eeb074e0f84774490f870e0e9c48783e11dad243e1d48ed8888b240422283a907c20fcc785444587520e9c2228901088e25444bc890f00220064223890107520e9c8e7913f0da61b3428084cd0b5221e24bcc95107520e9c128890f921e0e1c7b783e71ee125461d483a712a23e541ff8f9092a30fb41f38f9e921f0ea41d3920307ce3e02480c9010c86) (q (ReplayFast.packedGroup 6 0xf240c0833b04f214cc4574279913247dc63c88910302005c2e390570b8e47dc2e885cd0b7e2764007801704f2027c701843f10b109e68fb833b1b2e008400b81a307060f242b883570406003c10382010652467c17981d70d3a053c0508c6318161d246c8884b107621943768e6304f222f20c0c8991b2e008400b858903460e0c1e486f70df2060444f83291191219648f8865125e32444b548c98b8e003c00b82010b52075c3418c930141227e1c183c90b121bdc0c0889911f106060078021040214cc0c048998706227c1e441818a5a060444c48af9b2a003c0108207040214b436a903c913f4b0c2c4800f0042081c1009277253e060444c86f706760bec36a82f291331b3c36382f8912f081c10082f5169a0bca443c1990ed5220e2b1862e90ef0c54420c35917521ba20decdd5001e00740de88411b0e03a41938021001e05fc1008ec71dce39246d68da4908306f4101800f0042080400e810d10ee05fc7638ed31dce392444c8841006e09cc13a84991b4a3ce40788437087a104c7908f090bd62fa457083bb1a1e3bdc3d0825102560424799915b1c0109de6c582771b4106f60de8877864e36aa0dec1bd10e921be2b18862837b06f40cf83c911cd06f60de887710dd21ee6e6838a90ef080c100831b0c86095c1bb8b7d117a1944100827702621a3a13bc2771b1e09d46c941bd90ee21ec48586430406080476a8257062601f449a83770a362df40de8657029e2edc49b4881856e0e2243bc35306aa242a43ac203001e005c10086431b7521a628b8b4090cf0dbc8ef48638f361f4c317484190c621044434863913e22bc49c474786f242720cfc37f033d0e5e1958daa86cf0b1c12e8746833f067c1cb80a706d60d9c195929911da0084007817f0402225c47a887502b238d413a8e30833f001c817819f0b56003c00b92990145094e10080b71b16451423f81390d1a492c76082731db63b7c1f48ed8833f080c100819f0656094a0cfc36b06ce003c00b8021112e23d4053832d02fe21d40ac82b5033e23fc0c78e2a90a3121c5f5484190f6057c434447d879232640078021108211f42bb8f51258e061223ec3c9108216ac64c800f004205fc23e885110e911f62df800f0ae614b493b85a90a9e11f41e284c890a30084007817f0b7e174435788fd11ea296c61f4841993216fc00780170042174404f88670a5a1abc0c283c711022584421808310dd12fe43f89310b7e003c01085d10d5e061470d894c879332642e685bf001e00842e88201119215dc1e4928d0d5e06142cd8371097e2edc333884110a2218c32b887702ba2472431c88302ba259a428cec305ba3cd2420ce431c8a1a846c28657123912fe007802119324a340c285bf0ba21abc1e48ddd1082218c0ae88e0879323246ee8c9910a24ab4963890b0b9a16fc00780210ba21abc0c28939176e24dc1e486670cae12fc72148c9993216fc00780210ba205fc94686af1b6a236c464893891b7236c0ae88af82b222ba46dce450d42236a6eec5bf001e3264701852d078e00840c285d10d5e043400b809f110225840418db50b1237724b0c20119fe33648788d0b094624e2440c00f004206142df85d10d5e220449a89611c37057461f4e03821a23e60078017013e219e2e685c70b7e17442d4847b1b7a276421f88f9040608043218256887f219c21f4ded9e063be46efc4591be937762bb928503c2326400780210ba249dc2d381851052125c2cd8371212e156a6dacc991b6a221a64ccdd50a66326460688969933375464c929911ed32666ea88f50706162493b8e03193223f2153c72f10620a9c6578eb69baf0c546534dd5865e36aa6e9c32f065a23da6e6c3131b55372e2b992d8994f30146534dc19b5623d26dec5c7002e41aa5a2c381168936ee04f8256997f143465f4c99858e32c2470c6a10406392c0d2801700420664717818f061a238435e8e5e8b4315cc29685a09193224446486a1193223326dac87b10d221fc6d9c6a11931227e0ad815d113d36c64cb8f0d1e4e13747374daf9cfe39f47a34dad84e622626d5c6431da936a61ae8f4a8ed7162c3b54d95801e0084103820105ea0bcc3568180918703dc4614d919b2236541808d889b4f212c14a89249133242c43b81591131367e0ac8d829b2f16249764d8d8cf20aba6c5c2771d8609cc770427784f209dc75a4d87801e005c04f91209b0b24dc350896686230b1c1884c99862a32626c0c6790df535de6bb8cef1d1e06c47164d779aee33740d68e509aef06a40d38d289aeb119c4d34d2f90fa34ba6b5c013001203aa664c97518c532ce5cd907b1885320e1208c5098df15a439944618b0a11b41e684608cfb1aec33e91dc98d314cc60641298e6204a2632c5110b29316e2c08b4098b314443ee4c5398a600348574c5786b24af41c64c1d8a12121c2c99167095118662c486188e7b1cbc4188cb2837b06f439e838a981f162c3794c0d8aee4b625f5c56b02be316a3d1c2d70f452fa601783f700b24ce25f2c27701910116057804500052f6602e9114979b191c33349c380aa270a5d0c07320d92e668ad90cb04e12e3678f8dff022e34325c1c44311de3af25a0c55f0b292cce243858109c12c6e2c390a6962f49dc296909094cf04b48704a0b87d64982001c003200d276600191469373000c81149718006) (ReplayFast.packedGroup 6 0x343477a81b10d0643bc79d4005823e02b430a8065000a3c1c01d83df07c23c7c79381eb21f23bd40648759025b41e48fc81058da23cf2064c22f03be0c041488dff1cf2019c8b590ae800b047c05686150086464c2f883c708261264082810d03d63c7c1f38f272216448c79e8e47006e03643a5874f02121c8c3ba81df1bfe04ac0338da304e603240028737034a028c1288ef506320b12082c0ad0be2047c02183c70932041478f83e71e4e42bc87c910b224639e477a8f3d1c8e00dc09f81a90e6d041605680650209047e0568065025a343408f8f1f07963c1c082c41524263cdc6d18211020a1d2a1e5c0ad025a343408f8f1f03d60f2c49588051dea09440e180a4825b1ad40968f1e8d6b00b4056844b02423cec35a871520f2098a096c02d015a04b43a588338fc20c7e3428f36825b0194082c109222a02be3418f3a815b019479885df020a02bc686802d08ae14ec0568f1e815f3cc40828615023e3c7c41980ae820b3cc430a8209045a0fc41f483e307da343478f8f071e4e07ac0578043017248c4033874b1bfe04240ef40af9e6208241168da3015a0fc41f183ed1a1a3c1c79381eb007a10cc05c8d6b063e48cc2bd8371097a166a056cda30bbe18540328c2d125e3434016893502121fa411c8dff052204b4057810500de39e450280ad011524d62ef911c925f177c8d287cb821247ac8ad8dfe823f18542268dff023e3cc42ef8b1f106620048f58da2823f11346ff8067023e368c01e91eb02561d2c3d091c91e0e44ac8da8f3704a217943f082751dea00dc1078e4705b211e62628f3c823f112c79d8755023e09cc7839193082624bc3a787750f960b1423c86fd1e8124be01982638fc219fc79b41eb8c2a04c40978da31bfe09cc01981df04c607ac3ac84131e0e41e48c987e71e6120164028e47030e472c79e86d11e4d201610f87af100a4342485d14b125601a485780a1013e3c9c12881bf12163bd2495c91d04a243e4793891f8a02265c588491d9cf2245e1808ef49217472c72348ff80da0824116914b1e62028404f85df103a09540e180611cf123f66ff8071089641d478b48f98d6a432c65048f78c0a080c09084030896487c3198f1700ae202473c9103008a023472381b320aa13bc79348f584820a047728ed121fe2f646ff48f1a16a4342476d15f1cf12386723821f1005114e22982351b46011472348db836606bc72380451cf1235631f8cac8c97002483640b1816210a432548c983c2162c245843b1619034636e80d10dc510be1e283c7085e109c257c4af0ab5208601783fb22a10e661cc824b104122be0f180cf069906660cc8494913f328c221489b86ae42720e5c47f039520ee1a9883a904f11bc41348998a122cca43ec3ef10f9173e1fa85ce90f701648ab48758c0a3fda290c5211635217e1c08d80898f15cc263484f848a29ca424c34512bd17ce2f988d48cbf197c5d6483b86ee32723e4c35d195d1dbe2f6903a8e4b16145ff427d86c609f229dc03324b914de298872488fb05c45e4445f86fe0ad2169c3790a6e14ec22f876f0f920ccc5d1429398861ec45cd42839a2e165213cc0e11875081e44c827906d236e43288007040a081c1bf834e84f32264102820104f236e47ff837105060a4c47b88ed10e90a4e10082891b720dc445082051ffe03844a3857108fa256460287f311c10a0e0c088910402227a13cc26f11320a0c13c833b06ea08141008285016e19443328293109224ac1ac856d0dd620ec16988f090930aec42f884906b215b4375883b05a71e7443d4293840a08041ce8b2d112109e63288205040209e41ce8891165a02dc142836d113e060213cc6510cca0a4c457837104f10a4e1038205000e24ac427834f06e2226a13cc37911220d5c0ee8651040608045c88903105e20e41898ff904f2318c0c082d305ae1e241498f42909f213c05f8b2c8dcf0c4c5d342838ca2226446d80b705062cb446488a1128e037437348af8ca2001c81746e7801e005c43f88af10a50a0e14180b70ca22cb446488a1128e03742b686e710a523b66e98daa91b7194444c820504020a141b8836d114224c4602857117221fcc41c8ff915e221fc332894711b6214c961895911c325042388ff48dcf2f9c10382010dd61b9c1af869d17b624c246dc56d06a20dc43758ee31141232605b80e7165a2282457c8f7013e080c10082570d0a250404184731ab1227e1ab8dd6873b0dc41ce489991da067c0de8910912f0c9c23e486580662e2c858485980c244541868f3a824f11bc0934827857203dc413484b892e49aa21fc68105610f261868dee83030604498418992a623dc101864318163b544988313065e21fc0c78188854f0564664426f840608141c08d8c83331cbc3f98c58831305642888cc8830306240c08891127a0a9c37e8357173a1e543cd87d3033224dc2bc873d126a24ec28787dc83330d5c1008bfd194e242a0c4c3c911220664137893906ee0d5c153838b0b060622153c3131b8109be137831506ae2e741ab8201054e1e52137cff30aca0d5c0ee820106260ddc5ce82c71206124c3c9878904de329c48e43c98dfa06660c08891127a36cc4bd41818302149c21f83c90302005c01081991b7a14023a4c33b056910fe35e81808793060429485870b4a36f42a4891684f30db444b41818706)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x181a046c0851e62073c762808d220620248d792431e3d02360428f31039e3b14723808d235e3c7a046c4030242112c0468f170362488c77a41cf837e37fc0428f311c8e00dc00285df1da2073c686824d1e6e17dc11c880320f248c43f38da304d6012421e8a67179a3c7c47b8f3a84733434798829504723c5a14ac005196e3b42126cd0d000a3b4479880370fc241e44018239196e3c5a11cc3f110d5073e0028ed11e62073c83c8803196e08e478b41cfa4621f9c3f08da304d63cdc21e90fe837f06fc76280051da2391c01b81cf1e6e1f8483c8803010a3cc410682398bbe182431841cf837e3b140028ed1010a3cc47238037039e0a6479d86230522177c2fb912b1b460444055827310ca104c1e28227801241720e7c0051da21a5c6d181cf041b444c78b41cf8c12177c8958f37236e1f820dfc0851e62391c2ff81bf006200ac6d18d0d039e3b448ad81091002083478b844d0ff63c7a0dfc1bf1a1a089c0e7c24100d641340e74227837e34342ff80851e623b448ad875902121c84400820d1e2e113478f841520f61fec79b84131b4604440558be4841b02147988ed10c1617fc0278c2f0a060f64036862120f63cec10682250c6221d42ed8f37076a3cf2112cef51da2086e1808e78841b01b412591cf044e08a488482c9121e0b9c94a41bf8bfe013c0428f311c8e30bc08a81bf0362069c0d98ef51cf23c9c1068ed122b61d748818a61242a3c7c1f8842f1e2e13ac3d6420d847e488c03a81cf904a3c5c311811e837f2e64768811520f6444c78b87a5089a3cdc2188f1e810b391c0428dff1dca06fc78b914b1a1a00ac08a92051da20014762804f20ea488403b84991cf2069c09f8301044a3bd438a824d0e6a459465a41bf810a37fc0df81671e3d06fe042899282cf1a0c08fc4591e750216723808500de019c03980711cf2343478b8ed10056244c08f8f26810b391c0b38ec524163b4483a8f17039e0194793922109763cf4772820d049e09346868ef5005606fc16d80851e3e086c5054085837e484c6d1811b010a086e38c878724723d02106c1671d8a073c7938ee5009e463436b8f4101463bd40538d0d037e0e1c50341cfa0ea3c5c0b38ec5039e34349058ed11c8e06cc01589130e3e0fbc73c84d300b2022c3898109138a0a448a141cf8a0e013c12780a30be6488419486ad0db9059e72380b91da23b940b38f1f242647ec6d18f17039e3c9c1068d0d0492010c46c420d84e600dc08d81b300b62dfc0428f3d0e2a41e453d86d31de9073e13980370436343408d805b2386091c77a81bf0835059e72380b91da23b9401b85f104720a54793821b1a1a04848e182471dea06fc16b81cf09760f041e384130092368c139820d0e9e1d4c391910302cd073e7238ef505ae34341048f3d05f22dfc4c4805b039e44cc78b42959c8e02e476882391dca0a54686824923690a56283807d024210040d989b7131a091c0ec423984723c9c77282951a1a09248a58e8106063c5a14ac10d08c600dc03e8401036604f4046912b0e2a3cdc83c87e0847304342318ee50436343409e912b240a3cdc78b85e504ea2172064c0c91de906fe0db81b11e4e448c72340b9800a3b92056c1bf1c8d01462928ba0800b001478b80ad1a1a452c79882951bfe492c79d829700a2043409585d31b4501460288f07015a34340028f17052a37fc9258f3b04723c7c8a58f31008601b4104822d017223fc1ff8f26852b02b468680051e2e0144783914b1e6208e478f829522b61a5c08c875b1b461dd489582c1058b09d479b4239815a34340028f1722963cc430585df04721f046ff4239815a34340028f1700a23c1c8a5804300da082411688d9025e1afc12a4051815a34340288dff058a3c7c0978238858b01446ff80051e2e0b149258f3a858b01446ff80ad1a1a184416287551b4600f4095917512163cc2162c0051e2e02b4686806d07ea0c2a11cc0511bfe00ec0568d0d000a3c5c8fd91791e623cec11c87e70e9641e4084880310b2456473c83f923c63c9a11cc26b04ea09cc79b8da3086e433a028c0051e2e02b4686806d041208b402e82391b4600f4162810d22f23cec83a8f310172014479342c5815a343401d80051e2e01b41628f1f08920c2e83a8f30858b02b468682391b46017414a80f5075e001478b806d045a45e442381311e760ac488a89c70eb241e43f081371e6e09ac21b89c901de0ec44e58b0d231508e602e80ad1a1a001478b830b0e96042488a80afa2f23cea056c2391e6202b4783802d000a3c5c0578251a3f637fa057c115015d08e60568f070bd600b402c860b07fa215c40e84571e6e3cec117c6811e3d02b602c80051e2e02b4798822f222a456c79d924b1bfd08be016875920f248c43f082119b4644ac79b40ad805a016405682111bfe0a544e187150e2641e408487e1045e3cdc2d6912b23d2368a108c00503d747ec78b40ad83d63c9c20080ad1e3d07ae0028f170c360f6c73c811f86021b5c77a40af852a02bc3f08f37023e3cc433f86851e763c7c1fb88f8823f182c1fe8239021224d2064c6d71e4d02be02c874b0ea60424881911522b6270c79d8f3107ee1a0c78f40ad800a3c5c8fd8dff2296484c8438da304e6175c0574005815a047c0028d0d005a0fac1f283ef1e3e3c1c79392132246368c723811b0dae) (ReplayFast.packedGroup 6 0x424c73c402b8c3a00ac6288d0c805700cc78f80291e0e01f401783f7005639e402b80751d8a482490592371dea01c479e81ad171a179c0438715209e0edc20b84191e6e16bc6d14075805639e40198f1f00ea045c77a407580523c1c1fb89c10e2a413c4808f370cfe3cec227806f80523c1c4808f370cfe23f479d402b8056134c30e807500de415c78b406f80ea482c76290931dea00a478380331e3e0fdc101805b08a601bc6ff404f823e37fa019c0331e4e1b4479e868502c100ce0e78d0d00523c1c01584d309863c5c1f286851e6e080c4cb909300ea3bd49058033036e3b146ff85fd009d073e01584d3112a462479384d1132d06be0148f070d0a3b9449f8f3682cf1b4c79e411780523c1c1fb803b212639e436b8f410da63c9c2c78f3d035e410a037cf1f022e03d40148f0707ee01f40b3402b80523c1c8e68d0d005601bc78f8b8d03830fdc0b3c13b136d01be0158dff0067059c106402ba39a34340148f0700e23a049058ee51e763b140158f1f23f61a1478b8f3707ca016c307893f216e0f4a015ce811e76112c1064029805234340198f3100562214768402b9dca00ac0198f310052343403784d11cf20014762818ba412245a037c0331e6200a4686802d849e0212014c0331e62062c73c802924023c5a014c02b00663cc40168ec524123bd40c58e79163a3b440a191231e4e06dc10081c11bfe01bc0228da300521c7c26981a2838300b476280331e6200ac0c58e79163a3b448918f2707de482477a81b71dca1fa408a925b0eb9062e01580331e62448c793802d1d8a482477a81b700fa062c0eb81c10a02265c1808ed1048628320e0c02b00663cc40168ec524123bd4902808d86023b42016c0331e6200b478b920500a100b601580331e62448c79383ef00b600b40468e79035e022c38a871320f242d48af860f1e76098c772408d81723b4401580331e62448c79390931dea023423c41bf809a4642046c5e9005a2c9c16c923c80cf39e40228dfe809f01146d14033805601342628f3d0bb6013c03380331a1a0234762802d23f241e440181bf257e3cdc43a8f3b039e43ac0e041cf87e207063268f16837f0234762804f0056131479e80331a1a00b48fc907910061d4440d82d9093212f41ee84051e4d023601584c5009e0c4c3169221097a1b7a019c0670056013403580331d8a17fc9108241045205d40514033811a3c9c033804f0056131479e85db037e00ac2628f3d05b247e410780331b4644ac1628ee4837f41e440187f90419023601584c51e7a013c2ed804d097a1c0c91092bf1dca104c7628f3704ea0b64107874f20f21e0440189090cb1019e768802b00ce12f4910808581723b12033c04f062618b401584c50dbd013e01584c51e7a176c77a80671d8a0804910804f093212f4125823f1e4e3b946868ed1080a01643b0881d1002201c4048f3b021241bc881915b10f637fc6d1924b008a236c4cb851c80cf3bd401584c51e7a176c0268067010a02e476882451dca3434016808d097a1c0c95f84131e6e1f8413a874f20f21e0440186590b6218ca046c067048a34340168ee5010a00ac79381c11cf2015c0d7925509ea0842042c06700a2091468683f10419019e05c8ed100ce343401584c51e7a01340468085097a4afc0b0cf370dca3d02042c02b1e4e02140e08e78811b0694136904d1e2d021620281af1411019e015884f00a302e4768404f8bfe18da015c02b1dc900c68898ed08057014478b80851e62019c79383ed0062134c01581cf1d8a17fc0278e47244241ec046849907323bd40da82390a3a09043ef88f11da1019e01884d300a23c5c0df8dff0056019c0e78ec50bfe013c0428f31221642ec2928f3d0146176c0b082411e3e3b441f48b1f222e4342018c0511e2e00ac0e78ec5009e06fc6ff80851e6209340b08f1f07d200c20b0c8d9025e092c12090af044900c60428f31005609348858f3d0bb6014478b86090c66073c76285ff0056093485d8499037e37fc033804f1c8e200c39a82810452028c050916f05a206940958e791b4604fc0188160850300ac12681cf1d8a092c1208ef51da20c0473c81c503390936042802b039e3b142ff922120f602341cc86e084734224114408d839e3b14910849900a23c5c0428f311e4e0fb40df8dff0056019c2ff804f09663cf42ed86df0496473c11480a31cf20b440d284f080a300ac0e78ec50bfe06fc6ff80851e62391c617924b0a063cec83d808d1e3e014479383ff23163c9c24c84d309160e6477a81b520e24232028c5ff07b218a4768850300ce013c0288ba1014613bc125891c811b17fc281907b00ce013c46c812f084e092c04f918b00a2074c27b848b09824532015c1cf1d8a06fc6ff80851e62391c6178d0d005602341268f170472100c202922120f63c7c79384b7084e48745d042399da23434798828121ee08e43108f3a85033434768805905023cc2126cd0d011a3b4402c80851e62391c01583f1049a0a0678f8121245509360428f311c8e00ac0e78ec5235e3cdc3d2811b049908e63058059009e0a5c40e88130bb2368c79b843d0502299a046c0851e62391c01581cf1d8a023479b82391e2e1e94090811b1e3e09369238da2847306fc65b8dfe811b073c76281bf1bfe02147988e47011a3cec740823f1dea06c43408f1f0806)) (q (ReplayFast.packedGroup 6 0xc79883e31e2e0fe479383fd1a1a00140e28e79060200c2002c00100523c1c0018f3107ea3c7c1f18f1707fa343403688471b463b940018f3100523c1c00083fd1a1a0f8c78b91791e761774002402f80063cc40148f0700020ff468683f51e3e0f8c78b91791e7601b41fc8f270bba07344238ee51b4649c47628005a3d20014139874f1da21dd43148c6b21ee37fa000c0391dca20248818801021200cc78b80291e0e0004686802f00063cc44e18dff249643dc79d8629102e3b42019c03300523c1c0008d0d005e000c7988c2d00b618241c987571e4e200c4008809209e42d4881851f0fd60bbc044856708121614243878b0daa1ee47a08f3d0dca2ee408d8ee480673bd40148f07000234340018f31185a00e440480331e2e440c15f8e7907ae1b8201cc0291e0e000c79885dd21d618d40168f1680670e4c3ed402d80063cc43058030800300cc0008ed100d600e48a08e471dca00b478b80031e6200a478387571006413c4ad8f3d0daa3bd49278f4080733b940018f31005a3c5c30480011da200a47838241048a3b1477a80390eae46f4470403984823b1473c806300063cc430480291e0e215c01d85dd185a1d5c4018801209e41e485a89cd03b648c409b83d3082610242438da304d6161487f8993077100ce0018f31005a3c5c30480011da200a47838f27006609041228ec51dea472c3ab8e471006200410f90b511d900ce79380031e6200b478b860900523c1c48f84d1051e391a016c031000300b479b80031e6200a478385dd1dca000478b8b851e7608bc0018f310c1600a478385dd163e200499287cb1b45000605c8ec51dca01040018f310c1600a478380391bfe000401988d91b464c9478f403980523c1c0018f310bba017440e80ae800301b405c8ec5005a3cdc772804100063cc430580291e0e17749258f3b103a456400080611006200481f8e79209e042420988f51b464c948f18f1f1e4e04bc52f80ad013d00b605c8ec5008208040018f310c1600a478385dd0c66200c400904f02120c746d1802d1e2e00cc1258ee51dea456c1808dff1cf204ac02290af1c8e1e7c793403380063cc40148f07221227740958f1f1dca11246ff402d80523c1c0018f310c1617743198803209e0c746d188010f963b92015c1c518a5000e0158ed1010a00b479386d7000634340168f2723ca39e40258e47027e00a4783803900663bd40d487a70209012e0018d0d005a3c9c8f28e790056062c768402d80563b440018d0d22963c5c30a85f305a200cc0148f07005a01a473c915f0f5e1cd40d5818b1c8d00b60018d0d0be60c1c0208033005a00a478380a10146248494c8b9b06523b9477a8a57160a2c3c1c3849e806700b40018d0d00523c1c0198f2707c2452c78b402d80063434015802d1da100ce0018d0d00663b14020804b1e2e01b430d91050145012e0018d0d00663b1402080291e0e0f7c78f868311b2013a001c0031dea00a4783802b1da2012c0288e4703660164410816680a3000c77a802b1da24824042404b8192000e0158ed100b200a4783802f185a00cc762804b00061d643ae904f22061ecc5a3808b1e4e06940d881ad1c8e39e40a1913320e63c5c79e90d10bce16141db91250812159c24d8100809700a4783802b1da20f941fd8f171e4e44cc10d400380563b4402c80291e0e00bc00187a10f5642d438e8b470116022479381a5035a04340258e7922663c5c86884d32361000e0018f1700a2480473c405180560232001c02b1da201640148f07005e0c044e28e790522000c3da871d011602240d2810d1916012e6ff81151dc9000e0158ed105fe271418080331d8a43440018f370cfe3cec6508ee48007161402c80291e0e00bc0ff8c2d0bc617841db84870ace1024001878f0e2a1c2c5a384e2800710242c28e79040200a4783839f185a121c1d985670f1e1c2c2718a5f1c8e01440258701015203e40018dfe80a312240a0877680670144015c0291e0e00ac1248243048e34347628ee51dea00bc01983e507f63c5c793913323f639e46ff81ad04e204b438a40338066391c0148f070056090c76285eb0492343401782471dea3b9410180551e2e016c29d8da300ce1c5483c87e100de3cdc78f867f0605019e0148f07005e270c4e0806680df00a4783802b04863b1477282491a1a00bc419405580523c1c01582491a1a00bc1238ef51dca090c76280550e2a1c5c82790790eea1f8479b867f1e823cec1c381af00563b941218ec50492343478f807500de0a64161405580523c1c01582491a1a00bc77289c304a100ce0148f0700560924686802f048e3bd477282431d8a06c406d8753220609c46ff81eb07ca1ffa015cee500aa3b1401991cd1a1a00a4783802b1c8e04546ff91fb1e2e0f9402d8235030e059c77a4055806647346868ee5022a1dcc6ff40338066473468680291e0e00ac72380391dca2f4c6ff80550f561c74138405580e20c7c8e68d0d17a637fc02a80330056391c0148f070bc6491479386d11e7a256c5bf83e51d8a3c5c03c920a80e3473468680291e0e00ac7238f1f07ee01d40388ef502aa3b143b98f1f239a01d4686802903823c1a03acf1f1a1a04847724071a39a34348498e7900ae00a478383f7006600ac7238039010e1c54827895b02cd00ce8e68d0d0056391c0d881a71dea) (ReplayFast.packedGroup 6 0x1bf40b388e307420e8c47286690b06119c0a0416791c6211446b82b5067612e20aac10102aa238a0b0c5832359055637e82b511ca0e0433488c501470aec05141438d7a162c42f88c482731f4c44141378cea2392057c893026e02bc15081010286233c2c083a507421bf409581390fe21f5c85c830509c1050e04485630ada25ca064c39f0746233c45f88d70dfa0322082c4670b2502be09b80890afa02bc3f6877920222edc474814f119e1bf41d288dd106a232a057c137015e11f447981010b02211446788bf06b20412057c845015e2372082c563074a0e8c37e82bd235a0cdc84e40af820216042be8ffd236605b40828563073e050c05786a11836402c6154143873e0e944998f51029e129c23791e0820b158c1d283a30dfa04ac08291ad0ffa243419b879d068d02be1cf83a5074615a435080ae826f04dc43841419a3a116a09bc18f026d04e61ac83a507460a0c19b91ac826f224c855810107420e942c084e10e161fd4467812b8ac61bf42ca4101811223a205cc03b0ee10226044812b11c502264698101011202e4285839b026e1862044c1010ad204ac09c896508c616a428380b90c3244f43588577114e07742c280888273118c89e85770aea04e423185a90a0e02e40a085850c321ac40444141825611944b6413983ba119445541378cd21ac409b40b98172233a080c0b90202253c29681010172372c4a74101a51a040209bc3a507420e8c2c2845b0e1a137a044c3a507420222080d299111204ac4b18101026e22c42b881dd12ee063c2c280cc826f0dac30c837f181a1b3c1ca412d8b3a15dc7a8904703c20e6c05884b08257149c22f8587017204b422f85870b4a15b405c89430aee228c94f885508e604aa096c82d129104ae1cf83a317e5047e2068020819b0e941d080cc822f232497941138aea4b3a05cc0b92092235a085c3d520da16dc00483c481b70f1426340b981b6042c94f80b88217036c606410182021464289897682032224285888a819f0f5494981008173033c42280b91125033e42d80cf114d04261e183c100124762082c39f074a26f435090bc81f31b9425240db8a6614b407c850701b50226044923481b7224c06d8870817311cc05c41018cea0ea207cc5330a0e4b442c492ed10e2234c42288c508e60aec1bc8359172615b41cf83a30f2a1e643dd87b7083e108432b80b701f21f0c48a40f9873e0e84041840681e3192c1e140e986ae0c6c8b18af081b723741cf83a50ad6056c3e88c6c819f11a405c40cd81121f6427040c9a5ae195c41b87bd084902e61cf83a3183e15bc5da40afa50e1e3a056c4ab0a7212b2054c2190c82096a051c0f706f211bc2c182d3213e18bc19987690fe1027e04f8fb307ca3f3a04fc3fd07e23e6a046c2150479022e5788c55062102261d183a50e65021e63881e8810b145c4de8835107214f43e9886880f301cc41e40758182097415c870f04f901c6607819c80df01bc03889e702be28c2038c15902ba29f2037ca6d144a056c5ad4069a22a1d7c89b402985ba208c109400f801e00a2033c00f115d0116007804480c7003c0664061801e26e202ec00f0d49016e007843880b3003c4ab4055801e19da028c00f1295013e00789448077003c0b44025801e033a010c00f0ba900760078024802f1024392400f840a003c10088b700ba00841ce85cd0b7e005c00e803b0cce09bc06f847f022500ee02e88b7001e08141008021073a080c01d88bd009e190c0988256809f080413b403b80ba22dc007803b040a0804010839d0b9a16fc00b801d04de1a3c0858c23027100ee32188b680430e5c1018205002e08040108577009e00ec1b887c3050e44f4342884704ad013e5a28e3f1be2230c421403b84de241a010c021072e013a010c03b04d6008201dc39704de38fc1018ee71da6369c700400f916e16ac0074021840e3b9a007c891001e00ec45b805506ae0804010838d0f2a30140de4021840e09ac0de400f807622dc02e805b001e00846d5832702fe060402881590dfa2232028c201116e080c321825704de17342e385bf0ba238d47188e331c82177c30586311006200483c81092462077c6c18de102560b3a01dc05d116e015402d89591142014402c803b0312080c00b80211816221c25f4059840209e448880591282190c129405991420d940ee85591ff209bc6d58925064e097449882c70671014645b805d00b62564450800f040a080400e885300a2016407481890cca1d24143405980c2244405e8d9305720162030c20118750146429887f1142003c010894718f2014405f817f1b3e24c2028c205007631e4813403b8b9a16fc007801d122203c401d866700a2368202ecdd5116d016e44b8daa80ab01541bb819f00b5015645b837700aa016e1bd805984de249202ac3751d4d014632b8946809f233437e88e680970dbc25c4041818a2fec460403b9222228406289468073161c293882c8067158c94b89bc806313a42ad402f88f6169a016c5630dfa315a014c6a50af605a464440058d1a191c347400384b2010412a400180063cc40148f0700020f8c78b802d0bba202c0018f3100523c1c00083fd1a1a0f8c78b80051d8a3b948bc83f91e4e00bc2778e7910b23b443148c82805f000c79880291e0e00041fe8d0d07c6462c78b4005805e3bd400080291e0e))) (q (q (ReplayFast.packedGroup 6 0x21c37e89a28503159428a857e84730b1c0ac901481cb08e42c592ed056a2394146810706fa039423782da81cb19941a2833b0b161a0c2ab828b1bfa039421a8433085237d417783e307fa0a046fb806d19950df62c592ed020e08e4146858d08de136a1a3c40507f234c211cc6fd010d06061938180845f122c29191aa810f08e4630822f010e268c04382fb820e0a34700426d84da32ca16dc1071bf20a3607b8aa8845f2e1c02a822f0cca197c343863b004108be6308b8700aa231c346868b0c7601620b3c6ab0c7e1b8a043c16704720b6c043899083570db438d4077891613ec03b911082cf0c040b3822f035608e2043cc6106ae0db435e82b5181e04dc1a1834506ea19c401082210d560a3460b82fb016e0c4c0a7808682cf08bc2b2862f0fe61cbc60f87fd0f3a0d5c11c836d06ee0e341c582bb0626059c332821886731a74301416782ce2bca117c23905b608bc19c836d0cca097c143821514750ce62b1862f067228fa117c2db22aa18bc11c836d067208bc51f43398ffa1e745df43378b061024233845c86670aec45a431d86ee36a211cc2db0b1a08e42b1831d13a6273c4ca846b0b06165c3f9872f195612544eb898b0a4a1cbc65589d723a2053c418835d0f921ba439e869d0af21334241907b1d790c7611c831d063f11ac4d2431d847226842b185830623090c2cb423984720c06291848b0b161af43b582d7981e406427d423988de08e416d852b030616342c586bd056a30cc18086f31c920cec1a284830d021a0c037828705163ccc9108429086a3c2490e83e31e3108e616b858b0d7a0ad442f86f31e420cec1a286810d0608e402386d885af0b6c0c1858b0d7a217c7948e49238e01bc773851b0a2a0b5a185c4ff09f6065c8bb4307a4420a22180c1831e420c047244303956a2b1404289f4860311dc03742ff85fe0c041f18b0086033c3c1fe8d0085ff3be477f83f119fd0bbe0f18c9485030a0406a801c85b70b6c7fe858d090626942358f2085b716347fe846f09063c8216bc2bb143d0b4e572909b11a10b3e23389de858b119c4c742bf857e2c32160c54923b50afe9598c0685030a0400e407b814a01ea14ad3070b9e0eb47c8408582ba021204fc09f11750a3e2db86ae8503243c05a427d89221a6a13bc3531149098e0cb826284eb157c2b08ad284e725e42cb42718d422b4a137c3150d422102136c48b0af214da117c25f0b160e0433c885f0d821b0c1174263832a0072129c53d10690946350814f058e0c5481c424f802a00240c2424d80b619d40a8424980b64772123c517213909160ae81b884871ff41a988a8846308c404a9030842f190c1978216847b194431c4239865e190c37081810dc6441c764823c8427235402d40b1842602c44d58239158e0af4551416184be0e040b04239836e02c44d58ac705762ac20b4c1690d0d086e02c868683570db40d5420386ba07ba096cd6b21b102c610d8d97043602c411c89ab0a6647dc101812d15a908e610d80b118d2292a096c4690259086e10d8adc845f01641c8902c8437086c4d58377045d08d655e86a115b108be37e835910de0e32106c32d21a9081e103820c845319e41c0825f0722475a112c63f0d0d087e2b1859720964b5a10dc213158d0866397884c84274a6405842118a861db2101c0f7156107ae3328c80816302c44fe41df81ee11a415d812d817e077a058c1eb0162412409640b1840602c2044c0890755083604485b4840f0224383420581121c02101cad506b22ac44d5820105762b3c18c808307122f7c5de420186f22ac20f5cd97025902c64fe80b10b562a4a0f4c0790d19048e2b486a1208102c605881230259070615c825d04f9048e53b89ab1b2e2d0c091904916d1048e07b8a21017e11a43a2872d0382048a0efc72b0ab102c609680b1158d076e2b88af083af0ddc84f41cf86f60c420e0c08316cd06f605b83af084106ae65287f3110504b656e812d035626aa0dbc3810cf240dc12f84510c4e1adc5ee8059035f190c5d241ab958e27f42c1846f0dfa158c6b98596825b2b74096819f86fa062e33c91dd2276029c19f92b1055e0cac82f412da1564a9c4d58a4b1562209c55140b1a4fe411c2bb81e10b120e6c30c913d181a02c409692e10ab506269368af6830f1aec1d441818c8602343704167842a30120aac56302a905861a7825f070219e4228903707221a6431380592059055696b904b11a1050e0838e00820315c439f882f11662e42071c56111a10336248802081130404071816702c202240aa88cf06ae03340a1837907160e3418c8315056e0aec43888cb117222fc422817f842a4b520b0c089020215940ee83a507461e742c1854482ab4a6407181870201038e08080890aca0e941d180cd03ba0582066c1010b06038c0aa88e3119e4a6404481010aca0774438817f031e0332071c6fd020102be29883291736310c35685ff0dba1b8c02d8cb30c8619c432f87b08113022447480af1125032606980e3003902be05780c90301061e438851108be238a0c0c8d30a3621c20bfc8710a22238a064c0c9015d045e2fd83c08193032408b88dc82d319c402d41178a2a234a064d2f3016e23cc0bc856302ce045c064416791c6143c469414188d6165a057c893015e05040aa90ab12a9055622f88ce828302240aa88e90ac6) (ReplayFast.packedGroup 6 0xbf4008841b8dfa2b0a203c37f1762030c0088ad50a22158c0c78a4715720eae18b817b82f62bc21d3c18f06d3067473d40298bd200a217ec0c3033a00442038ad485c3158c831429d86360af48ca4221844229bc0ae8a7e844305640ad8b5c837b0c6c1a98388820b0d541bc88808023004437e810482f705644ba415186d231f2082c0c3020a0544058858d02f611441cb82fd031e120c736417b818604140a880b10a2216340de817b123606740c785351cdd05ee05885110b0215840ce818f17ee2ad455489a3058e0d7c1bd831708ea164c3f888110f061e24146829d1d7d0546082817b135e0414170817b06d6030c05885110b0215840ce822106fe437c08385110b021fc4408899b150e339407b86691bd205443678c7c85c3030c153c18f01610886224859282f74a2495380ef018602c40c7819d1b12105c4c88d7508490416061810504420a9c855818f0a2216042b0840908ce164c3f887f30fae1eec161858106de158444c84e102f62b12153d0ab158d08860618011020a42ac563818f0a2216042b082a708a21ac411085930fe21f5c27282c3879a2b02153d0ab031e14442c08561156a2aa42338317058e0dec1af85930fe21fcc3fa87830fae1dec3dd87cf09f20c3c1e881b903762a2c1168ac5029e01f4321857b04ae0824170869d0dca4ae41d78ac1099e0f3424284e0820b030c0829289033a2b1c0c785111cde04340de82910cf2114473a86c70d96399473b8e710c0a176c16190c30c6106f60829289018606740088ac7031e2fdc28885810ac2119c2c98e6d0fe2106c40886ad1cee2aa456086e5079a39cc73583370d0245f41d341058186041456385110b0215841d54105818606f428885810ac20a9c95384510d6204143f884290fae4a0452242a788ce14440c78439147e0a9c55344398ac214442c08593031e1fd427c87f10f060dec2128a41062e0b1c0dd830f00fa08b451d832b202d109628885610b02164c3f9872f06fe10944398ea7151106f62338561037a10d628d8ace88371fc4204878b090e2b121d5c3ab020906f62c1844b0b2505ee24286ad02f606f21e8c6a120a50f3e0ce8e6e854f0c5c15343a38b023192114c675004100461d1801080cf019c11441cf831e073a008c3d100220f3c086844f0a2211d42c0843487a3004408683cf089e04342b0851108ea16042c987f30e5e288452181e106e2058408682fa879f043406180b1254e0dfc1e7836b21be11d42c0843c879f0434077841a81770f441e780ba802310e4008856101862b1c2c085110b2a1fcc418845c88734a2421c445da5ae2a6a21cc45d002210e485585810a22119c21a445d887242ac0618ac6889b1b3c79444398022030c22685610b0214442ca87f3106210a421c444d877215842148a4a88971fcc397844c8023004494480c30895019e1c08c0304be0db415992b101fa019c012933b12e1112e0ce8ac7080f063c73d401181864a9c2038ac71346158455a80dd0b0214442ca87f509f20dc40088ac50af607ec0a7818f0895101e2b084070b0214442ca83ab8fe61cbc1d544078ac2101c53b8af116a906f62bd81fb037a133a22dc5110505115e2c1815485ef0d2419f82f688a74c6c424444f818602c2226ca4b15e22af2214c4290fe504063c98101191d091e2c18246848b0c5c122444b862e06e2071c5830486038a061d2f50185112623a8d74887b087c54240ff81fa03fc00e4439a5ae28f221bc355147910d68518a9a88531cbc212caf111822a62210c5150065062696b8657018a0622061c45f0185107e82883452512107a13fc3630cae2304062873f0e8a31743c4876504fd107e2d5836b01ba0e7485686b88837369420bc0c12291101e2c187c701c50f761df868887b727c428d8aaa87a7096c83d809e87974b5c54b43b98b06038a1cbc46f072d0a2e03e828a876716041d9437d88ce0df211cc35d047109362e0824c876f142462d40118a1a00421dac08701610ece2af8c1c875b15cc58b434d8aca164a103c3791559030e10380c3060711ac565423d864e085411e42d38ac60d3213ec56506ae0a0a110c46708d62d8a103c4670187088437e80c281e70e5419386da81cb160c2c940c393ea0ad41a2833b0686239435e8563158604dc338858306022b1428b85930fe61dec3dd80c304fa008456083b1257203cc32b80b701ca2a6a061c69d072a2ad41af815d062e407a05dc5591722030c05d86530caa081a110c22105a627e42b183ac85a708842b0830305a627c2181c56104420c0c1d6cd731fe90c0e2b08359005a27bc15a858311a20d0c18087f313f620c44de89ed0dd227cc1938766805b0de401642218b06162c561821f1536239433a86710d7a0c0437b8303068a318402c802104423ffa1d5ca4315e22ad21d2c5610abe28d2016c2b70cae00b21d1c56105a7160c16943398ca20ce21d0c379056e323a1cfc15b16a50e663508317058e05742a0429d853a0c3a1cbc46713a90e5663086ab00410d361ac828285df001c177834c87271fcc10cc8310431021e95380868723060c724428f851e1b6a10cd2a504310e3683d889d050d0e2e338802086fb160c94d4285921e0a12177c65119350b6e2a3911884b3186c12c41b5835a33620d0c1a119b233f40da8d0485172e548d440e5851617e4142408781ca)) (q (ReplayFast.packedGroup 6 0x291a17bc36109ca158c11283290b0616543f9872f1062468429b86eb029e1a7432882f68a7b19e434542f785ee14ee1c08679185210e2272c53b00be2ff429e89a915a611fc1c0867909c914f6284851525ea2b3a02fc10d00bd0b8615e8377191d017e170805f261a14ee524851514890b860b2805f85c228f43828a43057a0ddc02f42e18e0a0b842c1930e85c32a6c54282e10a734bd405842e18a721fcc4188679186a0b8229cc7dd076e299229bd00d234e28f2292c2bd149d147e34e9160874b2ce43434225844a0b440db812a844b089420d83a505a204ac38284be8a3b1bf451644bf8dfa27d21d2c22508360b4409583a5097e141c976854f101e147225fc2250836158c25f451d93f227bc5fe89e0874b089420d83a50b0612fc28e8509146a055450b451d8186160c51b8155143112fe2c185950fe620c425f423d847a27f2112c2d1044a04aa272cbed009508961c0867908a22fb435d804f0cf6089412444e197da11fc02544bf93f24b5c4f7434d93f2278446089ee80a7014c1a644ab85a21c14095444ba30a112c447887d107d12561f58fc0886f358c67884dd1a8109f6288827c872b1b4417c43398bde248a0dac1a903690b1623782c4858712544c1412ba5120b0c37e812a84fb14242878a30825709f416180110b02140c19c89fb0d5a04ac11ec50f13ed04ae1ac856306f204ac84e87f3056e20c44f689ef047a418a19cc3590ac60de42c083b70a121fcc84e8831056e418c62289ed067227ba161c9f504fb0044281827d0dfa106c13e84d3033a063c1618ac512361ab45218e770dca39cc56086651536209c23589a308fe39b2161c18f0ac614442c082c30b2611ac56043938c860c9c640865b0cc212aa161c4870a2216043f887d70586138213ec4d3074d025e04b809080234a2400842638c861b8a025c68b0d1a00b631d804e8023140c025826301622b1c13e8011005a2a8c0bf8a92802300444fe427d80962b54131c04b09ee030a10cc36d06b21fcc3fe86e7043103ce13e83130725012e02580f302ef1bf456340f398c21af409b88e50ce2008431f80f302d71bf4545404b8a06012c0588ac709ca0de42b183590b06427c2358ace80970c0402541659542145454e404b8a06059428e804b02ee0de423f856318c204dc0278c8102d6431c2c1843682ef12fc0b2c5070193318435e813711ca19c41ca80210c7e1b62025c04b0191034e23f816a819305dc2be836f0a3a158c04390d30fc61e6c3e9851f02ca0ca4295816f03f6034c064826303aa01b435e8c5e8a3f2eac31790ec8a3b0bec23f8c61026e013c6408a8a85f70bec4d144e5856e2a4c2728aa2897f0de404390d300bd10de84e84bf086d017e2c1805e8a07095455343cb83d612da12ac255253209541ed83cb07b62aa405784f7155e2ac41db87f310623594170869d0ca2180c543439386da0e4c09543cb87960952280c65119010f2e55485010a0613dc55883b70fe620c417083cb0ca22ab423f8c81150d14065548ae309ee02c42808503815e2aba280c58106b2158c284914e89ef0ca409b84eb11ca13d6338839489e314ac97b44eb8a56152a12acaa7251209541edc6fd155109564f88255155228fc1ed83770632160c13e42559552116c5728ab10f361f4c5ea858310d22aba029c7c72621000e12a800300a513a6233840918de45ca164c5090a1e2d92094c46f01ee04a4072416b81c2199489a827882970b240b5814b2299139610a827889c7098405a419b88de066a26dc7f1079a2b7a268c2bb08de20aa0b9c0e502e61182265c86f066512fe2b2889a81cb11bc072445b8b020ddc1ac86fd0ac60c6422d41eb88fe07aa25bc47f01c2199444f827881d315c4074411f809e047a249c6790d19110e23f80df25f904062b8810112063484249422388fe088a08fc44321160ef408f43f3868e12da1a7c00d0012068a0a2c14502e20dcc1a7434787e60d1c22e43f387e60ffc2008d3483673c9468481b31c8512ee6a88fb707da34fa25bd1c11a9d12ce02683c489631be437a854f0a8e1b2426542e38c3e0082056c2e3076214643bf87bf0159099621e906a81fb03f413244ad856e2be2255c05b0db5074604e81d0894f1434348449f863640940de40918122007224dc2051651125607b89f08923195c96b8b9f106d12162c292ee88eb18fc02a44398cf2114435d8bdc8737161420484651ae1010602092a7073501be0378c62873701044ff8d9709220e6c50a8a1d090a263a1cdc491215603bc21c839b018e366c23a898289234a7c244c0a70d9e1862242d0ab01de0ae48558c3913d101064ff8d97008111e631f86630d1d010602089f488ef1a845f54041808227c44c182bb175e260a020c9ff008227b42408c8118264ab423b89e10cba198c0c3805b00b227cc873924d058e0d0c658848d13f511de321832718163134215404193fe365c020447588e627da227c44f07a9010602089f913e227bc3c88982830f19d40c3404193fe27e44f889f525a227bc32b804113c111a61bc8315058e1bfc082445d9f3e3f5c1fd8d50889f2e8421e444ba30a223c697444993ca28ac0af8a22887b188488982b088333e1c6e184191f1d10e621c80c1017e278a21cc981018a261a212c6bd0751106e00882fd084a106a214c63f004110968558407880e) (ReplayFast.packedGroup 6 0x35c05a80bb0ef208941e5835f09a602d44f089f113de077412e837b058e1e243f8823d0fb9035e05a822513e602d44fa80bb016a08941e582a906a6158c2c084d3016a27c44f78379056e08f484e40bb81ae42ac05a822502aa27cc4f0835d13f2158443680c313fa035c1dc87f30e5e20c41a691d10406054c37586e9180a107434f819b0a7e02ec1ea8ca31f35035e05a815513f208944f980e313e9034609589f2816b4a64019c033036e0242019c0910066027e332827908fe07ac8ea821f015e4882019c0910066027c05784f7002205942c1856503ba02d45618ac1158a102406b80fe816b15941bc82190469027e01981f3013e2ad45608365016a2b141808531158e03441978a8a813f0244019856506ae08d43f987fd048620c43ce8ab7201a30145ce869d151241ec18988df0c8613ac2618bc71906027a11acff503e7119c18141638156126a079c37901e503d635e852b06162392019c09104a2248406e813d08c605e43f78033159a058c55b40338066024412881790fde107c55a80b5158900ce048825106e212e40bc80dd03e61c0c3f78f0900662ae455b83b1157500ce048825102f2249c2ae803304de2b32019c09104a203741b881f3124204f4231814f00660244128892101ba04cc07a89270aba05e41b881f3029e1fbc25c835915a60b1c18a92b5046a1f143bd82df04124b545484235866e0df41e6866911ca08d2128c0911476027446f832f0c8607ac88983d3148900ce28a8032816b160c05a424d88de0b3a111c507068d087e25b8222841715a41e84207858a01020ebc1a50835066e2db824c8313140c59f416d834a0892095c2d102550046168801081ab0354271416585a209520aac1a505f904e60d28406806f0d7c1cc4029806e00a2019c2530065024694c8090826b0c4c05340d7890a1fc2048c0d71536115c0484101956a2b1c350850924ad024606b80911585035e08080d701222a7c09a8aa300be2a640488a9f02022a740c4816508e22a844bc8598826b017c54c856102d22a840b8820b10ed035e22b80910202017c06b8563157205544d3813502da04e441c415582aa06260b88b0d0ee2012415f41559572158c5698a8f0a560cbc04e825103b1035e080818902e2024402f815501622b540fb877106760cfc05b80d70922075c55841558b02055408081890122158c0b8805f1572066c5568207056e321c105c69d130a23bc79f419b8122082c4d382bd0335082e1c0809100be04040c4817103ee1dc419f80d703af0acc21c8a6704d90626048827500be06240eb8abd046a21da0ebc4670b02087a0c4cad5157205a4569416da5ae35941388ab881ff09d4235909923361642048c0ff153605b444180ff0122268a0b6c0ff0202017c3f9883102da2ad41ad89bd0ac61ba46048ac482db024405881010fe620c407f805f156a0d6c0b485630dd61ba4562869d0d3e05c429884cd158223bc2878f4f1cba082c01440ff81fe220c0b640ff81fe09ea0b6c09101fe267209acc070d3a21da07fc09101fe158c09a41638abe160c1394135857a0d542c1846f03ad03fe02f85831342158c18f8310816b11ac2104091820202442218a8a812304043f6856309720cfc5db816302da037c02f847f0886024407f90c7151202d43508a90816b321c1bc8a86812302d404881348203040413b81890202160c13b856500be2ad454d839306ba11fc560846b0b2e1fcc397883123461bac3e480b70ca22e0a13bc1011485050604e907c8203040417b85650282267443183b70283040417b856502821e543cd872f0fa64c242c1831f0b2d0506080805f04ee0b844d0410185ee04040a08a9f077209ee3fe879d076d050613d85650b0609dc3ca879b0e5e1f4c46083030b2d040617b82a902822a5c1bc805f15320d5c2b285831fe62a840808301062a2a8c287828282830e842b28583028204021d0c503056e0de41ab856500be160c1d0909e876f017c13b8a98874311ac55b42a988fe19e422886b7009509b646f92fd055209b21c9ca9b261a268a0c4ca9b03122b0a1b0c6790a624bb42a78547049218fc98d86868203077454e837702010506121814085ef017c5208583148a11ac2b18310852719e4249853d0bda0922080c357020109ee02f8a9917fa2ae2136d2d50c860f72118ca4319562b1210ec55520b1074e29881710af643cc26486a9226103462b185810a1e034428f859082eb0d643a34101858e0c54080416992f20eda02fc56305a2017c00881690a1e142456680af044905a60ba814b05a2017c12a8169002216042ca87f30ffa20c43ce83a1234e4b5c34e8ac308fe0e4c5454175829605a416882250652017c008858104aa2b8c0ba850f0a1202bc566417584ba08942ca87f30ffa1d8c418879d0742268c1b191a725ae4c3c34e8ac314864bfc2be836f02de09ea0b4c22502ea0b4402f822503a64a2454d835904aa0de419480110b020edc28487f3213a20c48638d650dd64b54321821d0d3a19440b486da83a70b4402f80110b020954112814b15362b8c1bc8359213a14240bac0af1541052e94c822480bf089402f82930a621ab4194817504da08c40e98cb30296068a02fc22500be1114976405f80be28f455092f508a22a8c3588a9d02ca47f424384da80bf017c17b8991070219e42c1815509c2)))) (q (q (q (ReplayFast.packedGroup 6 0x4e6944837f1c0a013c54c804f0b1a018c09c8503024e05064138a4082730dfc07c820d067e10e2093c063009e4a244d040eb86361e7438883350379039e40882d50a861c92072c315013d014e2c0805281ab02dc093873101c9022628780e480a71424029407b81ee2aba03ac287051218041308049086603aa027c08906fe062c031808908be02c4027807500f6260c0e8899080f7018c044837f00ea3814027856303360cb4168899f133a26441af837b04ba077416a827f0e7e269c4cd85591956474432180b71352053c64982190a6223bc10e407580c60224027837f06d6437c4cd404f8112066c1bf804f0cf244ec19f85ab17b9013e044806300ea4a9c22f819d0162013c195807a80eb0224196804f8112054422f858300c602c40cd804f05a201d432182190d1e1a1c23186690ce2035451f8a9700a6141c28486e104262aba06ac563016203dc09c8a9d104e291203ac04f011205445438a85104e28ea027c08906d60dfc0cd90df009e15ec03a84510cf24bb486a86b70d9a1a1c2a784390d9e114a03ac0890542117c1b5819d00c602c41bf90df00ea01ee5438063020e27b428882c706f6063c2b18a8506be03dc072825d1782257203ac0630112041c027845f06fe0dac86f82a10336067411b814101aa2f2401d83d500f5013e044845f0b060dfc1b590df0542066c2c68075036e114433c90d50d6e1b34343821f009e118c2b180e70b8a164a073c7f30f76075c4fc8bbb13dd01d6031808908be02c4150807501ce14442848a1e81cf158c044845f00c602c407287f30f9e27c41058aae80eb039c044845f0b06018c058837f06d6437c150858d00ea15f42e2846f0ac6164c3f987f70f9e1cb45488487150a0ae409380b703f6053c35084a880eb075c10382c313f201d44f740e780c60224083845f01620dfc1b590df054205042c680e704fa029429a8c4e8283075c4f6412981ee097415c82110549022603186fd1346018c044812925ea114433c867d0162067435b82d1097e075c0c78317009e399c614833082531bf42c180890ac611bc03184bf07b6075c560851b010621cc0948a431ffa2b8a09cc50f02e502262c6806302d603e4044410187aa4a4c2e1828e81f30e0422886790cfa30a435b804f0906087a044c16b065e190c04480f58d7a31fa044c6fd00c602c40b580890a1e2b02044c643065e03d4298856300c602c41ed858105a2268c5608ac506be0a3423780f901ca0f3424386a1076619b433587f10fe6055c40887d70ef61f3c392889909be04042058193060a1acc044901281eb018c05886e12526041c4d18ac1051a0f3470a40cd91ca19c409b858b0c7e033407a40f98b020a3423785930fe220442308ac0813f0d4c63a406380c6027c1bf845f01f211fc1548bb100070f2c0018a92813f027c03190ab0272018c22f80f913f9027e94c806381f2018c97a82a9013e075c28e409f80c60e0410f846325ea0aa497685470a9e06dc37e80f90ac62da45978b670cae2dec53b816520222db404f83b11766048a031c0f90022072c03180f90022050406182b507960dd418086fd028b158c4fa8aa915362b1412e8517006d050607c817680c703e400880630395027e37e8b5480c71bf403180f9158e0ad41ba83010282027c1af8aa91536290c1b38230828303e40318ac70602160c5628a431586119c1408ac080c71bf40a2852b00c60504545414581f22b1a031c2b50676162c0ca819700c607e42a480f481f3051494c84ab01f107462b2851103a1000e195864319021a340018623043103e60a285ab01f2051494c89ed044e14442b281d108d62bf2113c5110b0221cc5444203809e080a07cc1450b5603e451d421f89260a4c13386430871086664980030ede089c11542038d161a3c0f9c6710851074e224839f033305640ae8a74828b1bf40a281990a1e1444514419981f2051452181990256072c2b284bf03a3063c1d54149890e11da0a2c6fd028a027c07c814505522aa45608a9b04ba290c0ee83650ac61604287846b079a164c3f887d70b020dec3c482c7039602bc562848711320c2426f414581f207cc1c084510cf206dc35b8bd703a614c4057836106e6099c8628439028a05240e841f38dfa074c05781cb06be158c5618aa906f60b1c23380f9148607742c08ac10a1e07cc4964073a31641b4039813283e70f34408878907360a7c19b41d38dfa03e42b1858114862b0c56281dd0a12121c27441cb8dfa2ad208fc6750d1903e637e80f908fe037c0e584b9067a0cec19f816d0c9e017439d811e8397134c2c681cb0a6a42ac2de819d097e063c73741cb81f242ac221816a82db1aec63d40f981f242ac0b640f98dfa158c8558ac30b022b0428784710b261fc43f988110f761f3c1cd866901f22b140fb81650676153c37c40f9890e0ec407c92b883330aa40b6c1d7097d05960e992f282a70c6c1bc82d281af035c07f816d02ca42ac0a98ab482cb035c07f85110b02158c2ca87f3106205b405d847f14822e442808a8882a7116c06b40ff81ae144405d847f0b02134c05a82d10ac60d7c07f90ab0b2a1fcc41886eb0dd219440e583cb190223bc198819d031e3a0c16c8e9281ff0d7c2b180d70a2202ec23f8581033216543f988310dd619446408a3a81af02ec05a80d70552034206bc0bb0552) (ReplayFast.packedGroup 6 0x4760018a5c8203000c58a40ff800626ea079c0031625039e0018b4e81cb000c5a840e3864e10aa06bc663206503566b58c8481a30d5c8b18c6c8183034452780c114b1034605e80bf15cd030e19d91be817715dc5c440b980062b24019d2c30076000c9618a4d258602e405d8003082614c418a80c3154a06dc5688a95013a0cbc96a88df0c8641ec01940c38006195c0628c5d152a1a7403140bb8006419c0018ad705520f2c5598469154902e696180031b662b6a033c017016214ac0338017016202d606680f501470cbc042409180062f8a044c3f30446022422e83f71f5102262018f9c810f347c7b5811d1b6d02160018a9480f7000c58540678b0e254200bcc69002e000c07c8a9480c70cbc131405f87aa186c080401798d2005a029c00304d1005e0018017007609a4027c003135900ee0018abe806745f4620401798d2000c019835f09a62fc455989ad0576005c2bd81710a620b1c18a8179154a0974568810701ee0f3423680e702521ca433481f7203a0cec3d684b11c0d005e0018ab3006626b415d8bf106be2b6c3508569002e2a9412e892915ae15f408380f7062a00ec54a8003065e38242858ad08077000c12e82c701ee121c26985070a822b440a780e708da166c0fa87290f9a04a419d80b7094a19a40b686f5024a0ebc1ea86cb0d9e0a2a00bc003006626b40018adb15660aec0d28ffd15ae039435082bb0f261e543cc881110621cb4091883b01ee31dc5de80170bf900ce6348011a532003e5648003802200ec02f8003044a00cc1b6800f00ce19941778160801f004401d805f0006089401983b5001e140c027837909a200ec029801100be000c11280331ffa013c0078503076a16044c880af01e614244d44053801e140c0278379002200ec02f8003044a00cc1da80630576014c41540638ac6004401d805f0006089401983b50b1a269c02980af077210244d487f1090a120c654404f8006004401d822500660bea01dc011009e02ec1548011009e035c05d80b5001e140c01d837901a22af42b1835907960c0454c8abb056e091a027c04f0a72003c03d89f308b600ea027c00f00060044281803b00c62c8c265804e80f7004404881b700220244031c3b5001e140c01d837909a2013e00789a08077003c0018ab4801f004401d815500f60c6c00782a925ea11440588ef70a221132007c07b007600442b1831d002200ec042800f186201ec0aa82d100c6013c1e58a4b060229a42348a64809f003c05888e5060219a4027899880f7004401d8155034a01ec15492f5074e02c203dc011007605540d282d10006049c1e580b9056a0c0406a4063802216042888153147d013e00880a314d100ee16880110076013c05a80bb05520f2c618806308d227c2027c03b00f6013c97a81b70ac602c4044898280f7004404883b5036e160c0838e010ac605a403b85311e52090c2878597063e03dc555407780f626a2029c46f1ae900ee0018011007602d44fa403b8006003c00882fb036e024450889e5261a262a007c01100a602ec01d80ff055201dc18d8087001e160c100843505a5021e0088077010a00ec02980bb05a20f2c1548aa1155e11a415b8c7280ef004402980bb01fe02d403b800f13f901de01d801100a602d405d82a905a20f2c2b189fb00c627c435082b721f9014e029803b0022158c03b8087060202c4044831b0a220e8c77b8f290ffa1b3c3ce845121a60e3a044c58300220244031823d13ee0af40ba83cd13e2113c78c4087802201dc04880530076260c180845b016101de2b1803b00220ed42c0807708de0c4203bc0111ffa00ec07189a680a70b4400880770b161af40438053012215f447282b506761f942cd824f21c606140a391770a0901de058803b002201dc048856302d226a44fd8aa1053a18ba03bc03b01623ff40db858106a600442b18169049a165c3fe879d13520ccc557403b8022022405d80c30256003e35e858b03c2122c625852309f610342078077001e00ec3109127180104ae0618011011202ec05a82d100064bd415a83cb01ab0dd40a240c3811202e6008800301fe2b1a044c1e10112030c2c586bd00a6122c625852300ee103c01d80b908764162061c003002202c406a80c2824f000c00882fa81ab0224008809108fa06dc0018011072e163408389a3051a120c71040898006022404382b506ea4bd4008809102890226001801101620224061c3a713e9022604480111ffa0242044c0110006014c05881691589018e008809113dd014e00880c3010e0242027c0110586050a001c45f0296004402780bb01ae11fc1548002809f013c22f80110162067c083819d1c0239ec0c782c2809f0044953809080231bf4093801100c64bd405884510d62158c4d1804f156a08940578ac515820b2424384db011100460938063134611bc093804f156a004409580af158a14242c0856300c6014c06a8ac30b261fc440889a3051a005c56040d5824e013c55a812b02de0dbc00880af158a1424281856300c6268c7fe857d15c603540fd4053824e013c55a8011025602bc5628509065216042b180631346290c2c9836500a61fcc54d872f08aa318c561814f0cca06ac0b541278272049c19089af025504e6093836b06fe013c86f8a88824f013c09c92a7044a2a6409c8225024e013c0cf81410a05)) (q (ReplayFast.packedGroup 6 0xe00184250a4e1af4942808d20320b02001c3010006011c35e8001009e03242c5813725da0ad40838269067602241278ffb20ba0f246f140898112166c6f0857d008200ec0ae81928113060c0938de0808f000c064858b08be019c976827d03ae027a001d2f50005008e18c81568007000c05683010a56032435e8137079609f406688e5056a03d436c833b068a008c02386630d02319c04440ad816a06ac064803b0636000c064803b058e0c041e5819302d602b4037428188ca01ba05ac45f001d000e22f800f028a02d40cb83590006032418081ab00760b1c15b81930d42057424f427d865e13c2064c0c904fa07de1938084825707dc095427fa442007a13ec2b506760d0c4728c610d7a09f436d813709e909f630b85ef071509ee28c806e84a701bc2839233009210cc1e385f104a509de197882484eb13f426b84d51d1508d611a8ea909ba3f9a139ce8709fa13647bb424d9d3e3f0426c8fcc82ab03dc543408d8b0e0552041c08300dd021e043808d198108e600f924b0d1908965738219857a2c1a0d0c1d903420102012c02505090226044806e83bf462c10c41db8bee42ea0e7c3cd00dd06660d28198811b048408d8dbe81170eac04690610115055e18a815682e309340374159843a0f1a091c68302270bfc037401f803e01ba079c44b00dd014e029804e81a33d9c05ec3b100dd02de1938e8480df01bc0688ac080df4a2409180f3253205c4522811300de14b42ac80b7017a2c940e78a2116b205649448171148a048c5108b5908f603ca0e7d28901e64a7c4e840bd824603cc0b88a45017a23044e892e516b1044e089812302e2076c5224113a5124a645129299022626340b88a45024632ac518804101e611ec2ac8b97016e284c0acc66518421682089d2990082044c079412382464a242d58afc8247056407987430efa048c566852d23ee2b2a091c0f3253205c452286a1024608e43288041141211ec640415982e2291416380f305a21d0c3be873f0f064a64209804102b20c5c11c8cb103be1b941c89299008214b494f86191b2e117c35880b1039e2aaa0efd2990826010407987450f7a1cfc3c186191b2e117c35882250a5a4a7c0ef42259692073c5ba41df82e229144d280bf1975070623d930082e303448558ac081e716ac07940d181a209cc0b88377038229141ab827504ee010418c81df0a5a149c058822513b62d2461b8b7283bf05c406881c103bd09de0b8853303bf09cc0ef4275a09205c20e0c171209205c463481c1008103460b8928d04ea05c41bb92c325a229144fb831901a22b3213ac171258609d4139858925a21684522835904ee286c5a48db3044a2cf40648b4a84ef05c49688359148a09d42c485a125860adc13b8a13166a36cc1128b25166e032629380c884ef05c49688a4506b216242d092c301a6010413b852704f509de0b885890b4207e413b827b959a089456742778d7a0b5c27f4275890205c2139cd9702e109c61988cfc844719941114225831e0c6425341c18aee070496c41f98a9247ba0dac3d50b8617048368013002a212a0c5c5cb036a08920a5c139023a2144092412781fe052c0ab815f031503fe0fc80ff024d077e8fb8a45159626940ef8aaa838315dc967827118d2149c0ce91990632070473386cf0daa0ea473b8681215107060c3858925da149c05891990a5a141c2bb835906320ddc56589a5159a2aac15d83890f2a1e5c3b187cf09f2070410581b9153a2adc0a78a8d190225a41788643064e324a138cc690a4e46641b441e7878a1e341e1406f83ce01ba091ccab206a048a0a1c35906c6050a137c26f02a20d5c093426f86a60d74094426d820e37cc134c0f7032d098e06182ac84c3054415e81608123024403d425597da080a046d01b047101c61938643181610ac0468c4d00e2399a011c3d90045094621e83d8849b0934129825104aa35020e9d06920d5056e73581a71c75036e0ad80da8333074c0cc8a6a82b7131c026900482ab45c42d240ff82b6055204fc0ff00f6047409c8125037a32ac3a0809e815b0d7c350815d015909661b682cb0d4e0bd212ac25307d2356a129c24d04a20ffc1f38d4284a3100c2008494849b12ec7db840507de3ee211ac4d509ae3ac200fc235052a173c00f42479ce6091c684421f937e087a123c1a71c85090e73881a71c8108f60c78ad4846f0c645834235852a08d41fb83df1a8508d669a83eb1f2908c61bb800e84571ab48024227a2360c1a112c5cb19ce06c4715422388f61a3a10fcbe11702069c5fc421d8be217dc347421987aa130c12c42138d6e1a9c5f682cb0db60cec32183388423038433292fa841b0a24103c47b20f508062c3927883f73c8c26b8f0e8007000c5f841f980062a0a0fbc00309590106001804083eb000c5fa41d7800642920e8c00320c9072e0018c48837b000c5e141ab800627fa0cfc0031641065e0018ab2832b000c5bc419380062b6a0c5c003147106160018b6e82f3000c59d417780062b720bac00316ed05ce0018b7082e3000c568416f800629320b5c00315ad05a60018a2e82cb000c5b5416180062caa0abc003144d05560018b5e82a7000c5b0415180062d5a0a5c00313d505160018aa48287000c59841418006283a09cc003160504ae0018aec8253000c53c4127800629c2092c0031631) (ReplayFast.packedGroup 6 0xd404a8a0700d2019401a810d0182149c0588083033a063c6734055809611d402a402f8aea00ba060c0c123ee0192060c03501120194189806902220304356811520f60be40df86e2822b0104041810d098e02c41468d048183044401a8041010608dc04a8089062601a48c180c0822300d40208237010602540448065062601a42969183161203be05e8cfe81832c24050c27b0419006e01c801a812b00d403282bb012a365c5014095870e01a40418d0e8113022418c8089062e2bea02ac2390d1a087402a4069821a00d4052406581f2072a01ac065006a0284086902b17a101960508bcf006b030404a80f92532019c05080ef039a043423d81210d061a1408a811b02220464100810717a60a4401a8d411a6634646af8d5d00ca01a201accff033200d46a28d47083a44dc2f18645101a205440c87a90c1a0eec6a5849d0d8a352208cd04d23f60ac466b8ccf199a0a5c08c411b822a04b482691fb0562055465e4115823604540a582ad040e47ec6bc414b8236334c6e391fb03a1048607781210236085c0e4814a842f0ab409b8dc8824303bc08682591b2e041c0aa8120841b02f4699420782360ab41428dc483a3089c6e741c982360a946e3414b9bb2046c6ad4121999e0a8466a40c1821a40ac04a80f92532019c05080ef024226c4060825104bd048607c847b021a40ac04a929900ce028407781c90d021a14090820d02aa096c0a541218d0a043481591090e9a10fc0aa8120839304348158095051244243a6823b02aa0ad2077c10d01de40ac0e840ef81de081c23d810d05120724860420da1020cec82d41d1821a10548da806b041a030608689b1056211ec06080c6839b0734050809503a2085c100c201022a094a10bc21703a2025412fc8850571096e54582bb15e602fc5284253989e0804142811b1af5085e0e881cd014203e403382170222055415880c7047710fc12f8262842f025415a4201989e04b40888cd10332333a0e8c0f90402033a0e6c0f9021a365c083412d998633140cc8cc681df043487240a180ce0434050812d01f211ec07c80950b51028607c8067012a0434077803d014247dc6b541218242383c70a81d71c4504860908e0b0542385a090c1990506384208cc25b017a2bca077c12101f2019c04a810d01de35ac23d8aea81df05541328119022a04340778b8f219205c469f81991a62012412985f1078a10b40e18163839e02c2077c10d08f603bc0b18d05037b34040cc8cfe824303e40338095021a332c09081bd08f635ac0e681d1055a0a1409b8e0b20ea38420e8ce0f054a089c71190751c29073690987fb0b6e41ac0e68e23050e38520e6c285026e385a0dece1d055a0a1409b8e0d1c26387c02491910072474a0b1c25f08660e346b5833b0475052e6bc8d7d054235fa07cd2990123003c04881bd0576043402981d1065e09b2048c10d01f206dc0484095a532025200bc01701610256299809482733c6c1528efa825335240ab8d548153130c13f4095825204e404a832f206214ac29880a90c86085c26183c702c633fc68381d71a0104a6086813900a60254130832f206214ac29884c302c604a467e41398a66043402980670a0e14ac29880b102960494350813882970434029814a8393421484340958a6602520afcf051e2a075c7974095812a0212094c315001d0256086852b0162025483681cf0a6604340298067039a072471d8eeb0a623c641c38129030a057c0a8425b96120aec57a4081865e020212ccd050236367210acce709ba34020b1c07d0c86096c91081631dfe089c7874163850e0a9477c413f9612043e15e82bb15d2309457a4057827e015c08781628387161c62540f18a5603c20c9c009078d05060418140830f1b8c37081c30d1903a6339896e80ef01dc56285ab152101de07489fb016e26a40c98d9700062abc0838077033a2b6415d818f1bc903a605b89a90326019c52480e920922b4a074c0b71352064c07482bb1b2e2aba074c0b71352307c3a2872d017e064c6cb8c77155d02de0c9848101d22a8405b8ac5091216a2074c19325a24a9c5628a911492064c05b8aa10ae2365c557837909020b0c4fd80e9064e27ec55d80030c862b640c7808a81d3064c18c85711b2e03a455d82c7193e061c3218209192503a60c98215030e320412c8058816f064c6cb8aaf056e0de49688a4900064b0c56c89fb033a063c0748319157602dc54842c3a586064a160c36506c628f215fd0a91ced071e06286570845070e34a82e2810302140e181cd038e4a7c8fb808085730afc7878f2303323bfa040c2b9231602c46d886c90d9a0eb404088ad057f0afc14182a11df10afe78681d71df90ae694e8549058249bc22342b59bf637dc0cc8df483f70ac44d8408183f639c2037c08100dd0ab61fd806e854b0ff403742a187f201ba14fc47300dd0a761fb806e852b0fd4037407f80fe01ba147c40100dd0a36289806e8517142c037428787e201ba142c3ef00dd0a0e1f6806e84fb0fac037424d87d201ba11ac3e700dd089e1f2806e83af0f8c037419987c201ba0abc3df00dd04de202806e824f100c03740f587fe01ba075c35301d5033611a824c8193066422440b5a466089a056c003019d019e0868066813f17c485d408d870210e201bc569006d022683b8a06808f15dc850803f1051))) (q (q (ReplayFast.packedGroup 6 0x460c64680030a6a07d40ce8e891d5a3a4474b838701c1017e13d828d0329012e04e81df01e5001e0088069000e00cc109868b0d1e19d40f9403383ee0042003c007002201a402f8321042601c4019807b040619d4025407ba23601a4007812b0202049405e82811ee1017e003801100d2084c038928900bd01c632184930d1a00143b7822880bf000c0ce81f5000e072c7334007802201a4001831306520c8c193911f035607d40a1800702de0614732812b006702343248292800f0044001911f064e0c8c1948651000e0dbc019805f07024314149405f80d2000c0fa807b02563992019c01100d20c8c194800303ea447c1938349011a443c7324011802242ac0078003006605dc01d81cf062a028c02f8eea806f3da44bf8f78806700448558023000606740fa80330662399a019c1ab002242ac0348003006e08c4019803a806f190c00181af0552114488d92930a6a0ae2019c197028a05dc12e80770a1a00da008c003002206ac0fa819d01850046019801080d306dc0348003016a01c401181cb0a6a0602038c0dd000601a405b81ab036e07d40bb808500e200ec10587390489037603481ab04f602da061c18301fe38aa05ac0690356000c0fa837f21562ec409a853f02de03fc2e28cc880d3030c94c8069017205fc1948101016a003c069c125017a2182061c00301ba249c49080d30a8e04f40998ba1016a048c37c86f301861adc35d805882c3062415b8160830b061465f8172840f09d413941e9863226d20e8c1d103d106661428283033233ec76f91931dad021e0438fa684033dcc7bc81991efd06f60de82ad050a3be20fccf671ed206647b641e983d23e820f8d129252507a67dd82271aa507460e8815704fa34da0e8cf97053a35120e6c0bd05023bea0e4c6430141071e25984b5022316dc088801320d507067928d09026e0ab41428f2b1e0223ac788417199fe0a54683416d99c2093466d416982da05a414e82951a5905b67c18d29054a3e320b4cd25024e3e120b2c29d1dfd0556751829d1d31052e0a58d5c82a31b5c1ca414b84fa3f0a0a0c14102ae09f469e41419a9a0a747cd4115822a3ef46aa82271f4504fe7ee829d1acd04e614a82a51aa504b68c092930df504a6094812d05060a1c6ae412d9a8a04dc7e141299ace3f941428fc88243343c78482271e3104766b78fd1044e3ed208dc11b1aba34dc1508d668237046c7d581371f5d046e15282ad1fc9046608c8d451aba066469b411982323eac1428f9682330ab41138fc2822b04547cc827d1a71045614e8128822316e41de8410821f04e468141079e123c840ab8f18814302840838eff02ae3c3a083c295049a3be207bceeb1dd2075c77840e1830a02f40b2406980d203842a940ef91be03a688981708183030405340c79f1a3e0c0eb8f8881830cac08e40bb8ade230493981c68047008c032816881673dcc7bc82271a4502867858efb03ae3c6a043cd59044e3efa03ac1ab20920102034c21104f205b423f81eb04aa328a032c023062e054202ac10704d237c2022c6f502da1adc10d4035809e041c1348de2805f00bc01a84d909ba385201ac54d1bcd00be70c8e2709ae37aa00dc03500d2019400d8041010633f4022829f005d01160228035003601040418065160e01541ac8a5904f61102017c03500d200bc00d80410106340a02ac075021d011601a833100aa01a40178aeb003601042bb8083179e340c05d85a3053e011411e8ce680ab00d4086805480eb00d4086807500ab0154029833080eb01a401a801b0082020c03282710a5a01a40178aeb006a006c020808300ca04343568075010e34ac192828d17aa02c203ac6ad05a214b42b98499005e006c08682ed00ea168c0584075805e00d400d8041010601a41468d4f053e0864059402f80d200d400d8055005e0284296833100ea1ab4020810d01620a340418115031e47b4860870919e101d629682ed0d5a15cc086822b09162f5411780db037e0ba49328075044a1a1c20b80c68167358468985e9041e1d4483c881b10061a8c2d986930c62358c3668d5a814300d402a8331005e006c020808300ca01a4059813f01820af415d8d0f070a110407480ef0142446c1e086ab23d903be6cb8af281d30b4436b86cf0daa167c0008d0b1a0e176c0f8880320f2083c67c82e720f60bac077859b14b1030609f8035005e006c020808300d2043406089b1016a03a429380a1160d03a600d810d018204fc059803508c601040588b0715de10240e7818f01ee0a6a060cd97005d02ce01a801b00820434146800301610156032803500360104041806919f900be00d810d0905006e0328069006a043400d814100a609c200dc06908f62bac00d924b007207a200dc1c1021a00e40588069003626c423d8aeb00aa00bc032809500d22bac3288007021a26c4032803506620b2c35380c10d1a007c05982ab178a2f2c172886706a203a45848a07197e2952074c2bd021e149465f8a0081831b5c36681f90d3500be034847b021a2bac3479085005e0b6c0e0916c803701a423d8aeb00ca00d400d83310072088c03c80959dd63bb413e8cfc803711ec33782230c2e01a4575803508f20254041801b1702030200dc10d007202c4146808300d211ec57580650036063c67486d719e1030615580e8812b281c6cb8c9680cb) (ReplayFast.packedGroup 6 0x337205cc0b91a960a0c6b440b9850a04dc7e640b7850e093466e4053851a014a05ac18d03fe081439380fa8167018403884ae815f390471d81d71c71026e0e7809a815b39b473581571cd102a610f8040814733bc675829519e501e68c480790275027626281d881373c4478c80998dca3c5204bc073098100160e18004808f011c002403980720012049c1e70009024606d8004811b02b4002408ba51a0012043c3a900090216067800480fb1484002407ba4ee001203bd0a1000901ce2c3800480e3167400240678a5e0012032c5290009018e293800480c315cc002405f88f6001202ec5a9000901662d3800480ab169400240518b3e0012027c5770009012e2ba8004806f14cc0024025a1ea0012011c52d0009008694f8004802300440108d57052a35a2010c2a5053a3f7a008cfb11a76049c7d2400f800a11ec0204007837a341478682271df9001604286430022013c01b8033000601443468005004a008410e80070dde1bc4096805e800f00440278037001e0e0c0198643000a01440128021043a015402c804b0046001c02e800303ea1a3403a84930db2141c8c0801f00fa06ec27c8797028a04140cb40258022013c0198055006e003c1c18643000a001c028805d00c2012c0118003033a07d4346807509261adc36c848d059a460419e834306921bdc2a3855100c607ac1c6801f01260264125802480c7141c008804f0b92018c0b785711cca05ec0b0406381be4c1460040618c8601c435b86da809701443218493064e012c1098070801f16ac00740558022013c0198c8080a7073c74e40518c7a047a01bc09d006e14ac02840378066027432188df006e4b52028c0330c8603ba025c327188d00de0748531015100d60218060802302142d58085021a00dc029807500220194025852303ea067401a8e670d9e1142025c10d006e01d400180b1051a012a01bc643002214c419780630dc2235434e86ad00ce05bc13780510ca215c437688391ff2318c0a781d9013649bc15c83c5086200da028c0110a620cbc46a810d002214c4321832f220e0144048805480d305040434061809204f201dca33227100de00281868067120401d800f0066120401b8073032d00ce23f806900820c64240806102de00dc01d837700060044540803302861ab403b81ed0e861cbc27c8795071204ac19386430dc6141c0fa81b880ef120400886ad08fe01a4030816f006e00ec1bb8033000602dc5408143029e01dc0f7872f0f2a0e2409583270c8630f40be83c500bd01de240847f006601840b78145018a05aa034c06100761204034801080c300ec240800f0902018401b819680c312040308073890200cc0a2803308fe120400180b7056e305476c81cf08d2054a030c91b002100ee24090ab018200dc23f803308c600ec0cf80e7081202ea01dc37f1762120401d847f090242ac06081dd150200cc160846302d605141bd82c7018a195c12e84090f121ee42114037806e190c23f806104ce120401986790702004483f86f9016e1a1c2a78547225a199c29885f700bd018601b8643006e0e0433c82af04664ac40e980fd09020044159812f20fe01cc13b806080e707d40ce8ce71ce20a1c735403780e614ec33e8073090201dc1338011000600da03bc48104ce0d8400840738cf20e042408011006611fc59c85c90df2153c2a3807704ce21242fa85f7099e0d840394077870219e45ee407388fe498c1c086790066120483f80b70d0a017a034c0af017100ce240808500661a0c23f848100d2027496a88df20f6444c0798531002101a601986810902004400186710cea00de02e81f5033a0afc73d40338066190c01b813101ae11fc04c83c504d604bc08680691db23c3c6cc8f131bee0a642eb85d31d9a090475d406980d2075c6ef8f0280d33cb422c8dfc80bf06740fa805b9cd6011673881d71cd100de32185ab006611fc24080e30022000c02282310d0e0d0c19d83450cc619741c6805b01e612342988059004607d4315803b045a01041af82c7061e1e143bd8037073a05bc540808a806f082411f8cb9202500ce01991130c86302c3438257077e000c0394033a31649bc6074011806600440278003006e03e429a804b83ea0f3a01bc003002200dc29a801702de014c019805f016100de00880530066000c05880370096005c0b7805f80ee052401d404b8022014c00180b1035601dc01d85690d42414c0ae80eb0fa900de007803300060044058819b07aa073c7ba403380060044058828b00ed004600180690022001c23f8033191a460c05b80370a0e017c0b38075001e01ec046864300950236095808d0cf2099c124407b8a0e07e4100819912fd00de0018069000e11fc05b80110066460c6468097001e00dc0088033191a01ec003847f2306003c04e80d30201025e0018069000e11fc05b80110066460c646809702e603840e78f80812f02cc051807b000601a4003847f016e004401991831dd602d433c838101fa4bb4228854f0d96053404b8112816f0f548c091d3074902ce0518011006601ec003847f230601a400181c507ae02cc01b8eeb016a11443658112816b073c0bc819501ca05d415b80d0816700440198c8d001d00de01b8387024100de059803712fa089c67d40a3802200cc646800f1dde3b741c38f2880f70044003847f0066)) (q (ReplayFast.packedGroup 6 0x137402240119d7600a477c400f81060014367800100661b5c031803701620854007815b050e090a002c00500be0042009c24f22710046002801100c6474c36586d1009600c4053803700b2153c16d8643005a2fbc04480611dd900460188011006e01fc03a801500f90046018806323160282002c03100c600dc02080050042004c0088051003e462c00ac169035a05c46814011800a018c8c5801100e200840098005006e01040318023036a30640d68b8080230054010801300c6001401b804100624a4c1538039002100861eb8004803f018c002883d231200dc02080a70046013c0288a3300f2172c0378d768027018c00991d30009005601080048027001401880630046004c03e807100a22fe40da4013800a018c8c54005800a007c01880ad002a004c01b8041006225f418c8f86802b004c002803700820c640438eea8027001401880a700c6008c0098b69039a2db2009c037031e0102002c01f006e01040188005022603dc00980af0352016a009c033006e02940119139007600fc009801500d6093c01e8046800b00cc03180b1006e00c436886850c8602940028121039e026200fc03100c6007c01980b10056044c3688685013500f660580ec805700cc031802a803f00dc018801f007a0724052403d803e018c0c8801f006e010401880a70046019402a91e5007a054403b806901920884775841912fa021e0ab8eec80d3394472681571c9d019600f80651db600c405380370046028471e91e5007a041c0a880770121019600f8031014e00dc01180a100ca479401e810702a201dc1c380c91c76055c71c403d807a190c880401f80d200c400f86cb0cfe021a034c031003e01a436881150dca0012048c387019101be3218237053e07a2018c09100c600dc011806f004a00c402f8041115a062a018c05100e21c241e383c30b76109c018406f80ce008c91080a7006e01bc04f912302a2190c044809480df020c01b80670126010c026806f00e9024e01181588123008c9108063006e298c0ce834106960bcc5fc8be118221e8c60c401182d201f418280108053128c014408f99be33841418cda80df023c0378d77034e06c413e8e8c80df023c0378d77035233cc1268cec811f02ec0478e5704fa3962047c0bb016e049c729408380c600dc0ce407f87ae028203ec0a302aa0a940938e9480f7043c093816480e7341c1268d0080df34a4693824d1a59015602a80c680cb00cc76d8ed902ae3b5a01cc06d0071015602a8157052a3e2a030cee902ae3baa02acf85049a3e0201cc03323120066886868c800b00e4002801903a2015484a804b22da0124030405580320154032827d050a008c7ec406580aa001400c8fbb051e008c0a54055800a351400c8d53046a052c01c81d100aa0124011916c80ab0154025801900c3308402c4055800a00640e880391a8a354c11a814b0046425201cc019000a00e46a28d53049a359a01cc039024e09f47e440399fba0a1c7dd4019800a00e400c8054804b01440389217009a12f42198427085e156c2dd8025028e019424b40559e220a1c7954019800a015408c803700aa001408c811d0072017c02080830066006436b8643120a26d202ac0610be2008c02a40619e4a00e414280051e21015602f83c0807300cc0028d45007204640948d5d00aa1b4c3668d6d1e6e0184349861309aa48848b68d15009a17a467184a105ba1a8c047881e80c33cdc03e84d50161015601c8005023204a402f81bf034100e601980051a8a018c0b14025809a051c41490dc800b309c00283af004a046c01c807100a2017c031807b036900e60128005027204fa012d1d300e6008402a804b0381008603191d2800b01bc0308025007200148898f6300420f5c48c80d11d5d00868898f630096309c0108fe5051e3f7421380ab1e6e01fc3d680b109b23aba03fcc2700e6156c279830d1d5d001601c800500dd00e603780611f5e00e48e9406f984e3c040858073016a024c005800920d623ec2db83c109820242012c0611a6e359c2f8861b000a032c1e240058be2309c8e9907500120f1c00284270049018661380611a6e019c0108d5d01ea354c0378d6d012e012c21380ab222601fc79b40978bf6045c1e2800b0012042c47d809680df019c6ae80f51aa6309c0378f37091e02ac3129293016a41ac00480928157012c21381f080df019c6ae80f51aa60084613869300de012c213911300ff346c03f80730ab613cc1868cf480ff02c43d684d919e901be613907b1a2a042424c802919c6042c03980b480cf018c0604061824e3c04030806700de042c61380b3017a12f472d81a707ae3a92037c061024e309c27780c3242e091a033cf01026e0184041807f00de049c7ec806700e6309c8898f5f015606cc05ac1c70e0502ae0398137024e033c7ec406789863d7c3d6810b1742460475584331c4a3fa46ed82a3015602d2030c13700ce01842618f5f0f5a4a4c06240d1861a3cda030c137024e019c7ec8c2700e60344030848b0ab6109c08883c50016002447d40d18212444c7af8073019f309c02584270ab644a427980c59e6e0c347554067824e309c03380c38166030427684ef1e6e3a94889830d1eb5030601180bda0da0f542db819280cf010403380f08167014403884270166156c273906d07aa005487440bb82da) (q (ReplayFast.packedGroup 4 0xcc00b805f01aa004c8e986830d0a269c815800e802b000c002801323a6017c76c81991db9001e001801323a6001a009c0030026005437086e32526027407940158026000c00a808501e500560098003000a00cc058801700be042c00a801901160f0a00cc6d920f60cbc19480090092013482f81cf003a006409b8fc51e8e39547ab85db10f2036200ccd11011e331400c8d48803b395c7a48dd11f96006616e8aff136602fc5294015821641ec01981a50d9213142fd87fb078a009c842834f005e03346d78015050e0a0c21b401583fa033400a8d411caa373c02b8e9c802b02e409b84d919d9004e040800500be1b8c00980432565004e001918b0571004630e863d03f5003e0e78ded1b321074788400580ba000603180130002001436b800f002201b400c400f800a1b5c00780138002001436b8023002a004c033807304fa049c7874013806e004c03a401583b61a3a009c001000a1b5c347808300464afc0008063006a0a9c7364011821e01ec0b8400f814200060318037004601c402880012316017c8368009036a07940f081e3015228cc00e40018066001436b80370002003c0898a630049003e002803700460294193801280030014367800100661b5436b8063006e008c041800f014a092c058805f115a057c05786930022) (ReplayFast.packedGroup 2 0x50066017c00380410002000c04680b1033a063c029400780020014019800301620014009805f000e464400580330012040c342907b24260a240069193037e000c8e9800f034607543668206801f190c34180332532004467b89b0800f004c94c8643002a006c0038003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31298 : (runProg 6 (evenMask 217) (s31298,get4 s31298 0) p31298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h27 h39 h62 h63 h79 h80 h88 h91 h100 h103 h120 h124 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u127 (R u124 (R u120 Z3295 120) 124) 127)
  have good : Claims4 f s31298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4937 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1836,Z6254,Z1836,Z1836⟩,⟨Z2574,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2574,Z2574⟩⟩,⟨⟨Z156,(R Z4082 u100 100),Z156,Z156⟩,⟨Z1140,Z5160,Z1140,Z1140⟩,⟨(R u120 Z2076 120),Z6542,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2869 120),Z7318,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4292 u20 20),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u27 Z1368 27),(R Z5345 u20 20),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2239,(R (R Z6784 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3319,(R (R Z7448 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z507,Z4733,Z507,Z507⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5970 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2383 45),Z6896,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3570,Z7688,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3843,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,Z4974,Z927,Z927⟩,⟨Z1946,(R (R Z6318 u16 16) u80 80),Z1946,Z1946⟩,⟨(R u113 Z2613 113),(R Z7151 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z190 u100 100),Z4146,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1165,(R (R Z5215 u15 15) u79 79),Z1165,Z1165⟩,⟨Z2152,Z6610,Z2152,Z2152⟩,⟨(R u62 Z2965 62),(R Z7369 u128 128),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z372,Z4350,Z372,Z372⟩,⟨Z1451,Z5426,Z1451,Z1451⟩,⟨Z2269,(R Z6822 u88 88),Z2269,Z2269⟩,⟨Z3373,(R (R (R Z7467 u16 16) u80 80) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R (R Z563 u79 79) u91 91),(R (R Z4771 u15 15) u79 79),(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6042 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u128 128),(R (R Z6941 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3632,Z7743,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3974,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,(R (R Z5060 u15 15) u79 79),Z1018,Z1018⟩,⟨Z1972,Z6382,Z1972,Z1972⟩,⟨(R u120 Z2667 120),(R (R Z7196 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z263,(R (R Z4196 u15 15) u79 79),Z263,Z263⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R (R Z5258 u15 15) u79 79) u100 100),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2179,Z6720,Z2179,Z2179⟩,⟨(R u127 Z3037 127),(R (R Z7405 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z429,(R Z4514 u100 100),Z429,Z429⟩,⟨(R u93 Z1487 93),(R Z5532 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2308 45),Z6849,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3452,(R (R (R Z7488 u16 16) u80 80) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z594,(R Z4803 u100 100),Z594,Z594⟩,⟨(R Z1759 u100 100),Z6105,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2511 113),Z6987,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3679,Z7776,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4016,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R Z5092 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z2002 39),(R Z6454 u88 88),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2772 120),(R Z7291 u128 128),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z289,(R (R Z4230 u15 15) u79 79),Z289,Z289⟩,⟨Z1329,(R Z5314 u20 20),Z1329,Z1329⟩,⟨Z2211,Z6758,Z2211,Z2211⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z483,(R Z4562 u100 100),Z483,Z483⟩,⟨(R u29 Z1508 29),Z5638,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2331 45),Z6866,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3527,(R Z7617 u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4904 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1820,(R (R Z6174 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u49 Z2527 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3726,(R Z7814 u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,(R (R Z4942 u20 20) u100 100),Z883,Z883⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6270,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2578 49),Z7121,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z164 u20 20),Z4095,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1144 u88 88),(R (R (R Z5195 u15 15) u20 20) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2090 45),Z6558,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7336 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4316,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u27 Z1376 27),(R Z5366 u20 20),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2243,(R (R Z6788 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3328,(R (R (R Z7452 u16 16) u80 80) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z511,Z4738,Z511,Z511⟩,⟨(R Z1627 u16 16),Z5986,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6917 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3589,Z7697,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z933,(R Z5002 u100 100),Z933,Z933⟩,⟨Z1954,(R (R Z6334 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u113 Z2617 113),(R Z7157 u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,(R Z4152 u100 100),Z194,Z194⟩,⟨Z1193,(R (R Z5224 u15 15) u79 79),Z1193,Z1193⟩,⟨Z2159,(R Z6625 u128 128),Z2159,Z2159⟩,⟨(R u124 Z2986 124),Z7377,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4382 u100 100),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u124 Z1455 124),Z5436,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2275,Z6831,Z2275,Z2275⟩,⟨Z3392,(R (R (R Z7473 u16 16) u80 80) u128 128),Z3392,Z3392⟩⟩,⟨⟨Z568,(R (R Z4777 u15 15) u79 79),Z568,Z568⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6058,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6950,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3639,Z7748,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3986 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,(R (R Z5066 u15 15) u79 79),Z1025,Z1025⟩,⟨Z1976,(R Z6398 u128 128),Z1976,Z1976⟩,⟨(R u113 Z2714 113),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z270,(R (R Z4202 u15 15) u79 79),Z270,Z270⟩,⟨(R u93 Z1286 93),(R (R Z5263 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2184,(R Z6730 u128 128),Z2184,Z2184⟩,⟨(R u124 Z3082 124),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4519,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1493 93),(R Z5544 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6853,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3458,Z7533,Z3458,Z3458⟩⟩,⟨⟨Z606,Z4817,Z606,Z606⟩,⟨Z1763,Z6118,Z1763,Z1763⟩,⟨(R u113 Z2515 113),Z6995,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3688,Z7782,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1091,Z5108,Z1091,Z1091⟩,⟨(R u39 Z2034 39),(R Z6470 u88 88),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2787,(R (R Z7297 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z294,(R (R Z4235 u15 15) u79 79),Z294,Z294⟩,⟨Z1345,(R Z5320 u20 20),Z1345,Z1345⟩,⟨Z2219,Z6768,Z2219,Z2219⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7434 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z492,Z4596,Z492,Z492⟩,⟨(R u93 Z1528 93),Z5719,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6872,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3536,(R Z7634 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R Z692 u16 16),Z4912,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1824,Z6198,Z1824,Z1824⟩,⟨(R u49 Z2531 49),Z7061,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3737,Z7823,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z906 u20 20),Z4955,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1920 u103 103),(R (R Z6294 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2588 49),Z7131,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z172,(R (R Z4122 u15 15) u79 79),Z172,Z172⟩,⟨Z1148,(R (R (R Z5201 u15 15) u20 20) u79 79),Z1148,Z1148⟩,⟨(R u109 Z2121 109),Z6578,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,Z7346,Z2893,Z2893⟩⟩,⟨⟨Z356,Z4326,Z356,Z356⟩,⟨(R u27 Z1383 27),(R (R Z5376 u20 20) u100 100),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨Z2249,Z6797,Z2249,Z2249⟩,⟨Z3339,(R (R Z7456 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z4751 u15 15) u79 79),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6006,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2456,(R (R Z6933 u16 16) u80 80),Z2456,Z2456⟩,⟨Z3613,Z7733,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z968,(R Z5014 u100 100),Z968,Z968⟩,⟨Z1962,(R (R (R Z6345 u16 16) u80 80) u128 128),Z1962,Z1962⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7188 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z4163,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),(R (R Z5229 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2166,Z6658,Z2166,Z2166⟩,⟨Z2999,Z7386,Z2999,Z2999⟩⟩,⟨⟨Z392,Z4426,Z392,Z392⟩,⟨(R Z1460 u91 91),Z5459,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u124 Z2284 124),Z6840,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3399,(R (R Z7477 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨Z579,(R Z4785 u20 20),Z579,Z579⟩,⟨Z1723,Z6074,Z1723,Z1723⟩,⟨(R u49 Z2495 49),Z6964,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3647,Z7757,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z87,Z3998,Z87,Z87⟩,⟨Z1035,(R Z5074 u20 20),Z1035,Z1035⟩,⟨(R u39 Z1989 39),Z6414,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2734,Z7240,Z2734,Z2734⟩⟩,⟨⟨Z277,(R (R Z4212 u15 15) u79 79),Z277,Z277⟩,⟨Z1307,(R (R (R Z5272 u15 15) u79 79) u100 100),Z1307,Z1307⟩,⟨Z2188,Z6739,Z2188,Z2188⟩,⟨(R u124 Z3092 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z460,Z4528,Z460,Z460⟩,⟨Z1500,Z5572,Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z6857,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3493,Z7550,Z3493,Z3493⟩⟩,⟨⟨(R Z613 u80 80),(R Z4828 u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u39 Z1783 39),Z6138,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2519 113),Z7003,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3710,(R Z7790 u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4055 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1106,Z5122,Z1106,Z1106⟩,⟨Z2041,(R Z6486 u88 88),Z2041,Z2041⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7301 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z298,(R Z4258 u20 20),Z298,Z298⟩,⟨Z1353,(R (R Z5330 u20 20) u100 100),Z1353,Z1353⟩,⟨Z2229,Z6772,Z2229,Z2229⟩,⟨(R u127 Z3255 127),(R (R Z7438 u16 16) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z498,Z4602,Z498,Z498⟩,⟨(R u93 Z1534 93),Z5738,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6880 u128 128),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3545,(R Z7644 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z696,(R (R Z4923 u15 15) u79 79),Z696,Z696⟩,⟨Z1828,Z6214,Z1828,Z1828⟩,⟨(R u113 Z2551 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3758,(R Z7847 u128 128),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,Z4960,Z922,Z922⟩,⟨Z1937,(R (R Z6306 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u113 Z2603 113),Z7143,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z179,Z4130,Z179,Z179⟩,⟨Z1158,(R (R Z5209 u15 15) u79 79),Z1158,Z1158⟩,⟨Z2136,Z6594,Z2136,Z2136⟩,⟨(R u113 Z2934 113),Z7356,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z363,Z4334,Z363,Z363⟩,⟨(R u27 Z1419 27),(R Z5398 u20 20),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨Z2257,Z6811,Z2257,Z2257⟩,⟨Z3355,(R (R (R Z7460 u16 16) u80 80) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4761,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6022,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R Z2460 u16 16),(R (R Z6937 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3617,Z7738,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z985,Z5037,Z985,Z985⟩,⟨Z1967,Z6362,Z1967,Z1967⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z7192 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z255,(R (R (R Z4191 u15 15) u20 20) u79 79),Z255,Z255⟩,⟨Z1204,(R (R Z5238 u15 15) u79 79),Z1204,Z1204⟩,⟨Z2175,Z6690,Z2175,Z2175⟩,⟨(R u124 Z3028 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4442,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5474,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2298 45),Z6845,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3433,(R (R (R Z7482 u16 16) u80 80) u128 128),Z3433,Z3433⟩⟩,⟨⟨(R Z588 u16 16),(R Z4790 u20 20),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1736,Z6086,Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R Z6975 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3671,Z7770,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4010 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1040 u88 88),(R Z5079 u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u39 Z1996 39),Z6430,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2757 u56 56),Z7266,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z285,(R (R Z4220 u15 15) u79 79),Z285,Z285⟩,⟨Z1322,(R (R Z5292 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2199,(R (R Z6749 u16 16) u80 80),Z2199,Z2199⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R (R Z7425 u16 16) u80 80) u88 88),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z471,Z4534,Z471,Z471⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5608 u100 100),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2326 109),(R Z6862 u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3500,(R Z7604 u128 128),Z3500,Z3500⟩⟩,⟨⟨(R Z617 u80 80),(R Z4859 u100 100),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6154,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2523 49),Z7016,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3718,Z7798,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,Z5143,Z1114,Z1114⟩,⟨(R Z2056 u56 56),Z6502,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7305 u16 16) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4274 u20 20) u100 100),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1357,(R Z5335 u20 20),Z1357,Z1357⟩,⟨Z2235,(R (R Z6779 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7444 u16 16) u80 80),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z503,Z4652,Z503,Z503⟩,⟨(R u29 Z1555 29),Z5838,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z6891,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3563,(R (R Z7659 u88 88) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4928 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1832,(R (R Z6234 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u113 Z2555 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4938 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,Z6258,Z1837,Z1837⟩,⟨Z2575,(R Z7106 u128 128),Z2575,Z2575⟩⟩,⟨⟨Z159,Z4086,Z159,Z159⟩,⟨Z1141,Z5173,Z1141,Z1141⟩,⟨(R (R Z2078 u100 100) u103 103),Z6546,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u120 Z2872 120),(R Z7319 u128 128),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4294 u20 20),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u27 Z1369 27),(R Z5347 u20 20),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2240,(R (R Z6785 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3320,(R (R Z7449 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z508,(R (R Z4734 u15 15) u79 79),Z508,Z508⟩,⟨Z1606,Z5974,Z1606,Z1606⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6902 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3572,Z7689,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z930,Z4980,Z930,Z930⟩,⟨Z1948,(R (R Z6322 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u113 Z2614 113),Z7152,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z191 u100 100),Z4147,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1167,(R (R Z5216 u15 15) u79 79),Z1167,Z1167⟩,⟨Z2156,Z6614,Z2156,Z2156⟩,⟨(R Z2970 u60 60),Z7371,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z375 u16 16),Z4352,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u124 Z1452 124),Z5432,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2271 124),(R (R Z6828 u88 88) u128 128),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3375,(R (R Z7468 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R Z564 u79 79) u91 91),(R (R Z4773 u15 15) u79 79),(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6046,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2483 u80 80),(R (R Z6944 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3633,Z7745,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3982 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1019,(R (R Z5062 u15 15) u79 79),Z1019,Z1019⟩,⟨Z1973,Z6386,Z1973,Z1973⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z7197 u16 16) u80 80),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z265,(R (R Z4198 u15 15) u79 79),Z265,Z265⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5259 u15 15) u79 79),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2180,Z6721,Z2180,Z2180⟩,⟨(R u127 Z3042 127),(R (R Z7406 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4515 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1489 93),Z5536,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2310 45),Z6850,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3454,(R Z7500 u128 128),Z3454,Z3454⟩⟩,⟨⟨Z599,Z4804,Z599,Z599⟩,⟨(R Z1760 u100 100),Z6106,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2512 113),(R Z6991 u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3680,Z7777,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4022,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),Z5093,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2030,(R Z6458 u88 88),Z2030,Z2030⟩,⟨(R u120 Z2773 120),(R (R Z7293 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z291,(R (R Z4231 u15 15) u79 79),Z291,Z291⟩,⟨Z1330,(R Z5316 u20 20),Z1330,Z1330⟩,⟨Z2212,Z6759,Z2212,Z2212⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z486,(R Z4563 u100 100),Z486,Z486⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5708 u100 100),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6867,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3528,Z7618,Z3528,Z3528⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4906,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1821,Z6178,Z1821,Z1821⟩,⟨(R u49 Z2528 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3729,(R Z7816 u128 128),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z900,(R Z4945 u20 20),Z900,Z900⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6278,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2579 49),Z7128,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z165 u20 20),Z4099,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1145 u88 88),(R (R (R Z5197 u15 15) u20 20) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2110 109),Z6562,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7341 u88 88),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4318,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u27 Z1377 27),(R Z5368 u20 20),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2244,(R (R Z6790 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3333,(R (R Z7453 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z512,Z4740,Z512,Z512⟩,⟨(R Z1629 u16 16),Z5990,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6922,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3591,Z7699,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,Z5005,Z934,Z934⟩,⟨Z1956,(R (R Z6337 u16 16) u80 80),Z1956,Z1956⟩,⟨Z2626,(R (R Z7173 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),Z4155,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1194,(R (R (R Z5225 u15 15) u79 79) u100 100),Z1194,Z1194⟩,⟨Z2160,Z6630,Z2160,Z2160⟩,⟨(R u124 Z2987 124),Z7378,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z380,Z4386,Z380,Z380⟩,⟨(R u124 Z1457 124),Z5438,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 Z2278 124),Z6832,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3393,(R (R Z7474 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z569,(R (R Z4778 u15 15) u79 79),Z569,Z569⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6062,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6954,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3641,Z7749,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3990,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1029,(R (R Z5067 u15 15) u79 79),Z1029,Z1029⟩,⟨(R u39 Z1983 39),(R Z6402 u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2719 113),Z7224,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z273,(R (R Z4203 u15 15) u79 79),Z273,Z273⟩,⟨(R u93 Z1287 93),(R (R (R Z5268 u15 15) u79 79) u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2185,(R (R Z6733 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u124 Z3086 124),(R (R Z7413 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4520,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1494 93),(R Z5545 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z6854,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3488,Z7537,Z3488,Z3488⟩⟩,⟨⟨Z607,Z4819,Z607,Z607⟩,⟨Z1765,(R Z6122 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2516 113),Z6996,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3691,Z7784,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z5116,Z1095,Z1095⟩,⟨(R u39 Z2035 39),(R Z6474 u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2803 39),(R (R Z7298 u16 16) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z295,(R (R Z4236 u15 15) u79 79),Z295,Z295⟩,⟨Z1347,(R Z5321 u20 20),Z1347,Z1347⟩,⟨Z2220,Z6769,Z2220,Z2220⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7435 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z495,Z4598,Z495,Z495⟩,⟨(R u93 Z1529 93),Z5720,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2336 45),(R Z6873 u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3538,(R Z7635 u88 88),Z3538,Z3538⟩⟩,⟨⟨(R Z693 u16 16),Z4916,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1825,Z6202,Z1825,Z1825⟩,⟨(R u49 Z2532 49),Z7066,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3738,(R Z7826 u128 128),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3814,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z907 u20 20),(R Z4956 u100 100),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1924,(R (R Z6298 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u49 Z2589 49),Z7137,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z173,(R (R Z4123 u15 15) u79 79),Z173,Z173⟩,⟨Z1149,(R (R (R Z5202 u15 15) u20 20) u79 79),Z1149,Z1149⟩,⟨(R u109 Z2122 109),Z6582,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R Z7352 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z357,(R Z4330 u100 100),Z357,Z357⟩,⟨Z1413,(R (R Z5377 u20 20) u100 100),Z1413,Z1413⟩,⟨Z2251,Z6799,Z2251,Z2251⟩,⟨Z3351,(R (R Z7457 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u27 Z532 27),Z4753,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6010,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2457 u16 16),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3614,Z7734,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R Z5016 u100 100),Z969,Z969⟩,⟨Z1963,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1963,Z1963⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7189 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4164,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),(R (R Z5230 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2170,Z6662,Z2170,Z2170⟩,⟨(R u27 Z3015 27),(R Z7394 u128 128),(R u27 Z3015 27),(R u27 Z3015 27)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4427,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1470 29),(R Z5464 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2287 124),Z6841,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3410,(R (R (R Z7478 u16 16) u80 80) u128 128),Z3410,Z3410⟩⟩,⟨⟨Z580,(R Z4786 u20 20),Z580,Z580⟩,⟨Z1729,Z6078,Z1729,Z1729⟩,⟨(R u49 Z2496 49),Z6966,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3649,(R Z7758 u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z4006,Z88,Z88⟩,⟨(R Z1036 u88 88),(R Z5075 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u39 Z1990 39),Z6418,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u62 Z2742 62),Z7257,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z282,(R (R (R Z4215 u15 15) u79 79) u100 100),Z282,Z282⟩,⟨Z1310,(R (R Z5278 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2189,Z6741,Z2189,Z2189⟩,⟨(R u124 Z3093 124),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z465,Z4530,Z465,Z465⟩,⟨(R u29 Z1501 29),Z5601,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z6858,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3495,(R Z7551 u128 128),Z3495,Z3495⟩⟩,⟨⟨(R Z614 u80 80),(R Z4849 u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1789,Z6142,Z1789,Z1789⟩,⟨(R u113 Z2520 113),Z7004,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3713,(R Z7793 u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4056 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,(R Z5138 u100 100),Z1107,Z1107⟩,⟨Z2043,(R (R Z6489 u88 88) u128 128),Z2043,Z2043⟩,⟨(R u120 Z2817 120),(R (R Z7302 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z299,(R Z4260 u20 20),Z299,Z299⟩,⟨Z1354,(R Z5331 u20 20),Z1354,Z1354⟩,⟨Z2230,Z6773,Z2230,Z2230⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7439 u16 16) u80 80),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z500,Z4603,Z500,Z500⟩,⟨(R Z1552 u126 126),(R Z5754 u100 100),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2356 109),(R Z6882 u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3546,(R (R Z7651 u88 88) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4924 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1829,Z6218,Z1829,Z1829⟩,⟨(R u113 Z2552 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z923,(R Z4969 u100 100),Z923,Z923⟩,⟨Z1940,(R (R Z6309 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u113 Z2604 113),(R Z7144 u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z181,Z4134,Z181,Z181⟩,⟨Z1160,(R (R Z5211 u15 15) u79 79),Z1160,Z1160⟩,⟨Z2144,(R Z6598 u128 128),Z2144,Z2144⟩,⟨(R Z2942 u125 125),(R Z7361 u128 128),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z365,Z4336,Z365,Z365⟩,⟨Z1425,(R Z5403 u20 20),Z1425,Z1425⟩,⟨Z2260,Z6813,Z2260,Z2260⟩,⟨Z3357,(R (R Z7462 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z560 u79 79),(R (R (R Z4768 u15 15) u20 20) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6030,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R Z2461 u16 16),(R (R Z6938 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3618,(R Z7740 u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z986 u91 91),(R (R (R Z5057 u15 15) u20 20) u79 79),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1968,Z6366,Z1968,Z1968⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z7193 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z256,(R (R (R Z4192 u15 15) u20 20) u79 79),Z256,Z256⟩,⟨Z1209,(R (R Z5240 u15 15) u79 79),Z1209,Z1209⟩,⟨Z2176,Z6694,Z2176,Z2176⟩,⟨(R u127 (R u124 Z3030 124) 127),(R (R Z7402 u16 16) u80 80),(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4446,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1484 93),Z5494,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z6846,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3434,(R (R Z7484 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z590 u16 16),(R Z4794 u20 20),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1737,Z6090,Z1737,Z1737⟩,⟨(R u113 Z2508 113),Z6982,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3672,Z7771,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4011 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1041 u88 88),(R Z5081 u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u39 Z1998 39),Z6434,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2763 120),Z7267,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z286,(R (R Z4226 u15 15) u79 79),Z286,Z286⟩,⟨Z1323,(R (R Z5293 u15 15) u79 79),Z1323,Z1323⟩,⟨Z2204,Z6755,Z2204,Z2204⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R (R Z7426 u16 16) u80 80) u88 88),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z472,Z4536,Z472,Z472⟩,⟨(R u29 Z1505 29),(R Z5610 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6863,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3501,Z7607,Z3501,Z3501⟩⟩,⟨⟨Z618,(R Z4861 u100 100),Z618,Z618⟩,⟨(R Z1815 u100 100),Z6158,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2524 49),Z7017,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3719,(R Z7802 u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z139,Z4070,Z139,Z139⟩,⟨Z1116,(R Z5148 u100 100),Z1116,Z1116⟩,⟨(R u120 Z2070 120),Z6506,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u127 Z2828 127),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4276 u20 20) u100 100),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1358,(R Z5341 u20 20),Z1358,Z1358⟩,⟨Z2236,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2236,Z2236⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7445 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z504,Z4654,Z504,Z504⟩,⟨(R u29 (R u27 Z1564 27) 29),Z5954,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u109 Z2362 109),Z6892,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3564,(R (R Z7666 u88 88) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z722,(R (R Z4930 u15 15) u79 79),Z722,Z722⟩,⟨Z1833,Z6238,Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4939 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1838,Z6262,Z1838,Z1838⟩,⟨(R u49 Z2576 49),(R Z7111 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z162 u20 20),Z4088,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1142 u88 88),(R (R (R Z5193 u15 15) u20 20) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2083,Z6550,Z2083,Z2083⟩,⟨(R u120 Z2878 120),(R Z7332 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4296 u20 20),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u27 Z1370 27),(R (R Z5363 u20 20) u100 100),(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨Z2241,(R (R Z6786 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3324,(R (R Z7450 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z509,(R Z4735 u20 20),Z509,Z509⟩,⟨Z1621,Z5978,Z1621,Z1621⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6908,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3574,Z7691,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3850,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z931,(R Z4981 u100 100),Z931,Z931⟩,⟨Z1949,(R (R Z6326 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u113 Z2615 113),Z7153,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z192 u100 100),Z4148,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1172,(R (R Z5217 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2157,Z6618,Z2157,Z2157⟩,⟨(R u124 Z2975 124),Z7372,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z376,Z4378,Z376,Z376⟩,⟨Z1453,(R Z5433 u100 100),Z1453,Z1453⟩,⟨Z2272,Z6829,Z2272,Z2272⟩,⟨Z3382,(R (R Z7469 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z565,(R (R (R Z4774 u15 15) u79 79) u100 100),Z565,Z565⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6050,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R (R Z6945 u16 16) u80 80) u128 128),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3635,Z7746,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3983 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R (R (R Z5063 u15 15) u79 79) u100 100),Z1023,Z1023⟩,⟨Z1974,Z6390,Z1974,Z1974⟩,⟨(R u49 Z2682 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,(R (R Z4199 u15 15) u79 79),Z267,Z267⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5261 u15 15) u79 79),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2182,Z6722,Z2182,Z2182⟩,⟨(R u124 Z3080 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4516 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1490 93),Z5537,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6851,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3455,(R Z7530 u128 128),Z3455,Z3455⟩⟩,⟨⟨Z600,Z4815,Z600,Z600⟩,⟨(R Z1761 u100 100),(R (R Z6110 u16 16) u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2513 113),Z6992,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3682,Z7779,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4026,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),Z5095,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z2031 39),(R Z6462 u88 88),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2776 120),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z292,(R (R Z4232 u15 15) u79 79),Z292,Z292⟩,⟨Z1336,(R (R Z5317 u20 20) u100 100),Z1336,Z1336⟩,⟨Z2214,(R Z6763 u128 128),Z2214,Z2214⟩,⟨(R u62 Z3169 62),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z488,(R Z4567 u100 100),Z488,Z488⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5710 u100 100),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2333 45),(R Z6868 u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3531,(R Z7629 u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4910,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1822,Z6182,Z1822,Z1822⟩,⟨(R u49 Z2529 49),(R Z7056 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3733,Z7818,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z904 u20 20),(R Z4946 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u109 Z1905 109),Z6282,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2586 49),Z7129,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z166 u20 20),Z4102,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1146,(R (R (R (R Z5198 u15 15) u20 20) u79 79) u100 100),Z1146,Z1146⟩,⟨(R u109 Z2115 109),Z6570,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7344,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z353,Z4319,Z353,Z353⟩,⟨(R u27 Z1380 27),(R (R Z5373 u20 20) u100 100),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2246,(R (R Z6791 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3335,(R (R Z7454 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u27 Z515 27),(R Z4741 u100 100),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1630 u16 16),Z5994,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2435,(R Z6931 u128 128),Z2435,Z2435⟩,⟨Z3594,Z7706,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,Z5006,Z936,Z936⟩,⟨Z1957,(R (R Z6341 u16 16) u80 80),Z1957,Z1957⟩,⟨Z2628,Z7180,Z2628,Z2628⟩⟩,⟨⟨Z218,Z4156,Z218,Z218⟩,⟨(R Z1195 u88 88),(R (R Z5226 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2162,Z6638,Z2162,Z2162⟩,⟨(R u124 Z2988 124),(R Z7382 u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z383,Z4388,Z383,Z383⟩,⟨(R u124 Z1458 124),(R Z5454 u100 100),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2280 124),Z6833,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3395,(R (R Z7475 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z573,(R (R Z4779 u15 15) u79 79),Z573,Z573⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6066,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),Z6961,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3642,(R Z7753 u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3991,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1030,(R (R Z5068 u15 15) u79 79),Z1030,Z1030⟩,⟨(R u39 Z1984 39),Z6406,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2720 113),Z7238,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z275,(R (R Z4210 u15 15) u79 79),Z275,Z275⟩,⟨(R u93 Z1299 93),(R (R (R Z5270 u15 15) u79 79) u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2186,Z6735,Z2186,Z2186⟩,⟨(R u124 Z3087 124),(R (R Z7414 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z455,Z4526,Z455,Z455⟩,⟨(R u93 Z1496 93),(R Z5546 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),(R Z6855 u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3489,(R Z7538 u128 128),Z3489,Z3489⟩⟩,⟨⟨Z611,Z4820,Z611,Z611⟩,⟨(R u39 Z1770 39),Z6130,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2517 113),(R Z7000 u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3707,Z7785,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4053 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1096,(R Z5117 u100 100),Z1096,Z1096⟩,⟨(R u39 Z2037 39),(R Z6478 u88 88),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u39 Z2806 39),(R (R Z7299 u16 16) u80 80),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z296,(R Z4254 u20 20),Z296,Z296⟩,⟨Z1348,(R Z5322 u20 20),Z1348,Z1348⟩,⟨Z2223,Z6770,Z2223,Z2223⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7436 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z496,Z4599,Z496,Z496⟩,⟨(R u93 Z1531 93),Z5732,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6875,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3540,(R Z7636 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4921 u15 15) u20 20) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1826,Z6206,Z1826,Z1826⟩,⟨(R u113 Z2549 113),(R Z7067 u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3741,(R Z7829 u128 128),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,Z4957,Z920,Z920⟩,⟨Z1931,(R (R (R Z6301 u16 16) u80 80) u88 88),Z1931,Z1931⟩,⟨(R u49 Z2591 49),Z7138,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z175,(R (R Z4124 u15 15) u79 79),Z175,Z175⟩,⟨Z1154,(R (R (R Z5203 u15 15) u20 20) u79 79),Z1154,Z1154⟩,⟨(R u109 Z2128 109),Z6586,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),Z7354,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z359,(R Z4331 u100 100),Z359,Z359⟩,⟨(R u27 Z1414 27),(R Z5385 u20 20),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2253,Z6801,Z2253,Z2253⟩,⟨Z3352,(R (R Z7458 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z542,Z4757,Z542,Z542⟩,⟨(R (R Z1655 u80 80) u128 128),Z6014,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2458 u16 16),(R (R Z6935 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3615,Z7735,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z972,Z5022,Z972,Z972⟩,⟨Z1965,Z6350,Z1965,Z1965⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z244,Z4168,Z244,Z244⟩,⟨(R Z1199 u88 88),(R (R Z5236 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2171,Z6666,Z2171,Z2171⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R (R Z7399 u16 16) u80 80) u88 88),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4430 u100 100),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1473 29),(R Z5466 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2290 u100 100),Z6842,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3413,(R (R Z7480 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z581,(R Z4788 u20 20),Z581,Z581⟩,⟨Z1734,Z6081,Z1734,Z1734⟩,⟨(R u49 Z2505 49),(R Z6970 u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3651,(R Z7762 u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4007,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1037 u88 88),(R Z5077 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u39 Z1994 39),Z6422,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u62 Z2751 62),Z7258,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z283,(R (R (R Z4216 u15 15) u79 79) u100 100),Z283,Z283⟩,⟨Z1316,(R (R Z5279 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2197,Z6742,Z2197,Z2197⟩,⟨(R u124 Z3094 124),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z466,Z4531,Z466,Z466⟩,⟨(R u29 Z1502 29),Z5602,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z6860,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3496,(R Z7596 u128 128),Z3496,Z3496⟩⟩,⟨⟨Z615,Z4850,Z615,Z615⟩,⟨(R (R Z1812 u100 100) u103 103),Z6146,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2521 113),(R Z7008 u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3715,(R Z7795 u128 128),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4058 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,Z5141,Z1108,Z1108⟩,⟨Z2045,Z6494,Z2045,Z2045⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7303 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z300,(R Z4262 u20 20),Z300,Z300⟩,⟨Z1355,(R Z5333 u20 20),Z1355,Z1355⟩,⟨Z2232,Z6774,Z2232,Z2232⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7442 u16 16) u80 80),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z501,Z4604,Z501,Z501⟩,⟨Z1553,(R Z5768 u100 100),Z1553,Z1553⟩,⟨(R u109 Z2357 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3547,(R Z7653 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4926 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1830,Z6222,Z1830,Z1830⟩,⟨(R u113 Z2553 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z924,Z4970,Z924,Z924⟩,⟨Z1943,(R (R Z6310 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z7145,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z184,Z4136,Z184,Z184⟩,⟨Z1161,(R (R (R Z5212 u15 15) u79 79) u100 100),Z1161,Z1161⟩,⟨Z2150,Z6602,Z2150,Z2150⟩,⟨Z2946,Z7363,Z2946,Z2946⟩⟩,⟨⟨Z366,Z4342,Z366,Z366⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5421 u100 100),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2266 u60 60),(R Z6817 u128 128),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3359,(R (R Z7463 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R (R Z561 u79 79) u91 91),(R (R Z4769 u15 15) u79 79),(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,⟨Z1659,Z6034,Z1659,Z1659⟩,⟨Z2466,(R (R Z6939 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3619,Z7741,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z988 u91 91),(R (R Z5058 u15 15) u79 79),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1969,Z6374,Z1969,Z1969⟩,⟨(R u120 Z2661 120),(R (R Z7194 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z261,(R (R Z4194 u15 15) u79 79),Z261,Z261⟩,⟨Z1215,(R (R Z5241 u15 15) u79 79),Z1215,Z1215⟩,⟨Z2177,Z6713,Z2177,Z2177⟩,⟨(R u127 (R u124 Z3031 124) 127),(R (R Z7403 u16 16) u80 80),(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4450,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1485 93),(R Z5511 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2302 45),(R Z6847 u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3437,(R (R Z7486 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨(R Z591 u16 16),Z4799,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1755,Z6094,Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6983,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3675,Z7773,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4012 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),(R Z5083 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1999 39),Z6438,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2764 120),(R Z7277 u128 128),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z287,(R (R Z4227 u15 15) u79 79),Z287,Z287⟩,⟨Z1327,(R (R Z5298 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2209,Z6756,Z2209,Z2209⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R (R Z7427 u16 16) u80 80) u88 88),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z475,(R Z4553 u100 100),Z475,Z475⟩,⟨(R u29 Z1506 29),Z5618,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2329,Z6864,Z2329,Z2329⟩,⟨Z3505,(R Z7611 u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4862 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1817 u103 103),Z6162,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2525 49),(R Z7021 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3721,Z7803,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,⟨Z1119,(R Z5150 u100 100),Z1119,Z1119⟩,⟨Z2071,Z6534,Z2071,Z2071⟩,⟨(R u127 Z2831 127),Z7311,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z329,(R Z4286 u20 20),Z329,Z329⟩,⟨Z1359,(R (R Z5342 u20 20) u100 100),Z1359,Z1359⟩,⟨Z2237,(R (R Z6782 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u62 Z3280 62),(R (R Z7446 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z505,Z4656,Z505,Z505⟩,⟨(R u93 Z1581 93),Z5958,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),Z6894,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3566,(R Z7671 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4931 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1834,Z6242,Z1834,Z1834⟩,⟨(R u113 Z2557 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3797,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4941 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1840,Z6266,Z1840,Z1840⟩,⟨(R u49 Z2577 49),Z7119,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z163,Z4094,Z163,Z163⟩,⟨(R Z1143 u88 88),(R (R (R Z5194 u15 15) u20 20) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),Z6554,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7334 u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4314,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u27 Z1374 27),(R Z5364 u20 20),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2242,(R (R Z6787 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3325,(R (R Z7451 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z510,Z4736,Z510,Z510⟩,⟨Z1624,(R Z5982 u88 88),Z1624,Z1624⟩,⟨(R u109 Z2409 109),(R Z6916 u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3585,(R Z7696 u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z932,Z4986,Z932,Z932⟩,⟨Z1951,(R (R Z6330 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u113 Z2616 113),Z7156,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z193 u100 100),(R Z4151 u100 100),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1190,(R (R Z5222 u15 15) u79 79),Z1190,Z1190⟩,⟨Z2158,Z6622,Z2158,Z2158⟩,⟨(R u124 Z2976 124),(R Z7376 u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4380,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u124 Z1454 124),Z5434,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 Z2274 124),Z6830,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3384,(R (R Z7472 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z567,(R (R Z4775 u15 15) u79 79),Z567,Z567⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6054 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6946,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3637,(R Z7747 u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3984 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1024,(R (R Z5064 u15 15) u79 79),Z1024,Z1024⟩,⟨Z1975,Z6394,Z1975,Z1975⟩,⟨(R u113 Z2708 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z268,(R (R Z4200 u15 15) u79 79),Z268,Z268⟩,⟨(R u29 (R u27 Z1255 27) 29),(R (R Z5262 u15 15) u79 79),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2183,Z6724,Z2183,Z2183⟩,⟨(R u124 Z3081 124),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4518,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1491 93),(R Z5542 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z6852,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3456,Z7532,Z3456,Z3456⟩⟩,⟨⟨Z605,(R Z4816 u100 100),Z605,Z605⟩,⟨(R Z1762 u100 100),Z6114,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2514 113),Z6994,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3684,(R Z7781 u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R Z5105 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z2032 39),(R Z6466 u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2785 u126 126),(R (R Z7296 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z293,(R (R Z4234 u15 15) u79 79),Z293,Z293⟩,⟨Z1344,(R Z5318 u20 20),Z1344,Z1344⟩,⟨Z2217,(R (R Z6764 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u62 (R Z3179 u61 61) 62),(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z489,Z4594,Z489,Z489⟩,⟨(R u93 Z1527 93),(R Z5711 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),Z6869,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3533,(R Z7633 u88 88),Z3533,Z3533⟩⟩,⟨⟨Z671,(R Z4911 u100 100),Z671,Z671⟩,⟨Z1823,Z6194,Z1823,Z1823⟩,⟨(R u49 Z2530 49),Z7059,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3735,Z7821,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z905 u20 20),(R Z4947 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u109 Z1906 109),(R Z6289 u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),Z7130,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z167 u20 20),Z4104,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1147 u88 88),(R (R (R Z5199 u15 15) u20 20) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2116 109),Z6574,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7345,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z354,Z4320,Z354,Z354⟩,⟨(R u27 Z1381 27),(R (R Z5375 u20 20) u100 100),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨Z2247,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2247,Z2247⟩,⟨Z3337,(R (R Z7455 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u27 Z522 27),Z4742,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1631 u16 16),Z5998,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2452,(R (R Z6932 u16 16) u80 80),Z2452,Z2452⟩,⟨Z3595,(R Z7711 u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z959 u20 20),Z5007,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1961,(R (R Z6342 u16 16) u80 80),Z1961,Z1961⟩,⟨(R (R Z2649 u56 56) u60 60),Z7185,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4162,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),(R (R Z5228 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2164,Z6654,Z2164,Z2164⟩,⟨(R Z2997 u126 126),Z7383,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z386,Z4398,Z386,Z386⟩,⟨(R u124 Z1459 124),Z5458,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2281,Z6839,Z2281,Z2281⟩,⟨Z3397,(R (R Z7476 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨Z574,(R Z4784 u20 20),Z574,Z574⟩,⟨Z1712,Z6070,Z1712,Z1712⟩,⟨(R u49 Z2494 49),Z6962,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3644,Z7754,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3994,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,(R Z5073 u20 20),Z1031,Z1031⟩,⟨(R u39 Z1987 39),Z6410,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2731 u125 125),Z7239,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z276,(R (R Z4211 u15 15) u79 79),Z276,Z276⟩,⟨(R Z1304 u91 91),(R (R (R Z5271 u15 15) u79 79) u100 100),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2187,Z6738,Z2187,Z2187⟩,⟨(R u124 Z3088 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z459,Z4527,Z459,Z459⟩,⟨(R (R u93 Z1499 93) u125 125),Z5554,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2318 109),Z6856,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3491,Z7549,Z3491,Z3491⟩⟩,⟨⟨(R Z612 u80 80),Z4827,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u39 Z1782 39),Z6134,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2518 113),Z7002,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3708,(R Z7786 u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4054 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1105,Z5118,Z1105,Z1105⟩,⟨(R u39 Z2039 39),(R Z6482 u88 88),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7300 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z297,(R Z4256 u20 20),Z297,Z297⟩,⟨Z1349,(R Z5329 u20 20),Z1349,Z1349⟩,⟨Z2224,Z6771,Z2224,Z2224⟩,⟨(R u127 Z3254 127),(R (R Z7437 u16 16) u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z497,Z4600,Z497,Z497⟩,⟨(R u93 Z1532 93),Z5733,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2338 45),(R Z6877 u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3543,(R Z7643 u88 88),Z3543,Z3543⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4922 u15 15) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1827,Z6210,Z1827,Z1827⟩,⟨(R u113 Z2550 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3756,(R Z7831 u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,Z4959,Z921,Z921⟩,⟨Z1936,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1936,Z1936⟩,⟨(R u113 Z2602 113),Z7139,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z178,(R Z4126 u20 20),Z178,Z178⟩,⟨Z1155,(R (R Z5208 u15 15) u79 79),Z1155,Z1155⟩,⟨Z2133,Z6590,Z2133,Z2133⟩,⟨(R u113 Z2933 113),Z7355,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z360,(R Z4332 u100 100),Z360,Z360⟩,⟨(R u27 Z1416 27),(R Z5397 u20 20),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨Z2255,(R Z6805 u128 128),Z2255,Z2255⟩,⟨Z3353,(R (R Z7459 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z547,(R Z4758 u100 100),Z547,Z547⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6018,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R Z2459 u16 16),(R (R Z6936 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3616,Z7736,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z984 u91 91),Z5023,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1966,(R Z6354 u88 88),Z1966,Z1966⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7191 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z247,(R (R (R Z4190 u15 15) u20 20) u79 79),Z247,Z247⟩,⟨Z1203,(R (R (R Z5237 u15 15) u79 79) u100 100),Z1203,Z1203⟩,⟨Z2173,Z6678,Z2173,Z2173⟩,⟨(R u127 (R u124 Z3026 124) 127),(R (R Z7400 u16 16) u80 80),(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4434,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1475 29),(R Z5467 u100 100),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),Z6843,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3417,(R (R Z7481 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z585,(R (R Z4789 u20 20) u100 100),Z585,Z585⟩,⟨Z1735,Z6082,Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R Z6971 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3656,Z7769,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4008,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1038 u88 88),(R (R Z5078 u20 20) u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u39 Z1995 39),Z6426,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u62 Z2754 62),Z7259,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z284,(R (R Z4219 u15 15) u79 79),Z284,Z284⟩,⟨Z1321,(R (R Z5280 u15 15) u79 79),Z1321,Z1321⟩,⟨Z2198,Z6744,Z2198,Z2198⟩,⟨(R u124 Z3098 124),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z469,Z4532,Z469,Z469⟩,⟨(R u29 Z1503 29),Z5603,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),Z6861,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3498,Z7598,Z3498,Z3498⟩⟩,⟨⟨(R Z616 u80 80),Z4852,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6150,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2522,(R Z7015 u128 128),Z2522,Z2522⟩,⟨Z3716,Z7797,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4062,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,Z5142,Z1111,Z1111⟩,⟨Z2048,Z6498,Z2048,Z2048⟩,⟨(R u120 Z2820 120),(R (R Z7304 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4270 u20 20),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1356,(R Z5334 u20 20),Z1356,Z1356⟩,⟨Z2233,(R Z6778 u128 128),Z2233,Z2233⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R (R Z7443 u16 16) u80 80) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z502,Z4651,Z502,Z502⟩,⟨(R u29 (R u27 Z1554 27) 29),Z5802,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u109 Z2359 109),Z6887,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3550,(R Z7658 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4927 u15 15) u79 79) u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1831,(R (R Z6233 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2554 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3842,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,Z4972,Z926,Z926⟩,⟨Z1945,(R (R Z6314 u16 16) u80 80),Z1945,Z1945⟩,⟨(R u113 Z2612 113),Z7146,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z189 u100 100),Z4138,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1164,(R (R Z5213 u15 15) u79 79),Z1164,Z1164⟩,⟨Z2151,Z6606,Z2151,Z2151⟩,⟨(R u62 Z2953 62),Z7364,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z369,Z4346,Z369,Z369⟩,⟨Z1450,Z5422,Z1450,Z1450⟩,⟨(R Z2268 u60 60),(R Z6818 u88 88),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3366,(R (R Z7466 u16 16) u80 80),Z3366,Z3366⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4770 u15 15) u79 79),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6038,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2472,(R (R Z6940 u16 16) u80 80),Z2472,Z2472⟩,⟨Z3620,Z7742,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3954,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1017,(R (R Z5059 u15 15) u79 79),Z1017,Z1017⟩,⟨Z1971,Z6378,Z1971,Z1971⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7195 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z262,(R (R Z4195 u15 15) u79 79),Z262,Z262⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z5242 u15 15) u79 79),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2178,(R (R Z6716 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u124 Z3033 124),(R (R Z7404 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4452,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),Z5516,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2305 45),Z6848,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3451,(R (R (R Z7487 u16 16) u80 80) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z593,Z4800,Z593,Z593⟩,⟨Z1756,Z6102,Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z6984,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3677,(R Z7775 u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4014,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),Z5089,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2001 39),Z6442,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2770,Z7290,Z2770,Z2770⟩⟩,⟨⟨Z288,(R (R Z4228 u15 15) u79 79),Z288,Z288⟩,⟨Z1328,(R Z5313 u20 20),Z1328,Z1328⟩,⟨Z2210,Z6757,Z2210,Z2210⟩,⟨(R u124 Z3102 124),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z478,(R Z4556 u100 100),Z478,Z478⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5633,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2330 45),Z6865,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3506,Z7613,Z3506,Z3506⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4869,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1819,Z6170,Z1819,Z1819⟩,⟨(R u49 Z2526 49),(R Z7030 u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3725,Z7806,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z150,Z4078,Z150,Z150⟩,⟨Z1120,Z5158,Z1120,Z1120⟩,⟨(R u120 Z2072 120),Z6538,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2867 120),Z7313,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z332,(R Z4290 u20 20),Z332,Z332⟩,⟨(R u27 Z1362 27),(R Z5343 u20 20),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2238,(R (R Z6783 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3317,(R (R Z7447 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z506,Z4676,Z506,Z506⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5962,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2382,Z6895,Z2382,Z2382⟩,⟨Z3569,(R (R Z7672 u88 88) u128 128),Z3569,Z3569⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4932 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1835,(R Z6246 u88 88),Z1835,Z1835⟩,⟨(R u113 Z2558 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31298 ok31298)
