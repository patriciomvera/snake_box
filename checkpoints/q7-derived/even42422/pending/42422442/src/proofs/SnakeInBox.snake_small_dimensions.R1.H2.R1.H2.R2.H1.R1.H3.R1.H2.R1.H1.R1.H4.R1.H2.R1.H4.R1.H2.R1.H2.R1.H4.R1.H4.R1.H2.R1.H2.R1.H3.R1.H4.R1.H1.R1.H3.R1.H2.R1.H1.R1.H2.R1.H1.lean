import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s32442 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 135253218738246) (lf 57349)) (node (lf 1417261) (lf 9298167905236374257692) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 8855392017465150701620) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 2056376) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1006739467) (lf 10939269160) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 9298077834343338311710) (lf 3691421747) (lf 3691421747)) (node (lf 6510288969) (lf 1080980466318344256) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513980596) (lf 108860778528776) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99516339626131) (lf 954875282128011340) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515700) (lf 138546787237928) (lf 1515700) (lf 1515700)) (node (lf 8523604047) (lf 9298167936022699835476) (lf 8523604047) (lf 8523604047)) (node (lf 8523849793) (lf 8781325800401094754324) (lf 8523849793) (lf 8523849793))) (node (node (lf 10551960982613777399830) (lf 8264916049926136627228) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1728707) (lf 7379508373079091216430) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 101165002088468) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 127554355527716) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3309933) (lf 9076870059731589120088) (lf 1597587)) (node (lf 130303739125901) (lf 7527046288075924013086) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704470319253) (lf 1135007169977516086) (lf 134704470319253) (lf 134704470319253)) (node (lf 140203773452463) (lf 16846258284) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9887797121270128132100) (lf 918841537910636588) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973740197) (lf 9371954882630858309662) (lf 101716973740197) (lf 101716973740197)) (node (lf 1007711) (lf 1080973869248528456) (lf 1007711) (lf 1007711)) (node (lf 140204310323415) (lf 828752500785184780) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 2080563207) (lf 1135023665269669972) (lf 2080563207) (lf 2080563207)) (node (lf 1564827) (lf 8264925065921484406828) (lf 1564827) (lf 1564827)) (node (lf 827427) (lf 90170356359204) (lf 827427) (lf 827427)) (node (lf 7584096321) (lf 118757188632596) (lf 7584096321) (lf 7584096321))) (node (node (lf 1466531) (lf 7896017197248293535772) (lf 1466531) (lf 1466531)) (node (lf 1035945575462789314) (lf 1144009971319963694) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132506789404873) (lf 972859991139221526) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391797) (lf 108862791794726) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 25841409253391) (lf 810734798640676894) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511405016791359471638) (lf 8265096208204882935862) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584161841) (lf 828743704423596040) (lf 7584161841) (lf 7584161841))) (node (node (lf 43433863667727) (lf 98966985769012) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424645268) (lf 918829986595848232) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1663131) (lf 1135019264605536332) (lf 1663131) (lf 1663131)) (node (lf 7852597337) (lf 135249326424076) (lf 7852597337) (lf 7852597337))) (node (node (lf 963870386419851410) (lf 1144046257687216240) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107765) (lf 954857684640202796) (lf 8389107765) (lf 8389107765)) (node (lf 1925283) (lf 1130533257969762312) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 1107967979624464406) (lf 3293449) (lf 3293449))) (node (node (lf 30239724199943) (lf 963856087936139292) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107668906121) (lf 8265105211006091182126) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 1130531060825522212) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 14496235568) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 1134996726765027356) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 954849988058808350) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076770979996205891734) (lf 1144024264971190336) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056519836713138) (lf 91268592222216) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 116561319460928) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 123151745286184) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304989) (lf 1080980466318344270) (lf 15101304989) (lf 15101304989)) (node (lf 1139548161054703804) (lf 1071957875914293262) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1302683) (lf 810733698323644444) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 9298077842039919706156) (lf 4228309023) (lf 4228309023)) (node (lf 16443580645) (lf 1071941932861472780) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 828753601907441700) (lf 3440925) (lf 3440925))) (node (node (lf 57727112241189) (lf 8855355975473992138780) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 1135006070465888308) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823917) (lf 12348424219) (lf 132507057823917) (lf 132507057823917)) (node (lf 3539279) (lf 15570763880) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 130856380121176) (lf 1138821)) (node (lf 26941055082509) (lf 9372080982320913285148) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 8855446060660679245876) (lf 14430134419) (lf 14430134419)) (node (lf 61029808201775) (lf 135252279255158) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 11476770955) (lf 117658683621416) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 1134993975838097438) (lf 16308936883) (lf 16308936883)) (node (lf 123709622509781) (lf 1080981565829988416) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023543) (lf 127552476479496) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 1135019267223158860) (lf 117108525670533) (lf 117108525670533)) (node (lf 516147) (lf 1135023662652096552) (lf 516147) (lf 516147)) (node (lf 17114603743) (lf 9372081013107238862932) (lf 17114603743) (lf 17114603743)) (node (lf 8523751521) (lf 9076545763175022510100) (lf 8523751521) (lf 8523751521))) (node (node (lf 14966579351) (lf 783712101364776988) (lf 14966579351) (lf 14966579351)) (node (lf 1459221260487196676) (lf 819750794927980590) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16040911047) (lf 10403086356) (lf 16040911047) (lf 16040911047)) (node (lf 3391789) (lf 135250937036836) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 846771849111306380) (lf 9297933719155262193694) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990910679573217428) (lf 8265042165009354391606) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1144046262788374702) (lf 16846323828) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10537246853) (lf 1135001675037114412) (lf 10537246853) (lf 10537246853)) (node (lf 103916265447589) (lf 783720896249823272) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810643) (lf 9298113886230101524552) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365782) (lf 101164465389580) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 5838921751) (lf 1008923977362178134) (lf 5838921751) (lf 5838921751)) (node (lf 2056371) (lf 7527082324569524437036) (lf 2056371) (lf 2056371)) (node (lf 13060808272824844976162) (lf 1130481580922486792) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3219847) (lf 134150351650836) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414891845003001860) (lf 819740898383806492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575395639430) (lf 8855337970971087274030) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461640) (lf 1107970730551590934) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408183) (lf 130853024677926) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122169870) (lf 8855247890182446678046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441748119) (lf 8855446061760190873654) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507124990184) (lf 828744803935240200) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745222795) (lf 1008913530995081268) (lf 11745222795) (lf 11745222795)) (node (lf 11437260579116744491030) (lf 1135002771930857512) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321741) (lf 8855392030659290234956) (lf 6510321741) (lf 6510321741)) (node (lf 1040507) (lf 828743704826249230) (lf 1040507) (lf 1040507))) (node (node (lf 5972877333) (lf 711654505716105244) (lf 5972877333) (lf 5972877333)) (node (lf 12685058221) (lf 1135001672419377196) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 1130538755527983112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 1062950677196406806) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120682653817520134) (lf 1144000075715313692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044953874296258696) (lf 9298167915131978907694) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722466349) (lf 1107975678689460260) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342661) (lf 16375513136) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 89620801191966) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688749) (lf 1134993975837982750) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332287348821) (lf 1008918473160097856) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566549) (lf 891787497708060680) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013723795) (lf 123158389325888) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 918844280247222312) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353229) (lf 1080981565829988430) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 127552879132686) (lf 2089087) (lf 2089087))) (node (node (lf 10478020865789331144716) (lf 954848888546983964) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341855) (lf 1144008871808450604) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 747682759824424974) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 101166076002340) (lf 3359007) (lf 3359007))) (node (node (lf 26940786647049) (lf 1080949679992717340) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472097464460) (lf 8855337974269622157364) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590605) (lf 1269808) (lf 139104127590605) (lf 139104127590605)) (node (lf 3473749) (lf 16510287990) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 130857453863016) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 900806791724859422) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933972369429) (lf 9372080995515052818484) (lf 48933972369429) (lf 48933972369429)) (node (lf 110621361578709332567638062) (lf 1071965573368102982) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7453250302387237781643) (lf 138549404860456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 9298113863140357341214) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123159866687700) (lf 1135030259721961536) (lf 123159866687700) (lf 123159866687700)) (node (lf 8523800631) (lf 135249057988616) (lf 8523800631) (lf 8523800631))) (node (node (lf 954848892909928580) (lf 123158389325902) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558540946620442) (lf 1080987063388209192) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587295) (lf 9298239994716249522262) (lf 17114587295) (lf 17114587295)) (node (lf 1024097) (lf 1062930883168043028) (lf 1024097) (lf 1024097))) (node (node (lf 1843359) (lf 8264925057125391384604) (lf 1843359) (lf 1843359)) (node (lf 12027736550504854519879) (lf 900815587818078254) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15503777959) (lf 738675561106538518) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 972868784883105830) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 7379481342685233922078) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269854716052) (lf 918834384776822838) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129856946281) (lf 1108004263508508699) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13758603405) (lf 95668450885678) (lf 13758603405) (lf 13758603405)) (node (lf 134702591025301) (lf 954857684640038952) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827027) (lf 9371909869724328706120) (lf 1827027) (lf 1827027)) (node (lf 974965) (lf 12349177868) (lf 974965) (lf 974965))) (node (node (lf 118208171532435) (lf 1080987066810892384) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 7379517379178834346028) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 747682759421771784) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 828752501456273430) (lf 3350935) (lf 3350935))) (node (node (lf 125906229436549) (lf 7822239228152575868956) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899528713) (lf 954858784151945262) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 137999715532836) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 1507376) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543626759) (lf 810737553593761820) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971407) (lf 7527091324072197799966) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441649815) (lf 9372080996614564446262) (lf 119311441649815) (lf 119311441649815)) (node (lf 1990771) (lf 828752500516749320) (lf 1990771) (lf 1990771))) (node (node (lf 96217938911371) (lf 1008906383028650038) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107957927) (lf 1135006070465789992) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369941) (lf 9298122895628379537484) (lf 8389369941) (lf 8389369941)) (node (lf 2089211) (lf 90169483231246) (lf 2089211) (lf 2089211))) (node (node (lf 153937533648916) (lf 7379409283991684235292) (lf 153937533648916) (lf 153937533648916)) (node (lf 16980091053) (lf 7896107278036934131756) (lf 16980091053) (lf 16980091053)) (node (lf 860261) (lf 747682759690207244) (lf 860261) (lf 860261)) (node (lf 3211535) (lf 118757322850326) (lf 3211535) (lf 3211535))) (node (node (lf 127005338427527) (lf 8265042150715703230492) (lf 127005338427527) (lf 127005338427527)) (node (lf 15772262603) (lf 8855256909476329340980) (lf 15772262603) (lf 15772262603)) (node (lf 110016824881924623227781164) (lf 891803996086911014) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3293511) (lf 1098997064119550000) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7305658333200028598407) (lf 1008895937332641822) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416605737) (lf 8265042151815214858270) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288983) (lf 116553870327872) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576213) (lf 1062924286098276360) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946329107) (lf 138551552344128) (lf 1946329107) (lf 1946329107)) (node (lf 9076626847213796245654) (lf 1135017065582231592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 1135030259721961550) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678942) (lf 135249460641806) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 85837127663780156267462668) (lf 6641602571436743295004) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 9371900847131911159852) (lf 12819226783) (lf 12819226783)) (node (lf 7047274567) (lf 16845488142) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 1098968476816900132) (lf 3490079) (lf 3490079))) (node (node (lf 1400875) (lf 8265096193911231774748) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 8265060178308352278580) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368016167116) (lf 138004279394352) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3424599) (lf 1108004267937939544) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 134156257230956) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 1144001175226744862) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973385237) (lf 954863182198341686) (lf 5973385237) (lf 5973385237)) (node (lf 140203907735783) (lf 15570526312) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 42334217674763) (lf 810742501865848876) (lf 42334217674763) (lf 42334217674763)) (node (lf 11363464594523139899412) (lf 9298122870339612098590) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 778333) (lf 1144052852273938496) (lf 778333) (lf 778333)) (node (lf 113039213249465437307715638) (lf 78074720927756) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1237015) (lf 1008922875703066708) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 1144046255204073512) (lf 1548443) (lf 1548443)) (node (lf 15101321433) (lf 9372026976508780085344) (lf 15101321433) (lf 15101321433)) (node (lf 8389402689) (lf 972878684514615316) (lf 8389402689) (lf 8389402689))) (node (node (lf 319523) (lf 810733699129049116) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 963865983540789294) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161833) (lf 891797948437413910) (lf 7584161833) (lf 7584161833)) (node (lf 3211569) (lf 1044936279760633894) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349391) (lf 8264925058224903012382) (lf 26941189349391) (lf 26941189349391)) (node (lf 65426915254295) (lf 9298077847537477845046) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584210993) (lf 828739306377019400) (lf 7584210993) (lf 7584210993))) (node (node (lf 112711552835717) (lf 1008913530592428078) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 1144008871808172072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728715) (lf 9372026963314640552008) (lf 1728715) (lf 1728715)) (node (lf 974937) (lf 118756651761676) (lf 974937) (lf 974937))) (node (node (lf 118209782210711) (lf 1144037461594194016) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 8855256905078282829868) (lf 4362575901) (lf 4362575901)) (node (lf 1892547) (lf 10402988040) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 91269531746326) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682161262724) (lf 900805692213428252) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028745) (lf 8265096203806836424750) (lf 7047028745) (lf 7047028745)) (node (lf 15906726059) (lf 11007123492) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 130854232637488) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764917767) (lf 954852741669879836) (lf 4764917767) (lf 4764917767)) (node (lf 855780147877691534) (lf 9371765731446508404766) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116066455) (lf 963880277192015936) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 9002749773083725561864) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171597) (lf 112163272884288) (lf 1171597) (lf 1171597)) (node (lf 105015777091735) (lf 109955995140136) (lf 105015777091735) (lf 105015777091735)) (node (lf 8389369885) (lf 9371954907919625748556) (lf 8389369885) (lf 8389369885)) (node (lf 8389566573) (lf 9529851918) (lf 8389566573) (lf 8389566573))) (node (node (lf 237595) (lf 9297870667660967264284) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 7822338316140471222316) (lf 4362592303) (lf 4362592303)) (node (lf 958565) (lf 10403020812) (lf 958565) (lf 958565)) (node (lf 3424537) (lf 135249997512726) (lf 3424537) (lf 3424537))) (node (node (lf 1035927981061849222) (lf 918820091125661724) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 954862082686713908) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 1044926383417786406) (lf 139104127639757) (lf 139104127639757)) (node (lf 3490125) (lf 972886383511928902) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740205152082650513412) (lf 1144021518340046878) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11216124826914795126824) (lf 918821190637289502) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6510288981) (lf 138546787237952) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461493) (lf 972878683709308936) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704491029) (lf 1008916280780783688) (lf 5704491029) (lf 5704491029)) (node (lf 12416630964) (lf 1135019264605519912) (lf 12416630964) (lf 12416630964)) (node (lf 6510338079) (lf 8265105231896812109908) (lf 6510338079) (lf 6510338079)) (node (lf 9408965512754617893054) (lf 6124994653782087483412) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302559) (lf 7527046286976412385308) (lf 1302559) (lf 1302559)) (node (lf 4362575921) (lf 9298167914032467279916) (lf 4362575921) (lf 4362575921)) (node (lf 7986798663) (lf 698140415546802196) (lf 7986798663) (lf 7986798663)) (node (lf 3227941) (lf 1062950678135930916) (lf 3227941) (lf 3227941))) (node (node (lf 15772000427) (lf 8265105201110486532124) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 1080962874132250676) (lf 1728595) (lf 1728595)) (node (lf 9298226494919463764140) (lf 108864000450630) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3440987) (lf 127556637229126) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90119) (lf 3375457) (lf 8560262136579375169606) (lf 90119)) (node (lf 26941055131685) (lf 9371954881531346681884) (lf 26941055131685) (lf 26941055131685)) (node (lf 16309199059) (lf 9298113875234985246772) (lf 16309199059) (lf 16309199059)) (node (lf 62129856700463) (lf 118759605100632) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5033271307) (lf 13086752808) (lf 5033271307) (lf 5033271307)) (node (lf 7717969971) (lf 9371864810638310735902) (lf 7717969971) (lf 7717969971)) (node (lf 6510288969) (lf 1135023662652096576) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513849524) (lf 7969885227341442498568) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117108525670547) (lf 1008918477656555596) (lf 117108525670547) (lf 117108525670547)) (node (lf 516157) (lf 963886874261880872) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 9371954912317672259668) (lf 6375989279) (lf 6375989279)) (node (lf 1040497) (lf 90169885884436) (lf 1040497) (lf 1040497))) (node (node (lf 10551960982613777399822) (lf 8855211860285916020764) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5704884297) (lf 8264952088618760306734) (lf 5704884297) (lf 5704884297)) (node (lf 15638257863) (lf 101165472841748) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 129753378816036) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 7822194193255813709854) (lf 103915460010125) (lf 103915460010125)) (node (lf 134705007239381) (lf 1144014369366474806) (lf 134705007239381) (lf 134705007239381)) (node (lf 1144046262788374758) (lf 15973179502) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10537246859) (lf 1008900885470511148) (lf 10537246859) (lf 10537246859)) (node (lf 101716973740181) (lf 9298239963929923944478) (lf 101716973740181) (lf 101716973740181)) (node (lf 680011) (lf 1144024264971239496) (lf 680011) (lf 680011)) (node (lf 140204310323383) (lf 90169349013516) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3691241495) (lf 1135023667417153620) (lf 3691241495) (lf 3691241495)) (node (lf 2056383) (lf 9297942734051098345516) (lf 2056383) (lf 2056383)) (node (lf 876647) (lf 108862054031430) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 127553281785876) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 8264952078723155656732) (lf 1351717) (lf 1351717)) (node (lf 963880284776317062) (lf 7822320302841473335342) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132506789388489) (lf 1044920335768289302) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424565) (lf 118758396592166) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 810734799580200990) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215052822) (lf 8855392018564662329398) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13577312605488510992432) (lf 7305577260705321746440) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961448981879698046982) (lf 107214463828020) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1499191) (lf 963865983540641832) (lf 1499191) (lf 1499191)) (node (lf 9224371956932425629850) (lf 1144026463994495052) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 860249) (lf 8707836057283482812428) (lf 860249) (lf 860249))) (node (node (lf 963870385950048390) (lf 1144046259834699888) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094009373) (lf 963864884029161516) (lf 4094009373) (lf 4094009373)) (node (lf 1990851) (lf 1071941932593037320) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 891813891356016662) (lf 3326217) (lf 3326217))) (node (node (lf 56628540203047) (lf 1008892084880932892) (lf 56628540203047) (lf 56628540203047)) (node (lf 127557845983430) (lf 8855401021365870575662) (lf 127557845983430) (lf 127557845983430)) (node (lf 68726792478765) (lf 1062939682415673380) (lf 68726792478765) (lf 68726792478765)) (node (lf 3195205) (lf 15570108464) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 1135014318951071772) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 963857187447767070) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061472918) (lf 112155421147200) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 8707610875103090622472) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 117658683621440) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 131948912050216) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832804045) (lf 1135023662652096590) (lf 14832804045) (lf 14832804045)) (node (lf 1139548161054572732) (lf 1098979473678565390) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1269907) (lf 85766202261532) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 9371864818334892130348) (lf 8523341879) (lf 8523341879)) (node (lf 15638241445) (lf 1107970729880502284) (lf 15638241445) (lf 15638241445)) (node (lf 3473693) (lf 91270471270436) (lf 3473693) (lf 3473693))) (node (node (lf 26940786663433) (lf 9298077833243826683932) (lf 26940786663433) (lf 26940786663433)) (node (lf 129757137707210) (lf 1144013269854847028) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104396091597) (lf 12349300784) (lf 139104396091597) (lf 139104396091597)) (node (lf 3375445) (lf 15839199340) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 134154915053656) (lf 1204357)) (node (lf 59926672416805) (lf 774706000279437342) (lf 59926672416805) (lf 59926672416805)) (node (lf 16309182611) (lf 9298167918430513791028) (lf 16309182611) (lf 16309182611)) (node (lf 69826438094895) (lf 13288824902) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13624254603) (lf 123156241842216) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 1144001175227056158) (lf 12282388627) (lf 12282388627)) (node (lf 119311441764553) (lf 1135024762163740736) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986896983) (lf 129751499767816) (lf 7986896983) (lf 7986896983))) (node (node (lf 117110136348821) (lf 1135019269370642508) (lf 117110136348821) (lf 117110136348821)) (node (lf 516139) (lf 1008923970718318632) (lf 516139) (lf 516139)) (node (lf 15101321375) (lf 8855446079352376918102) (lf 15101321375) (lf 15101321375)) (node (lf 8523751489) (lf 101165002260500) (lf 8523751489) (lf 8523751489))) (node (node (lf 8191210140077751713934) (lf 7379481341585722294300) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 7896026214343152943150) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 16845537300) (lf 16040911015) (lf 16040911015)) (node (lf 3457325) (lf 8707836070477622345764) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3506547) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674276) (lf 9371720695450234617886) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834406036) (lf 8855337975369133785142) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788341934) (lf 16510050422) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11610988677) (lf 1135014320024813612) (lf 11610988677) (lf 11610988677)) (node (lf 103916265447573) (lf 94562295316520) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810635) (lf 9371900862525073948744) (lf 1810635) (lf 1810635)) (node (lf 1144050111280234678) (lf 9395634188) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 30238650327059) (lf 1135024764781297750) (lf 30238650327059) (lf 30238650327059)) (node (lf 1400987) (lf 8264952087519248678956) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 1130485978969063432) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 135249863294996) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414894044026257412) (lf 7379517370382741323804) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 9298059828740921819182) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 747687708499165220) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424567) (lf 135251071254566) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943849737030778894) (lf 9371756724247253647390) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610110881991) (lf 9298167919530025418806) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175186156) (lf 82472499068936) (lf 16175186156) (lf 16175186156))) (node (node (lf 10671480967) (lf 1135006073083625524) (lf 10671480967) (lf 10671480967)) (node (lf 11437512784544503578646) (lf 1144009971319816232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8389402717) (lf 9371900864724097204300) (lf 8389402717) (lf 8389402717)) (node (lf 1007731) (lf 81373390077966) (lf 1007731) (lf 1007731))) (node (node (lf 5972877321) (lf 6346391615862070296604) (lf 5972877321) (lf 5972877321)) (node (lf 12685058205) (lf 1144008871808335916) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 698139315498287116) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 1098979474215436310) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120685952352403462) (lf 7527172387765978988572) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127557845983368) (lf 9371954891426951331886) (lf 127557845983368) (lf 127557845983368)) (node (lf 68726792429613) (lf 91269867372582) (lf 68726792429613) (lf 68726792429613)) (node (lf 3162439) (lf 16509747248) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 86865713848350) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622121) (lf 1144001175226941470) (lf 35737416622121) (lf 35737416622121)) (node (lf 5973401685) (lf 1080976068271767616) (lf 5973401685) (lf 5973401685)) (node (lf 8389566517) (lf 9127198728) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161207443) (lf 131952334995520) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 109956397858856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832738461) (lf 1135024762163740750) (lf 14832738461) (lf 14832738461)) (node (lf 8523800687) (lf 129751902421006) (lf 8523800687) (lf 8523800687))) (node (node (lf 10478164980977407000588) (lf 1080949679992406044) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292335) (lf 8265096202707324796972) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 85221681004558) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 11006246948) (lf 3408159) (lf 3408159))) (node (node (lf 57727649128485) (lf 1134992876326469660) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062970472097464460) (lf 9371846808334429126708) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590573) (lf 2056240) (lf 139104127590573) (lf 139104127590573)) (node (lf 3539285) (lf 1044953873154637912) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 134155988795496) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 918821190502776862) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7852433491) (lf 900819985864589366) (lf 7852433491) (lf 7852433491)) (node (lf 110621361578709332299202606) (lf 1107994370387132486) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1155085) (lf 138551552344104) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 9371900839435329765406) (lf 1482805) (lf 1482805)) (node (lf 119311374647496) (lf 1144037459110920256) (lf 119311374647496) (lf 119311374647496)) (node (lf 7986667575) (lf 8560262102494514708488) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087519248530) (lf 131954482479182) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564861) (lf 1135030259721961512) (lf 1564861) (lf 1564861)) (node (lf 1144037465621446814) (lf 9372026971011221946454) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1024065) (lf 1098959680723877908) (lf 1024065) (lf 1024065))) (node (node (lf 1843357) (lf 8855220867485170778140) (lf 1843357) (lf 1843357)) (node (lf 12027736546106405347334) (lf 918829986595995694) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870068535266164902) (lf 747682760361295894) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 1044926379994775590) (lf 3506479) (lf 3506479)))) (node (node (node (lf 106501) (lf 3449251) (lf 106501) (lf 106501)) (node (lf 1062952877763625100) (lf 7527055295275178770462) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761367) (lf 7896125297933001785398) (lf 1761367) (lf 1761367)) (node (lf 62129856946225) (lf 1071984265065775208) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13758734477) (lf 107214061174830) (lf 13758734477) (lf 13758734477)) (node (lf 103915996881045) (lf 1008900880973791272) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827019) (lf 9298167929425630068808) (lf 1827019) (lf 1827019)) (node (lf 7986913385) (lf 1062950676525318156) (lf 7986913385) (lf 7986913385))) (node (node (lf 118209782145171) (lf 1080987068958376032) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 7527091331768779194412) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 1130494775062216712) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 90170020102166) (lf 3449251) (lf 3449251))) (node (node (lf 810742502000967812) (lf 8264961085922410414108) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259986953) (lf 963865983540903982) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 101166076878884) (lf 7449976939) (lf 7449976939)) (node (lf 3440955) (lf 118759604551728) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617368583) (lf 89620667170844) (lf 2617368583) (lf 2617368583)) (node (lf 131404458746023) (lf 8264961087021922041886) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804250415255) (lf 918844280247222336) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913395) (lf 7305649318299359805448) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911367) (lf 1008913531129298998) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107957911) (lf 900819985864507432) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820701) (lf 9371909871923351961676) (lf 6241820701) (lf 6241820701)) (node (lf 2056435) (lf 828753600431046670) (lf 2056435) (lf 2056435))) (node (node (lf 153937533648904) (lf 7822131141761518780444) (lf 153937533648904) (lf 153937533648904)) (node (lf 16980091037) (lf 8855337969871575646252) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 85221546786828) (lf 7047258149) (lf 7047258149)) (node (lf 3244303) (lf 127553416003606) (lf 3244303) (lf 3244303))) (node (node (lf 819750800901554310) (lf 8855337961075482624028) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980235) (lf 900818886352961588) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091627) (lf 11141341222) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342663) (lf 1071984262045827120) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 1008913529518686238) (lf 1122313) (lf 1122313)) (node (lf 62125695672361) (lf 8855337962174994251806) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973401673) (lf 117653516173376) (lf 5973401673) (lf 5973401673)) (node (lf 139104664576181) (lf 1098953083654111240) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46731190509587) (lf 139648916504640) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 1144024264971190312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338135) (lf 1144037459110920270) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443678910) (lf 8781623034677966864398) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10537312397) (lf 6715389547731715719196) (lf 10537312397) (lf 10537312397)) (node (lf 17114325167) (lf 8265105209906579554348) (lf 17114325167) (lf 17114325167)) (node (lf 7047274535) (lf 972862741193359374) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 12349374500) (lf 3522847) (lf 3522847))) (node (node (lf 3154485291) (lf 8855392004271011168284) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879339946054) (lf 9371864822732938641460) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9298240007368016167084) (lf 129752774836272) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3539287) (lf 1108013064030961768) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 135255768875116) (lf 1335435)) (node (lf 90673421238059478307602444) (lf 6420241643651337650206) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7852433429) (lf 963870381587300406) (lf 7852433429) (lf 7852433429)) (node (lf 132507192058031) (lf 16846225512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 24740957888517) (lf 94568939257900) (lf 24740957888517) (lf 24740957888517)) (node (lf 11363716799950764785700) (lf 9371909846634584522782) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 761939) (lf 7822338331533634011208) (lf 761939) (lf 761939)) (node (lf 140204310421719) (lf 81373255860236) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 2080563219) (lf 1008922877850550356) (lf 2080563219) (lf 2080563219)) (node (lf 2056381) (lf 1144052852273938472) (lf 2056381) (lf 2056381)) (node (lf 15101305049) (lf 9372081019704308629600) (lf 15101305049) (lf 15101305049)) (node (lf 925793) (lf 1062950677062189076) (lf 925793) (lf 925793))) (node (node (lf 1351843) (lf 7379508363183486566428) (lf 1351843) (lf 1351843)) (node (lf 118210990497927) (lf 1008901980485582894) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129453998121) (lf 10403102742) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244337) (lf 1062950678270148646) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 26941189316623) (lf 8855220868584682405918) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426780905495) (lf 954863182198456374) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584194665) (lf 76974940848136) (lf 7584194665) (lf 7584194665))) (node (node (lf 7527046286980775231620) (lf 1135002774548742190) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424759956) (lf 819750793317302312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056403) (lf 9372081006510169096264) (lf 2056403) (lf 2056403)) (node (lf 7986815065) (lf 127552744914956) (lf 7986815065) (lf 7986815065))) (node (node (lf 118209782145159) (lf 1144037463741677664) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389140541) (lf 900814488306450476) (lf 8389140541) (lf 8389140541)) (node (lf 1892515) (lf 16845438984) (lf 1892515) (lf 1892515)) (node (lf 3383707) (lf 101165136478230) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113556504708) (lf 918820090991345692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668906183) (lf 8855392014166615818286) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943819) (lf 16845668388) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 134152767569968) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 1008895937198424092) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 900806791725056030) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571270) (lf 1008916274136809536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662515) (lf 747672308155727880) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171593) (lf 10939383872) (lf 1171593) (lf 1171593)) (node (lf 135802505339063) (lf 112155286831144) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305045) (lf 9298239989218691383372) (lf 15101305045) (lf 15101305045)) (node (lf 114852565098911132447113276) (lf 972855590743572494) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 253979) (lf 9371657643955939688476) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 7896125292435443646508) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 16845471756) (lf 7852564517) (lf 7852564517)) (node (lf 3473689) (lf 8707836062781040951318) (lf 3473689) (lf 3473689))) (node (node (lf 8486322024707295297670) (lf 7822338307344378200092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241755149) (lf 963869282075672628) (lf 6241755149) (lf 6241755149)) (node (lf 139104127639725) (lf 1130531060959739942) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539277) (lf 1071965575314260038) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13490004103) (lf 94568939094056) (lf 13490004103) (lf 13490004103)) (node (lf 11216124835161333678124) (lf 7822338308443889827870) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510288981) (lf 139646433083456) (lf 6510288981) (lf 6510288981)) (node (lf 139104664330421) (lf 1044936277747367944) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5704687637) (lf 1080973874818842696) (lf 5704687637) (lf 5704687637)) (node (lf 12416630964) (lf 1144026463994478632) (lf 12416630964) (lf 12416630964)) (node (lf 6376054863) (lf 8855401042256591503444) (lf 6376054863) (lf 6376054863)) (node (lf 1040509) (lf 828744804740546580) (lf 1040509) (lf 1040509))) (node (node (lf 34636696838159) (lf 774704903049543708) (lf 34636696838159) (lf 34636696838159)) (node (lf 1441187619047702576) (lf 9371954890327439704108) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986798631) (lf 738675560972320788) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 1071957877390688292) (lf 3309861) (lf 3309861))) (node (node (lf 11745452171) (lf 8855401011470265925660) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 1144013269854961716) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007367613317292) (lf 1507355) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3473755) (lf 129755660517446) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3408225) (lf 127557845188696) (lf 9518673074317735018500)) (node (lf 24741897609229) (lf 9298239962830412316700) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 8265105214304626065460) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324303) (lf 127555697860712) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 80396297311661228071944203) (lf 112161125400616) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12282405043) (lf 1008893184392675358) (lf 12282405043) (lf 12282405043)) (node (lf 794713) (lf 1144030862041055296) (lf 794713) (lf 794713)) (node (lf 1103514964915290292) (lf 8560181037701221892104) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136283283) (lf 1008918479804039244) (lf 117110136283283) (lf 117110136283283)) (node (lf 499763) (lf 1008922871206674472) (lf 499763) (lf 499763)) (node (lf 8523603999) (lf 9298239993616737894484) (lf 8523603999) (lf 8523603999)) (node (lf 1040481) (lf 828753600833699860) (lf 1040481) (lf 1040481))) (node (node (lf 86441664369572064459407374) (lf 9297933718055750565916) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1459221259950292996) (lf 819750793988456494) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 15638257831) (lf 101165002874900) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 130852890460196) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 8264916051025648255006) (lf 130304812884133) (lf 130304812884133)) (node (lf 134704738771093) (lf 900819986267308086) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372026984762366017710) (lf 16846274670) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11610988683) (lf 1008913530458210348) (lf 11610988683) (lf 11610988683)) (node (lf 99517816152213) (lf 9372026940224896368670) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608356753915930) (lf 8265096218100487585864) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310192311) (lf 7969732107153134878732) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5838725143) (lf 1144030864524427348) (lf 5838725143) (lf 5838725143)) (node (lf 1466539) (lf 810742495222071340) (lf 1466539) (lf 1466539)) (node (lf 843811) (lf 118757658681432) (lf 843811) (lf 843811)) (node (lf 3187075) (lf 129752305074196) (lf 3187075) (lf 3187075))) (node (node (lf 29140078370853) (lf 8855247889082935050268) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035937878814244998) (lf 7896107279136445759534) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080992019110461640) (lf 1071941933532561430) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506485) (lf 127554489745446) (lf 3506485) (lf 3506485)))) (node (node (node (lf 738671712145571973) (lf 3359103) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 91276186993368266130636814) (lf 7822230222052832739358) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311441748167) (lf 8265105215404137693238) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107241) (lf 81372987424776) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961593105863866925062) (lf 954862087988478004) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 30239992635415) (lf 1008901980485435432) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 7896161338824648720460) (lf 1810525) (lf 1810525)) (node (lf 1693418338862825560) (lf 9076842996352382992396) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 963870386419851398) (lf 1144052854756982908) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107757) (lf 1008900880973955116) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 1130534357481406472) (lf 1990819) (lf 1990819)) (node (lf 3457291) (lf 12349259798) (lf 3457291) (lf 3457291))) (node (node (lf 88858040197222780681601030) (lf 1080949679992602652) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118760746303624) (lf 9371909855430677545006) (lf 118760746303624) (lf 118760746303624)) (node (lf 68727060930637) (lf 1071946881670430756) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227973) (lf 15838576688) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134610055) (lf 1144003926019784732) (lf 10134610055) (lf 10134610055)) (node (lf 26941189365801) (lf 1008893184392560670) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798001593970114710) (lf 954875276826345536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852679253) (lf 9002758780282980319240) (lf 7852679253) (lf 7852679253))) (node (node (lf 10134659219) (lf 117660831105088) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418967) (lf 138546787123240) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980353237) (lf 1144030862041055310) (lf 16980353237) (lf 16980353237)) (node (lf 1139548160517701820) (lf 108861181181966) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1269899) (lf 900805692213231644) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 954857684640317484) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 698140415144149006) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 8707610890496253411364) (lf 3490077) (lf 3490077))) (node (node (lf 57727649128487) (lf 9371864809538799108124) (lf 57727649128487) (lf 57727649128487)) (node (lf 120960038027404) (lf 7527172400960118521908) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104396091565) (lf 12349038640) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391829) (lf 15973417070) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 135254426697816) (lf 1335429)) (node (lf 59926672416781) (lf 783713199668396062) (lf 59926672416781) (lf 59926672416781)) (node (lf 8929188018558074372242) (lf 9371954894725486215220) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110621361578709332567834702) (lf 16845946950) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 11476787339) (lf 123158389325864) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 8265096195010743402526) (lf 16308953267) (lf 16308953267)) (node (lf 123709622509769) (lf 1144031961552699456) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986896951) (lf 130851011411976) (lf 7986896951) (lf 7986896951))) (node (node (lf 117110136283269) (lf 1144026468625399884) (lf 117110136283269) (lf 117110136283269)) (node (lf 417835) (lf 1080981565829988392) (lf 417835) (lf 417835)) (node (lf 17114587351) (lf 9298167937122211463254) (lf 17114587351) (lf 17114587351)) (node (lf 8523620417) (lf 9932505108) (lf 8523620417) (lf 8523620417))) (node (node (lf 1302685) (lf 783712102304301084) (lf 1302685) (lf 1302685)) (node (lf 47834058006599) (lf 8264961095818015064110) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 1071941933398343700) (lf 16577781959) (lf 16577781959)) (node (lf 3506477) (lf 101166210220070) (lf 3506477) (lf 3506477)))) (node (node (node (lf 73733) (lf 3252619) (lf 73733) (lf 73733)) (node (lf 1062944631225090188) (lf 6715398556030482104350) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098997070630109332) (lf 9298059833138968330294) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1144045712696983726) (lf 16846340214) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13758472325) (lf 1144008874291871788) (lf 13758472325) (lf 13758472325)) (node (lf 101716973625493) (lf 900814488306286632) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056413) (lf 8855401035659521736776) (lf 2056413) (lf 2056413)) (node (lf 1112522164304265398) (lf 972854491231944716) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47832447049751) (lf 1144031964036055126) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 9371756731943835041836) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 738675560167014408) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 9002983966861419020308) (lf 3293443) (lf 3293443))) (node (node (lf 99517413499013) (lf 7527091322972686172188) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973286983) (lf 9371846805035894243374) (lf 5973286983) (lf 5973286983)) (node (lf 131957033582792) (lf 1130494776941264932) (lf 131957033582792) (lf 131957033582792)) (node (lf 3506487) (lf 8707836071577133973542) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617319431) (lf 89620666974236) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 819741997895434270) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110881943) (lf 9371954895824997842998) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175186152) (lf 8707538817509052563464) (lf 16175186152) (lf 16175186152))) (node (node (lf 11745222791) (lf 1144013272338382900) (lf 11745222791) (lf 11745222791)) (node (lf 11437512780695877238806) (lf 954862082686615592) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321693) (lf 8265105227498765598796) (lf 6510321693) (lf 6510321693)) (node (lf 1007723) (lf 828744804337893390) (lf 1007723) (lf 1007723))) (node (node (lf 5972860937) (lf 6641539521041959993372) (lf 5972860937) (lf 5972860937)) (node (lf 16980091061) (lf 7527172396562072010796) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 698140415009931276) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 1107986673470193686) (lf 3293453) (lf 3293453))) (node (node (lf 100617059360903) (lf 7822320292945868685340) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 9372080992216517935150) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 137999849750566) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211591) (lf 1062968266563715120) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 89620801388574) (lf 13355901063) (lf 13355901063)) (node (lf 62125695688745) (lf 900806792127774750) (lf 62125695688745) (lf 62125695688745)) (node (lf 5973401685) (lf 1135019264605519936) (lf 5973401685) (lf 5973401685)) (node (lf 7852564533) (lf 972852292208689160) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 131954482479168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 963880277192015912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353181) (lf 1144031961552699470) (lf 16980353181) (lf 16980353181)) (node (lf 115457101795695841518534718) (lf 130851414065166) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478164998020038606868) (lf 1134992876326158364) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292319) (lf 8855392013067104190508) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 891797947900542990) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 972867685371478052) (lf 3440927) (lf 3440927))) (node (node (lf 57727112224777) (lf 1144000075715428380) (lf 57727112224777) (lf 57727112224777)) (node (lf 129757137707148) (lf 7822338320538517733428) (lf 129757137707148) (lf 129757137707148)) (node (lf 130307497500845) (lf 118757658394672) (lf 130307497500845) (lf 130307497500845)) (node (lf 3359063) (lf 1062968271664152664) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 135255500439656) (lf 1335431)) (node (lf 90673421184014633310388236) (lf 1008893184392364062) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5704933397) (lf 918834384642506806) (lf 5704933397) (lf 5704933397)) (node (lf 140203907735787) (lf 14496784472) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 24740957888523) (lf 139648916504616) (lf 24740957888523) (lf 24740957888523)) (node (lf 29140480991253) (lf 8265105202209998159902) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159866687688) (lf 1135039055815114816) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975260759) (lf 8707836055084459556872) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 954862087049461892) (lf 138551552344142) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548467) (lf 1144037459110920232) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 9372081014206750490710) (lf 1843297) (lf 1843297)) (node (lf 8389533793) (lf 891813891221798932) (lf 8389533793) (lf 8389533793))) (node (node (lf 15033680028) (lf 9297942725255005323292) (lf 15033680028) (lf 15033680028)) (node (lf 12027736550504451858438) (lf 95662746632238) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1908841) (lf 85222217875478) (lf 1908841) (lf 1908841)) (node (lf 3522863) (lf 1098969576328527910) (lf 3522863) (lf 3522863)))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 783713201815928862) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 8265060179407863906358) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584211049) (lf 1108013062084804712) (lf 7584211049) (lf 7584211049))) (node (node (lf 95118293049477) (lf 954870335063883822) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322458773) (lf 1080958476085461032) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056415) (lf 9371954905720602493000) (lf 2056415) (lf 2056415)) (node (lf 7986913369) (lf 108861046964236) (lf 7986913369) (lf 7986913369))) (node (node (lf 100615985488007) (lf 1135030262339436640) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575925) (lf 819749695416352812) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 85221278351368) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 828753600967917590) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682631049378) (lf 8855256896282189807644) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7047159881) (lf 1080959575597367342) (lf 7047159881) (lf 7047159881)) (node (lf 16040960235) (lf 891802896575283236) (lf 16040960235) (lf 16040960235)) (node (lf 3506491) (lf 127555697705008) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764852231) (lf 107212853215260) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 8855256897381701435422) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164759) (lf 109956397858880) (lf 135804116164759) (lf 135804116164759)) (node (lf 111830139851395719213236274) (lf 90169080578056) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 783713206178758790) (lf 109955995140131) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669491) (lf 963870381587218472) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369933) (lf 8855446073854818779212) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 91268994875406) (lf 2056427) (lf 2056427))) (node (node (lf 153937533632520) (lf 8264852999531353325596) (lf 153937533632520) (lf 153937533632520)) (node (lf 1564735) (lf 9371846803936382615596) (lf 1564735) (lf 1564735)) (node (lf 893029) (lf 101165472776204) (lf 893029) (lf 893029)) (node (lf 3375385) (lf 129752439291926) (lf 3375385) (lf 3375385))) (node (node (lf 1035927981531652258) (lf 9298059818845317169180) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15772246155) (lf 918833285130879028) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873101) (lf 16845684774) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391821) (lf 1099008059235991600) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2751537159) (lf 1134996726899245086) (lf 2751537159) (lf 2751537159)) (node (lf 62126769446957) (lf 9298059819944828796958) (lf 62126769446957) (lf 62126769446957)) (node (lf 729175) (lf 123151745400896) (lf 729175) (lf 729175)) (node (lf 134706483601589) (lf 891813890416492552) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1946329093) (lf 139651063988288) (lf 1946329093) (lf 1946329093)) (node (lf 9076653868811560468630) (lf 112155421147176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338127) (lf 1135039055815114830) (lf 6510338127) (lf 6510338127)) (node (lf 1148555360443547838) (lf 9002983963562884136974) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12684861589) (lf 774704902110019612) (lf 12684861589) (lf 12684861589)) (node (lf 17114325151) (lf 9371909854331165917228) (lf 17114325151) (lf 17114325151)) (node (lf 7449927751) (lf 1071941932995690510) (lf 7449927751) (lf 7449927751)) (node (lf 3178789) (lf 972878685588357156) (lf 3178789) (lf 3178789))) (node (node (lf 11745468587) (lf 9298113862040845713436) (lf 11745468587) (lf 11745468587)) (node (lf 12322848423038629232654) (lf 954862082686828596) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8855504637150434525356) (lf 130852286480432) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3359067) (lf 1099009163311087726) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597579) (lf 3195245) (lf 135255903092846) (lf 1597579)) (node (lf 95119232770189) (lf 774706001621647390) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 1008906378532094006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735727) (lf 15838961772) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 42334217805837) (lf 107213926957100) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716799950764785684) (lf 8855446048566051340318) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1007709) (lf 9371864833728054919240) (lf 1007709) (lf 1007709)) (node (lf 140204310421687) (lf 82472767504396) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3691175955) (lf 1080980469741125716) (lf 3691175955) (lf 3691175955)) (node (lf 1564851) (lf 783720897457799212) (lf 1564851) (lf 1564851)) (node (lf 123709958095064) (lf 9372081028500401651824) (lf 123709958095064) (lf 123709958095064)) (node (lf 925761) (lf 1098979474081218580) (lf 925761) (lf 925761))) (node (node (lf 1368227) (lf 7527082315773431414812) (lf 1368227) (lf 1368227)) (node (lf 127007083520135) (lf 1080959575597252654) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047028777) (lf 16845553686) (lf 7047028777) (lf 7047028777)) (node (lf 3326257) (lf 1071957877524906022) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060967) (lf 9297942726354516951070) (lf 61026184060967) (lf 61026184060967)) (node (lf 103366625961301253300994070) (lf 1008906378532208694) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129722695729) (lf 78074452492296) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171471) (lf 1135014320159031342) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 95661806960680) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728667) (lf 954875276826361932) (lf 1728667) (lf 1728667)) (node (lf 958569) (lf 129751768203276) (lf 958569) (lf 958569))) (node (node (lf 819742003734659206) (lf 1135039058432458864) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074925) (lf 918828887084367916) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 1130522262853320712) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 10066722838) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 85767141982236) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 9298113871936450363438) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 972867689868099620) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 135252279214128) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 1008913529384468508) (lf 9597689991) (lf 9597689991)) (node (lf 1071952929991475342) (lf 918821190502973470) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8191327264458147414166) (lf 1080973869248479296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880275) (lf 828753600028393480) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155209) (lf 13086867520) (lf 1155209) (lf 1155209)) (node (lf 101717107859607) (lf 116553870213160) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 9372026965513663807564) (lf 15101305037) (lf 15101305037)) (node (lf 139104664527037) (lf 12349194254) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 221195) (lf 774704900767809564) (lf 221195) (lf 221195)) (node (lf 8523358271) (lf 8265060173910305767468) (lf 8523358271) (lf 8523358271)) (node (lf 827429) (lf 1044920335097200652) (lf 827429) (lf 827429)) (node (lf 3375389) (lf 9002983967960930648086) (lf 3375389) (lf 3375389))) (node (node (lf 26940786663461) (lf 7896125283639350624284) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315496973) (lf 1008905279020466228) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091621) (lf 1071947981182058534) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359055) (lf 1107994372333289542) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13490004101) (lf 107213926793256) (lf 13490004101) (lf 13490004101)) (node (lf 11216124835161333661736) (lf 7896125284738862252062) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5973385289) (lf 963886874261880896) (lf 5973385289) (lf 5973385289)) (node (lf 134705544077493) (lf 1062950676256882696) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190509573) (lf 1135017070347386952) (lf 46731190509573) (lf 46731190509573)) (node (lf 12416630964) (lf 116553870327848) (lf 12416630964) (lf 12416630964)) (node (lf 8523604055) (lf 9371909876321398472788) (lf 8523604055) (lf 8523604055)) (node (lf 8523849841) (lf 82473304375316) (lf 8523849841) (lf 8523849841))) (node (node (lf 10551816850382935736334) (lf 7822194192156302082076) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1630403) (lf 9372080991117006307372) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 747682760227078164) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 108862657576996) (lf 3326245) (lf 3326245))) (node (node (lf 15772016811) (lf 9371909845535072895004) (lf 15772016811) (lf 15772016811)) (node (lf 7718215763) (lf 7896161325630509187124) (lf 7718215763) (lf 7718215763)) (node (lf 1957999) (lf 1507483) (lf 1957999) (lf 1957999)) (node (lf 3490139) (lf 130855172161606) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 1106053) (lf 3440993) (lf 129756868477016) (lf 1106053)) (node (lf 59926403964941) (lf 9372026939125384740892) (lf 59926403964941) (lf 59926403964941)) (node (lf 16309215443) (lf 8855401024664405458996) (lf 16309215443) (lf 16309215443)) (node (lf 61030076637231) (lf 130854233006190) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 9597722763) (lf 116561319460904) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 1080950779504345118) (lf 12148170899) (lf 12148170899)) (node (lf 729161) (lf 1008923970718318656) (lf 729161) (lf 729161)) (node (lf 1135041811574325428) (lf 118756383326216) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 99516339626117) (lf 1080976073842098252) (lf 99516339626117) (lf 99516339626117)) (node (lf 499755) (lf 1080980466318344232) (lf 499755) (lf 499755)) (node (lf 15101321431) (lf 9372026969911710318676) (lf 15101321431) (lf 15101321431)) (node (lf 1040449) (lf 91269397528596) (lf 1040449) (lf 1040449))) (node (node (lf 10671546511) (lf 9371720694350722990108) (lf 10671546511) (lf 10671546511)) (node (lf 1459221260487163908) (lf 7379517380278345973806) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16577847527) (lf 891797948303196180) (lf 16577847527) (lf 16577847527)) (node (lf 3326247) (lf 134151425392676) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 8855211861385427648542) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269854716114) (lf 7822320307239519846454) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1080995317913796782) (lf 16375832692) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13758472331) (lf 1080971124496269356) (lf 13758472331) (lf 13758472331)) (node (lf 134702322573477) (lf 9372080983420424912926) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827037) (lf 8855392028460266979400) (lf 1827037) (lf 1827037)) (node (lf 135805189939383) (lf 91268860657676) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5838659591) (lf 1144030866671910996) (lf 5838659591) (lf 5838659591)) (node (lf 1466523) (lf 7379508371979579588652) (lf 1466523) (lf 1466523)) (node (lf 942187) (lf 698134917183275016) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 130851816718356) (lf 3195139) (lf 3195139))) (node (node (lf 88255274378863047984037892) (lf 9297969746852769595420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 8265042160611307880494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957033582820) (lf 1098963531296833558) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359031) (lf 129753513033766) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 8264952079822667284510) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804250415315) (lf 8855401025763917086774) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507124990184) (lf 8707529810309797806088) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10671480971) (lf 1008905283517022260) (lf 10671480971) (lf 10671480971)) (node (lf 65424633159703) (lf 1080959575597105192) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 8265096220299510841420) (lf 6510321749) (lf 6510321749)) (node (lf 1024123) (lf 5534689832924518449166) (lf 1024123) (lf 1024123))) (node (node (lf 1543675913) (lf 1144052856904466556) (lf 1543675913) (lf 1543675913)) (node (lf 8389107741) (lf 1080958476085624876) (lf 8389107741) (lf 8389107741)) (node (lf 1597603) (lf 1130537656016338952) (lf 1597603) (lf 1597603)) (node (lf 3178765) (lf 972878684648833046) (lf 3178765) (lf 3178765))) (node (node (lf 88859811084653856798556166) (lf 1134992876326354972) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127556839325832) (lf 8855446057362144362542) (lf 127556839325832) (lf 127556839325832)) (node (lf 68727060930605) (lf 1098968479434702884) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293509) (lf 15972810800) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 1144021518205829148) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622125) (lf 1080950779504230430) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777753) (lf 963882476215304256) (lf 1777753) (lf 1777753)) (node (lf 7852679221) (lf 101164196954120) (lf 7852679221) (lf 7852679221))) (node (node (lf 14161191059) (lf 123156241842240) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 139646432968744) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832803997) (lf 1008923970718318670) (lf 14832803997) (lf 14832803997)) (node (lf 9335178535360133824700) (lf 118756785979406) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1286173) (lf 85767141785628) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 1008900880974069804) (lf 8523341871) (lf 8523341871)) (node (lf 15906676901) (lf 738675560569667598) (lf 15906676901) (lf 15906676901)) (node (lf 3522845) (lf 9002758795676143108132) (lf 3522845) (lf 3522845))) (node (node (lf 57727112241161) (lf 954848888547295260) (lf 57727112241161) (lf 57727112241161)) (node (lf 129756131049612) (lf 7822320306140008218676) (lf 129756131049612) (lf 129756131049612)) (node (lf 132507057627309) (lf 108862053597232) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424597) (lf 16376070260) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 129757942218856) (lf 1597573)) (node (lf 59926403915789) (lf 86865713889310) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 9372026952319524274228) (lf 1744981) (lf 1744981)) (node (lf 110621361578709332567834670) (lf 1044943975603830854) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13624270987) (lf 131952334995496) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 8855392005370522796062) (lf 16308920467) (lf 16308920467)) (node (lf 123709622493385) (lf 1080987063388209216) (lf 123709622493385) (lf 123709622493385)) (node (lf 8523800663) (lf 134149546344456) (lf 8523800663) (lf 8523800663))) (node (node (lf 810733704834072708) (lf 116561319460942) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1007659) (lf 1144031961552699432) (lf 1007659) (lf 1007659)) (node (lf 14967038111) (lf 9371954913417183887446) (lf 14967038111) (lf 14967038111)) (node (lf 1024113) (lf 972858889278455828) (lf 1024113) (lf 1024113))) (node (node (lf 15100797085) (lf 7822203199355556839452) (lf 15100797085) (lf 15100797085)) (node (lf 56630687948871) (lf 9371765740242601426990) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 1130534358286712852) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 11140464678) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3309943) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763674252) (lf 783713200876404766) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098999269653364884) (lf 9371846809433940754486) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1974385) (lf 1071975468972752984) (lf 1974385) (lf 1974385))) (node (node (lf 11611119757) (lf 1144021519279570988) (lf 11611119757) (lf 11611119757)) (node (lf 134702591025317) (lf 918828887084204072) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810587) (lf 9298122893429356281928) (lf 1810587) (lf 1810587)) (node (lf 1144050110474928310) (lf 891813890684928012) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 100615985488019) (lf 1080987063388209187) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056347) (lf 819749694476828716) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 1130493675550572552) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 9076843000750429503508) (lf 3326211) (lf 3326211))) (node (node (lf 125906229502117) (lf 819740899323330588) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 9298077843139431333934) (lf 7047028807) (lf 7047028807)) (node (lf 131957033566408) (lf 90170355744804) (lf 131957033566408) (lf 131957033566408)) (node (lf 3359035) (lf 8781623047872106397734) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 774708756574732316) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971431) (lf 7379517371482252951582) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415303) (lf 9298239977124063477814) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175169768) (lf 738665108900970504) (lf 16175169768) (lf 16175169768))) (node (node (lf 11745353871) (lf 100066497396790) (lf 11745353871) (lf 11745353871)) (node (lf 11437512784544503480342) (lf 1008905279020367912) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241820749) (lf 8855401037858544992332) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 82472901722126) (lf 2072827) (lf 2072827))) (node (node (lf 153933104447496) (lf 711654507326717980) (lf 153933104447496) (lf 153933104447496)) (node (lf 12684992669) (lf 7822320301741961707564) (lf 12684992669) (lf 12684992669)) (node (lf 7852597349) (lf 738675560435449868) (lf 7852597349) (lf 7852597349)) (node (lf 3162383) (lf 108861718052886) (lf 3162383) (lf 3162383))) (node (node (lf 127005875364007) (lf 7896107269240841109532) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302231115) (lf 8264961099116549947444) (lf 5302231115) (lf 5302231115)) (node (lf 110016382146554406048989228) (lf 101166211096614) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3227975) (lf 1071975465952673840) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13356032135) (lf 107212987432990) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446959) (lf 7822320294045380313118) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510288983) (lf 1144026463994478656) (lf 6510288983) (lf 6510288983)) (node (lf 7852433461) (lf 1044909887320358920) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 138549404860480) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1008916274136809512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9298167940976408625308) (lf 1080987063388209230) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 140204310388927) (lf 134149948997646) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10478164998020038606860) (lf 1144000075715117084) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325175) (lf 9298113870836938735660) (lf 17114325175) (lf 17114325175)) (node (lf 7986815079) (lf 10403037198) (lf 7986815079) (lf 7986815079)) (node (lf 3473695) (lf 1044925280483147812) (lf 3473695) (lf 3473695))) (node (node (lf 57727649128457) (lf 7896161312436369653788) (lf 57727649128457) (lf 57727649128457)) (node (lf 43435743043599) (lf 7896125296833490157620) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127393965) (lf 127553751547952) (lf 139104127393965) (lf 139104127393965)) (node (lf 3408215) (lf 1098997068683182168) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 130857722298476) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 1080950779504033822) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7852466261) (lf 100060793143350) (lf 7852466261) (lf 7852466261)) (node (lf 132507192090799) (lf 16846094424) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 42333143932939) (lf 139651063988264) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987412517) (lf 8855401012569777553438) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159866671304) (lf 1144046255204073536) (lf 123159866671304) (lf 123159866671304)) (node (lf 69826975031351) (lf 9002983960264349253640) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 954862087519248516) (lf 139651063988302) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548459) (lf 1135039055815114792) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348696) (lf 9298240000213807661152) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8389533761) (lf 12349243412) (lf 8389533761) (lf 8389533761))) (node (node (lf 303139) (lf 9371729701549977747484) (lf 303139) (lf 303139)) (node (lf 12027736550504854511622) (lf 954858784151830574) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7584161865) (lf 101165137092630) (lf 7584161865) (lf 7584161865)) (node (lf 3178801) (lf 12349390886) (lf 3178801) (lf 3178801)))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 26941189349415) (lf 7822203200455068467230) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106488855) (lf 8855355989767643299894) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913457) (lf 1108016360619688046) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112710479093893) (lf 1008901984982138926) (lf 112710479093893) (lf 112710479093893)) (node (lf 6936804533563976614036) (lf 1135001672419213352) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1826971) (lf 9298239987019668127816) (lf 1826971) (lf 1826971)) (node (lf 974953) (lf 8560181039900245147660) (lf 974953) (lf 974953))) (node (node (lf 118208171532423) (lf 1135030264486920288) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 8264961094718503436332) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 137997836484616) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 7305658333195195957270) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284114751620) (lf 9297978754052024352796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286921) (lf 1135002771931119662) (lf 5973286921) (lf 5973286921)) (node (lf 15906726091) (lf 1130512369127571492) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 129754720993328) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 107212853329948) (lf 2617434119) (lf 2617434119)) (node (lf 131404458745999) (lf 9297978755151535980574) (lf 131404458745999) (lf 131404458745999)) (node (lf 135804653068439) (lf 954873077803057216) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577896691) (lf 8707601867903835865096) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722761) (lf 109964249595968) (lf 9597722761) (lf 9597722761)) (node (lf 105015777091751) (lf 1008906378532012072) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241755165) (lf 9298167931624653324364) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 7969741115451901263886) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 8855148809891132719132) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 918828887218683948) (lf 4362592311) (lf 4362592311)) (node (lf 7315693605) (lf 891797947766325260) (lf 7315693605) (lf 7315693605)) (node (lf 3408153) (lf 130851950936086) (lf 3408153) (lf 3408153))) (node (node (lf 1035923583015338118) (lf 9371846795140289593372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053954476615417994) (lf 98961281515572) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057873069) (lf 972868789379727398) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457357) (lf 13289062470) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4899282953) (lf 1144003926154002462) (lf 4899282953) (lf 4899282953)) (node (lf 62126769446953) (lf 9371846796239801221150) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287332425) (lf 131948912164928) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664461525) (lf 12349145096) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3557007381) (lf 918844280247222307) (lf 3557007381) (lf 3557007381)) (node (lf 12416630964) (lf 954875276826345512) (lf 12416630964) (lf 12416630964)) (node (lf 8523620447) (lf 1144052852273938510) (lf 8523620447) (lf 8523620447)) (node (lf 1148555359906676926) (lf 8781695092272004923406) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8117414155484147122316) (lf 7379472334386467536924) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592305) (lf 8855446056262632734764) (lf 4362592305) (lf 4362592305)) (node (lf 7449927719) (lf 1130534357884059662) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 1044936279626416164) (lf 3195173) (lf 3195173))) (node (node (lf 11611234443) (lf 9371900838335818137628) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879339945998) (lf 1008905279020580916) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007368015970476) (lf 134150821412912) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3391835) (lf 118760544075846) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335443) (lf 3244397) (lf 8781695132953935151192) (lf 1335443)) (node (lf 130303739125925) (lf 7379472335485979164702) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704738771155) (lf 1080963973643763766) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203773485231) (lf 15838699628) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9887652997285959254020) (lf 918828892922937388) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11363716799950764670996) (lf 9298167906335885885470) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 778323) (lf 963880277192065096) (lf 778323) (lf 778323)) (node (lf 135805995245751) (lf 8559964867118130970636) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5838659603) (lf 1080980471888609364) (lf 5838659603) (lf 5838659603)) (node (lf 1564843) (lf 7527055302971760164908) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 85221278965768) (lf 843877) (lf 843877)) (node (lf 794689) (lf 108861583835156) (lf 794689) (lf 794689))) (node (node (lf 1400995) (lf 810733700068573212) (lf 1400995) (lf 1400995)) (node (lf 127008023044231) (lf 1135002771931004974) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807456308923179341512744) (lf 972859988789911574) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375413) (lf 1098979475289178150) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060943) (lf 9371729702649489375262) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511432038939215151126) (lf 1135007169977630774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584194609) (lf 8707502788712033533960) (lf 7584194609) (lf 7584194609))) (node (node (lf 43432789794827) (lf 1144009973803499566) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857884217955877012) (lf 900815587817930792) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056395) (lf 1080976068271784012) (lf 2056395) (lf 2056395)) (node (lf 958553) (lf 134149814779916) (lf 958553) (lf 958553))) (node (node (lf 963857191810515078) (lf 1135039060579942512) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074909) (lf 94563235004460) (lf 4094074909) (lf 4094074909)) (node (lf 1925315) (lf 1044920334828765192) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 1098960780235505686) (lf 3211529) (lf 3211529))) (node (node (lf 30239724216359) (lf 954848888547180572) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147913) (lf 9371900848231422787630) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 1044925283906158628) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 13288128560) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 1080971123422527516) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 86866653610014) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571222) (lf 1135017065582231616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 7305658325498614562824) (lf 16577880243) (lf 16577880243))) (node (node (lf 9530605704) (lf 116559171977280) (lf 9530605704) (lf 9530605704)) (node (lf 135802102669479) (lf 117653516058664) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980386013) (lf 9372081008709192351820) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703836) (lf 972878684111962126) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1286299) (lf 783712100156768284) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 8855355984270085161004) (lf 4228309039) (lf 4228309039)) (node (lf 15906709733) (lf 1062934733606715404) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 747687701318516772) (lf 3391773) (lf 3391773))) (node (node (lf 22542605918217) (lf 8265060165114212745244) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601153036) (lf 1080962874132135988) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057823949) (lf 1098969578946330662) (lf 132507057823949) (lf 132507057823949)) (node (lf 3457359) (lf 14497022040) (lf 3457359) (lf 3457359)))) (node (node (node (lf 109960357789828) (lf 95668450738216) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466419) (lf 8855355976573503766558) (lf 1466419) (lf 1466419)) (node (lf 729173) (lf 1008922871206674496) (lf 729173) (lf 729173)) (node (lf 1135041812513980628) (lf 1098979473275912200) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46732801187861) (lf 1144024269602144328) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515702) (lf 117653516173352) (lf 1515702) (lf 1515702)) (node (lf 6376054815) (lf 8855446078252865290324) (lf 6376054815) (lf 6376054815)) (node (lf 8523849825) (lf 8559964871516177481748) (lf 8523849825) (lf 8523849825))) (node (node (lf 10551960965571011592206) (lf 7895981168451274506268) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 810743594733699118) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 85222083657748) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 118758262374436) (lf 3162407) (lf 3162407))) (node (node (lf 8633859947400709554314) (lf 8855446047466539712540) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839151123) (lf 8265096207105371308084) (lf 5839151123) (lf 5839151123)) (node (lf 69826572574799) (lf 1507451) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539291) (lf 134153707094086) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p32442 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1abc8b3514ba28e1d044008785038e452c11a85831ed608f486a8f84a2e716d42fa46afa2c23dfc8b88f63009a451c39f88370f861abc7b951718b0645be0ce8f7322d30b7c0ec515d805a0e1a8a5c64522da3e1286ac5b50c4d203e322857f0c4d19467c0915d1efa3dcc8a58f63005a15f40cc804f22d2071c11a807921b61cfc3a1873d106e1edc41a880f0fa643547c48581229e14f432885290c0e3e148b5c6450c4d45a60279149a2921dfa8a5c04f033a16148538f3303b20b7c7c4914b224945767c08f8322ba45847bf91691ec601347b991470e7e20dc3e1916b005a0e1c1c2846308321abc20783dd1f0e3c0c7c48ea305620b1c01f90fd1e6545b611e8f6aa2d701340cc873f0e8220dc40087c30f0a07242bd8f890d5f00b41c3846308321abc7c382b11e0545a68b08f7f0b0606747b981d905be459e35c8f88a2cb1d7c3b5516383fa0cc2357c02d070e118c2078f870ac21aba8b0c58306fa0eec1d2515d9efa013c01680790e861d043db88010fa61e148ae82c322be3d8c7b982df05ba3e248928f32a2bf06642be81c8a2bb0bfc7b9515b8b0a429a8acc40f070d455e41e88050a2d45560ce81d8a2a7429c7b9514da14e45328a8c23b038d453e0cc857d03920e5416184330d5945360a58f32a2971f2c8a4c8350e7a451e0168078a28b05cc01f90c4a28715e421a8394a2831af47c3513f8b0e1af48498f86a27b1edc3e9513b800e004c21282b1022944e64008784a26f12cc1f151358d6e3e22899c53d0c5911362268449098544c61f88f84a25f08f40e3512d8a7a19fa231c559082e0e1a230c4610962118a841c06f210544ae200845ea25310641c35127858e443a892c57908760e520c4c1892201448e4008740a243017c03f42f38b1a018c1d342f185e20c74179511f8ac216aa88ec05101020012887c199221d446e06191198f06445e4168752a22b11441d351138016001c09e5111800e04fa887c57300ae07221d0c37d07410b0603483a4857b0b0418a82bca0bf01bc82f510d889e0e820a2c4ad094e0dbc37a4141828a004c0a04687833601040d9468381ca043a2fdc6870a5e1a0a2fbc5fb0a5a17da3c5c8290f15442e335866f190544260f98248a20f195c340510585b60b54198510386d60baa880c0e5027d43fe3db881a834f065c018820f034d43f60728114a1f716d42fc46af8cae1a12355c6ab0a6e1aba318cfc51f8e18c47e141db8b1e076a3d5c8330f5543e63478c4ca1ef0b8422e50f588061982879c19f03ee008a86dc04f21b543c600a8548a1df15f41c950ed80b60e52875c285066143a60ce858b0a91439e315873ca1cb03ac224840ca1c7162c03081d6a1c301e43bbc777106e1cfa3cdc82d0f35437e2cf81c70c56205286ec8350f2d436e1c980790f9620d439e50d98d6638b23f3c8330fcd435e2a486d30cba130a86ac1990efe1f2c0e48693072920c62bf85a68e671ccc41850d3906a1f2a868c4af09820f92867c197034d43362328492a19715fc2d250c98da6196426150c78cf61b8a862c0e502211bde28883750ded430e27183e4a1831b4428686a50de942fe37982df04c142f60ad83610246060285dc15b06ca03040c150b98cee19c42a450b7887e42d682d876ca16742cc6498c8f0dfa3242859d0b31a321c0468b50b38e161c5c68d46e589d21b92858c6cf0dc61b9432b85650a91044e089800b022d42be0cd803d0ad20abc0dc4729800a1ca439350ad8b760f5a1d4c06d07511d66419875887530df422c858d075142ae1b986f8a153158c2d450a7833a0b740ec50a58aa6069a851c36f0de542862128490a13f0a34198509d850a0bb284dc019027d1be636886f89aef10042614d759aee35d42615099a12a205a84bc8010f8d425641b8776a127195c356477d8b064242398c7310ef902460b2809087470df41d1509186fa0e92847c5890b22096a841c37d210541e627c850316cd1da683c8768a11b0fd4845c7350edd422636886f6a10f16d431150858da2076c2c5858f0df1420e2c883a4a103163c0ec507f833a076a83ec0e9027941ee072813ca0f3211c401507783ea097a83ac4e3085141ce2c6907186fa0ea2837c37d0b220ea2836c19d0b22076a3a5c82d0e951f7642387dc903f20b440f506b8cae19fa834c4dd07c9419e26f9065869a418e36786e4a0c320dc3e1505f8b220762000c0010aaa173c82ec385103e20b43e247ed908e1fb23efc75f10091cd639a87de8f1320f43c4505b8e661fc282cc7c710021dea82bc4e907d541563d188330ec11bce36886f29fa716647e950538b6a17ca2d7c1f504b516b62d6852b0b5d414629b853d0c45413e295852d0c45413639b8840904f1cd4413504b85ea0c941315049833e0684198504783ea08ba822c0bd04c5410e1e984c2a0831eec3afc83d0ebd1e8641e87a0a07f0dfc1c084c2a07b11ac1fd841ca0770fec21f503980da0e9281bc285206540d619d833913a940ce0fa8349066140c60ac84d902d91cee39d87ed087d203614082ca8f2b1dd4315c8350efd18a631485350c551ce639c87948e4b1c9440685288f2320a43c8478f908e1e3a817c0e5004540b6200842a907720f441d502b8f7240a64238768a04f212c3b8c80b0ee1211642388448ecb0d2411547378e6e1d92812c3d107c5408e2df832b0985) (ReplayFast.packedGroup 6 0x3dfa393cdb91da117468ab87e485fb39547be804f022e0ecc2b881ef0e4e3d8c7b985d108660e543e887cb100220d43c2873d22be0b0c17e90ff1e66114c7c486b31f0e0ac47c08f02a1ff045c0a38f03056245022e8cf73022e1744799916d2269174672a81170b2a0f1c0a385d11e051c9e7b987271e660b7417f50398b1e45a27c1c641022d3e0601480789d4706440a0481d90321f4e400874100f11f0e037906e8e4f39540a38f030096045c2ca83c70ba200b408b8f7d0ae20ecc21983950f9620d439e81ef00f1174608b8493084a45022a5c6b7022d0e963a190ff0b3d045e7c0854b0b060df408b83ab0ba20e9472a46518f0e14a43db88128c1f01b488a45d19f02152c2c1837d022e0eac2e88f7f029640e479945d18c1e3e242a58f730ba201b479981471e0644ec89c43a580c60e92307c1171f020edc7bf854b0b060df41d5910c8ba3152c08b83ab0efa3e022a5c60f008e3df47c087271caa017c030805d1e663d8c76881990afa152c2bf85811f0a3e2412183f108760b1c328454b9ed61c9c72a8f731f02045c7be83ab0b56157c7c1911f1f0e152c2d6862f0c1e017476880611ec6011c36c9151047615f40cc81cb0f0220dc40e9159041a0f742e847278e4e3df23a9c837103919460e583978ca20e5a307cf7d0c1e3dca3a7c8350e9d183e08b83ab1f023dac3e187af00fe3c0c01c8ea30c1e15ac2c2857f1ec61d4c7c247c7841a15541ee914e8ea7036c17f8ed105860fc43a9460f822e0eac7c085ad0c5e16ac88f854b0abe3e1c7c1820d07ba183c3e3880110421b642e847c38e4e39523bfc77f04f11ebe01d807e8c1f152c307803507111c9e1d881168d5f211c3d7831088c70eac03f41179f02045c23180691da2018c72a806d1e6601bc7b18047002e1abc7b583bb0b06078c8a3874110021e146dc857b221a3e22231c1171f023df47b987d300c23d8c02e8ed11ed608ec023805f1e6615f40cc87271efe10dc1ca87cd0fa220dc40087c30f0a072c16182fd02923c0c1588f8708c600cc8acc0dd1d451c9e0308f6300ba3b447b5823b008e017c799857d03320f0406e8ea30e4e3c0c89d8f870ab245640e5915185860bfa898c6d916c11c9e071802f0e4d1f4e08b8f7d22623d8c2be8e550fa63dac0328ed1008e078c8a48db98332078c8a847d39caa3ccc01691311efa3d8c0238db900f215f43a187410f6e20043e98785072a04a48af517f8cae1aa2307c5610c1d44c672a806b1e6644c4357514387e245f4877513180d63ccc7b981471e0644ec8bf82fea23b157c2da86450be943be2ba83f10725149e29e8626822f045c72a8f810a4e20b61be8583077e0e923e7c19d20bd1d4e0cc80dd01b63a8c76880810476014c0e58431a2320312216c42d095210c2293cf7d022e39547c08f730ea63ccc8ad8f630a4e0f043e745278ea63ccc8ad8f630a4e1f3e4168f7e8a4f456c7b1807f004a15f402d819905fe036c1618f6b1da208ec0e587870a4e1edc2a587d30b5643bc2bf91308ea7016488e83c11efe052421b8f0301ba3a8c01980db1ed63b4404091431ec615f4393823b072a046c3a987cea28701640ce858503b20b7c7c491250f9a20dc3e1846322de3e1a89ec433028120b602d80db1ed63b4411d82ff0afa066416182e103963e243c3913d22851d4e4168753018544768c08f6301ba3a8c03f802500763c0c07180db1ed63b44393c57d00b60664040823b223a1cbc39687270f6e200441b87d30f0a1d441ca81cb025a030a8c0c19d0b0a076488f917f85be3e1c3588f88a2b315f402d87810f0e20dc3db87c30fa60e542198493006645628bec0c5222e1f3a8bdc5810b4d45e625c84b308b5437619282588eff43743bf517788a645d61708140a2e30ac42128684a2df0ac4180516d85c20bfa151c2ab05460cc28a9c6eb047a2b2a8a7c5b30b9d45361588112a2731ac47c351158b060df41dd91149b7714e429d80228d330b1c892915f0ca344e43e8460f88363e1a293c7810f0e20dc3db87c30fa60e1c1ca840f0c1d045e7c081170ca236ec328854b0b0a16ac7b990a71e6615547c185271efa0eec35746518ca21a648b0914ea297196c19846518a3e194434c8521229a3d8c026914aa29b45c434c42e785c60b9c19846998a42147c7be804f0d3216142bf8f631f0a00b403c874110021e148b681c68d333df434c914ca29f459c7bf514d809e19440168079229e3d8c8a68f6aa29f3e24027802d00f21d0c3db87d3224a454c79946998d323df28a6c5210a3e1d044008785038e08d411e8f85105f191486a4699809e00b403c87430e821edc40087d30f0a45bc7b1914f0cae15647c346518aaa3e0a307c4330925045e7c08651022e157c8a68f890c1e160c2d583bb0d723dfa307c1171efa149c2c28dba8a4f45347c48579009e157c2d3862f0c8a3e147b586eb03c63dcc7b190a7033a07640eb8f33058608d4892843b0fa22004412882f0c1e149c34c514d8b023dac0f18f731ec60b7c8aa41179b76045c8ba8f7f0b0645347b95175a2c2045e7be8f831ee6045c6ddcf631b73078c7b54117809e06742c290a703b2075c79982df05ae3e2489287cd106e1f0c08b46af82963dfa08bc02d028e3c0c8ac8dbb1b720e141ec83dd1d4600fc0b98117022240dc00c80ba8ca33e0432891611efe)) (q (ReplayFast.packedGroup 6 0x471e2a980309da3022c76851c58b2a193a8e1c04101bd47061498300a37f1e6c13c43a58ae20ecc0158553074946f62de81fea30b14f429686848adb154c2b68637230a00c28ddc027009201e21d2c3a500f1112e2258445098546e6156810ea36f0e1c1c284cf07f61fd61ef87d70fe91c9e2bb8726a36b158c309c2ad0371184630885230c2546ce036877ca3630f648d7c55d070946b61e885bea3570a1417751a980f2469e87381c6a34b160c8d1c3bb0b5546862c285aaa33f01ac8c1519d8b22075a111c2a9044500c60188209219d466e228904aa33315a40dc5197894e117a8cac52b2121464e01e807ea3230d24823518f81660f9a8c6c06100fd462e0f2823b157d462601e80612305461e2b181b6a30b425440b859e8447088c0d951838b0a158c8c0d15503ae06e412981b6a2fb0c7c117482d80c620b28b8c03d03650fb62b981e7038d0f9e1f384ab07d941fe12a858b20fd204e12a8812a2d30384087516782f20652044c2210b7202228afc0551efe08fc8be515b8b1e075a8acc28d1ec5455e0fe8548a2a30b740a0514f8a6a17c28a3c5bd011302240ff48338b0e20ca8a0c179209f14540ca4831a09e20c289fc57f0abe19142d3513b8abe169a89ac4dd0a3944661b78330a22f137c36f510d8b1241c2169c2d3028543fe1588426a1eb136c21450ef82e6044a872c4dd07c5438e08280eca1bf15641c350c795da049450850c18476071a218c57d047610c2002c005018920a611d8828a17f15fc2d550bb8b0216aa856cb87025a2e92852c4b10a39424e2c0917ea10b0a2c07650819eee3d840f28f68800b445c002506d8852414625c83e4a097018c1d1503780c6202a811c51103153e26284851c9b6f36d46db84c29f0f0dac8254db98e5a1e12423c8370aa200d440b9061070d20f6029823b0ae6071a41bc5510b3d20d62c483a68147028c0114833a0a21aa2415c57f210d20a60629119038d204e2c581d6886310c40e548118b220e9a405c583074d20061b790be8fff067484247fd8daa408a3fdc0491b711f1e31987c68d33016c34c47d9832e42923dfc6cf218d05b60ac816c82fb056c0be418382b6060a36dc6c70db506ae0cb81aa8353065c0d4416f82b205ba0b8c15902e105a60ac816882d705640b5418582b606120c0c15b030105fe0ad817e839706640e541c5833207120e3c199038d1bb636486ec8ee71efc3b947678f7e1d9a3d9c80b0f651ede40587d88e5f1edc397479d8f6e1e723a1c7b70e851cb6400872c8fa320043e8474d90021d32042c82901091f5e41487d68f4720cc3d147b1907a1ec2395c83d0e551f5641e87d48f6b211c3da47a7908e1e9a3a4c8370e911c8e41a87228cab20ac32a4529902614a23fbc8110a5112963ff84a48feb1fec25247b58fea12923d9c7fd09491ec63fb84a486231ed418847458f660c42395c7b1062102163a28084800b1cac00247238e460012396c72d00091cbe39780049f0716241d04f7f80aa43ba7bec05b22bd0b061be82c09ee706748714f638da643d20d3c557034d3cce1c090e49da30dfc85646e58d9e1b923fcc50321751bde2c290a881db058c07646618da619820ffc19f03fd1bc636886f08deb1b4437a41d7833a075a0eac19d03a90f5e1bf83d682ef057c0bb41bb833606ea0dcc19b037106d60cd81b4836f066c0db41d3833a074a2dfc6d50b7d1b8e36786e28dc31b3c37046df8d9e1b7a1d3c37d074d0a460d08290881b0e0420641b3833606ca0c5c16103151b9e36786e68a9701ac84042f380d6456a119c36f2181045e36886f681cb01bc836405780ae3df42a580550465015e0728057022d08ce87f8ed080af015c1798f7e80af015c08b86bb0d823dcc7c48f8708b21634170909280af015c7b9422d845a0c5c119405781ca015c03087f91efe3ccc7b1854a9e6703943fc8f7f00ae018479980591efa3d8e2c883bd21211fe602b80e52272459a02bcf331ec6015c3fc8f7e80af039402b854b022e0bce17991349ed7018c8484e5580c6206e2c4909085e70ef41be844f05e5152e08b8f7d075e045c89d8f6b022e152c89a47878b6a17c22a5cf831ee6152c08b8f7d0ae2039489c845305c23d8c0f290df1ca9152e7b58f7d022e0ebc79981170a963d8c2a88f7d022e07942b8881b0f6e1e1c8af81292219094e1b5903683b301840ce90e30b16093c12981d8a2771b0c7bf513980c240e2897c7b70f0d07660ec911585a20cc27c1c551022d206e08b857110363e0a86fc199047a18dc86f510d872a1f4440088190c82167a2a5c0e51ee6018481c854aa10306741749080a1ff036c0724f839f06167a82fc2df05fd41060ce82df0b1e075281cc19d20713e162c6910c9cab39547c247e5907a1f92781d04106f503960728f6a839306640e44e55a27e045a0edc06b033a0ba40ed40e581ca1fe636181168fe3067482f474189b61472393c199225d039672a80e50772045a072ce5501ca3c0c7b981471e6645b42a542fd894a1fc441987f881cb0bf47bf80e5089e152a072cf7f1ee60bf472a87271e6601b4072814305c2152e2a58f888e4f045c02587c31ec61c9c29b852b0b1a45c47c486b31f0d1c9e08b81ef005a01e408b85730e8220043c28f810e4d417e16e905e9b7315cc6dc4f8180d241c23e5c5510ada18dc2cf42fd85fa) (ReplayFast.packedGroup 6 0x15543e3882110461d3484b879d07120e1404183ab2122348a69fc3dd0c922d7a693c5550f8e0f741d8905c9a3f1524951866096af357c693820d1a3e0c64195822f113e0c8440f825f1a7e18cc01284c102ae057c257816107d615543e383dd1042208c4bc8a210e9a425c3ce83890107134c05e8235014209ec5ab808306b60ce428181830ed61d7c3d8841502d9357e1958321103e350e06d825e9a7f036c6a140018656207c11a889f063208bc00080251a7e18cc6d58d27007a357c6a7855504f2433c6b3d0950f3134fe26084af1ac208341f592b880030cac190881f04b6097c44f8319045e130425783eb046a00940008d670c664a9c69f8db2a5670b748894db3876236ca953c0790e7e41849534d679ac2083495c40019ace0002953c55525520e12000c04b009e058c0b092a7000204f495982dd1bf14ace02580010fe24aca000c6330b6600046a652b38c6616cc6aa8001841a0f7400052a78096013c7088da50fe2381a6b3c04f075636cc6d58d671c2136ce1d58d671aad36ae3198d3f841a34fa6b3c591058134fe13c87990ea61f1a696c16302c2051c6d98d9105ba04f240fd2b31b56207c6968319065608bc95b8d5f02ca0584554823f01aa359a696cd2d1a6207bc0eb85851b7d207e6d592b3103e34c40f481eb03ae161469f481f903e0c64195822f25664adc6af8633034e1de43cd92a702ca058406a8d6e903f36ac18c832b045e227c95992b71abe349c2d986331a9e155c01281e9103d36ae18c832b045e227c95992b71abe36ac6a792bb03d607746ae92b51aa14aee2ab86330b66009440fc81f219d36ae25784c1113e0fac18c832b045e4acc95b8d5f1b564ae240fc779103e4aa42e752a7847e09e26d5d2bb07ba2c7c11e92a71b554aee1ee81dd0aae00ec31985b3004a057c4bc85cf10461cc495381ab01ee35f295bcd5f098212bc6b08dc507d60f7455781eb03ba4ada95cc3dd155d4ace44f8319065608bc26084af007a0fac9598d611a860f741068aaf03c607bc95bcddd1c664ad62c281d6a56712bc26083eb06320cac1178d5902ca058410683dd163e4a9c06a92b0a54f2c7c25b832103ae163c37c8b630c162d5a6afcdc3254e357a6e1c209041a370a958d2b1047e08ec6ee52b1898212dc25784bd1ad208f46ba52af82ca058406a489f913e37a2956c16302ca4ab244fce1d06320cac117816302ca227c105820d255a353a8d4c16502c2035411a91a8a55b06dc0cd85310045227e18c832b045e387425784c107d64aa40b18165113e22840114d31a55a07740f48d30a55b36ac0f18d2ca5574aac0f581e51b554aae6df81dd1bb14aa61ee8d58a54f082c6a752a5824a05fa3dfc4e5069a1efa951c2af03694a8604e816ea53f17542ef8548a53b132404e816f23fa4a2a94dc565084d4a663d587bca52f1b5494ac5bb09854a4e2669210a52304c409b80228437178c27484010916086c2139025217149e615a9278a51f07ec12f528d86fe0f8a945c4c9249d4a262ee85d30a914a1e33986790a914a1629b852b0d09086e2d08399078502de05b8176842b086c1838214a5073a241d88ff8a503082c14f527f8b6e0f5a93ec3530dc549462769250842f0cdc1338216a4f701a423252798ad206ea130c50d0de90976130831f04b9085e0f98216a4ef178c1f147b587f61ed293ac61d24dd49ce347924ca4e31424937c37321110926060860b049149b604983dea4d7163c0ea5269881203b2933c4a908bd409e28283690d2e409a932c09d042d498e19e81a5053d49862b381b68e730304124873907ed474e2b291d30be9497e1018298a4bb0b74035907aa04f04b4376902703091e4e3c98248a4b7159c0da52598e561ea416447938ee21e4a92bc1bf04894136929904d02e149562b485670dcd494e2e684d50db549461a99062a49f0f3c1ef524d87f611ac21f51738aca45ca881c1cd22051fde39687f6a4971a7435192498bc2491e2eb8548a463137c1a8850906de418c37a90890bb648c291cc3512471491605580a50045490e25983e890830f341f247b38f662102920c5950d8948fe26f86e2a47b0d8427f812d0d260614165923b8f561db291cc4df243d48de2c581d4a46b18741b9825b2467019c12f52318b0e42c27c9c1df1f2548be0e680cd04b148b63b387eaa457140c0608184a45308a4913c56703714896200845ca4470f3c1fb522180ce008a8f9c52f23e5487e2f29062a43b179c059822ea4370ac42fd5219a1160fda90bc5870d5148562c683a0a4274324342521181ee05b2907c2bf241b0c94115520b8f66212a904c41f0985481e1c68442a40b04a4165520381fe05c2900c0cf04bd47fe2c281d48e731ce43f051fd8fae1d8a8fdc569036947e61eb84c2a3ef1d7c3ab51f5845207e42f851f38a7a17c28f8c043036547be2b181b4a3db01b41d151eb8ac647a601e81b6a06f0efc81b502f80ca40ba8f3c57d038d47968708030a3c746f4198507f80ce41fa8f0c1291ef9477e01590e1238d47762ae8030a3b70dd428886f4a3b3142437a51d780d2206a8eac2ad0225437e20d90de8fa71f4c3c2481380ce204a8e9c53d0d09149e29b8526a25300a41db9128a3a301040db51cf8f0a0eac3e951cd8eee06a28dac0432369472e0eb825322a9429e03590a6a393010c2b482b50371))) (q (q (ReplayFast.packedGroup 6 0x79c6f74d3f975a31841358dcb037e30ba554c6450b6a18bc0d38015002e0c8419382ff05ea161c316869d0a924a7c2b385e1074a1c4c55b809d15f121f60328067002a005c18c8321095e0c9c371830105fe4a1c2c382f4874b0e946ae47fd834e001c3fe887d1397019c06f47fd9c3a130425783e90ff921f68c38d308eff08f43bf87269053461c6988aa88ef3157c2d4456d82c6057c0148d3f2372352a0d3c0010ada069c89f8e18834f069c0d887791bfa40e48578e2b0d66389a3bccd591bd206c42b6858b03ae08d40d380010b6a130425783e506560c6425e8229212e015c0f589cb10522abc3bc803b00fa1e6c5568df3070617d45588565085d15b66a181a7036206746f4816302ca15b46ac8e231c3218dc43e837d233a008c11a803d00ae07ac4e591bf0ef121f66a18e191c46069c6ac8de91c160ebc5a6887c8adb08042b690969a87069c0d8832b064216146a181d6a12f35641048056901f16d44074d5f86560c846af4255878216aa0d8c1a702c605940d88e0b06fa09540cd803d004509566e98d59034e37a41958319064208a402b820903ba036c12c8d6f04762aa20d8cdd3034e37a40b184af097a059412a81b103ca077470c80571bfa066c01e91b5215e008c6c48e27085e106c45a823b10fb036c6b741b19ab2069c6f481b1000120a60b1816510f621f401141b18afa016c0b2816101aa35bc11d8081218220a43c0878307e242543cd8e230b6a37cc313857f0362386401e91c700ad37ce31782790402082402b856d807a4ab212ac32b0642036c12c41a786560c840b2816104aa069c6f4856d1be6386469c8e0b005a425c02783b100f21cf48698dfd05e640e46cd91251c55425e0f4805720bb37f48da82f30f3b36240a38d9a84ab34e40008de90ada38642af864504aa078c6a78dd284ab417400085b50ada37cc70c86450afe189c69c8e0b009e00b4195832104aa09643ce8dd284ab00042da856d1c3219142bf862704aa037a82ecdf31c160ec469c41a7834e037a703cdc51c0e46d46c64df38ada37cc70c4df7876e38526f9c77d077636ee25784b70a3a057c0b081949b6f08a42fb4db380f2439c3934dab9afa051c0a68d930c1e375a6b9cd511bba37445a68d689abf096c9574d4f8b0a169a69fc02b004e353a691c04324f115b62b687c7877234e22b6cd591bd234e42b686411abd15b62b68d390d861f1c70a456d9bd234e40f786c31b5635cc02b91c70ada34fc3bd91231a46388a6d5c1ef009e477c02b4d7383de130425b84af097a36dc8ef856d009a01247088dd1102635b26afc1ef004e382c2b8804f16ad34fe0f791df0ada01340248e2f1bae1d346b94d278a7a17e23e3c37d1a4e051c3e38d9a9a4f058c0b2819b0046010c6c44d23804e46ec03c804d00961f1c6c9874d1ac92d5e40e8836874b353c6ab804f07492d3604083f122bd272e0f591c691ef058c0af80430221227e2da90e8904707846d7481f82c6057c25784bd022243fc08747c782c60584228813e871306b411441b583da378c3098dae8363058c0b28dba834f096c06a40758a6a17e2022c55f0b5500060008d531be6227c18c832b045e1304257855507ba0fac022820f1b5e00f40218d351afe01d40a68dec80eb010c6bf815f095e12f403a81b50ad237dc217841b17da03dc4ed4075807a34d40d8807507720ec46f791a51bcd01d60218d7f007a34d4012815f070a1f040d388f715d2272c03a80951045069e0218d7f007a34d40b1815f02c2051c6ca813f091a0652022c4af09820fac0008d531be60f7444f8319065608bc02280431bc6069c6bf82af0f8e2ca20d3cd7f095e12f46fb842f103d011625784c107d600046a98df307ba155444f802506320cac1178daf16ae34d40228de3034e0ac437391311bed069e1ee8161144215540af8113081e0e243e48731034e01dc0ef8b4d1b9649746ca812502962d6c2458dec96af36bc0af8979004a00ec6bf80f702be06ac3bd909716ae0e22000c0011c39347e5ac8b5781f225e2001c0810141000618c832b045e227c00080031a72356425784c107d600ec106855507ba362403e8b57169a00f40af8979004a2abc07b80f907121f24398859d035636fa5abc03d00762d5c2bf911e96af057c4bc8319095e0c9c25e82bf085e2ca407f8b588007000c6ac479d8afa46a2001c79d000601cc000889f004a05940b080df1c32382c0f791d70756035412a8dd3009a15cc8d4479d898212bc1f48003041a0c64195822f25520e2c0398e1907660f1c5a640038002227c012879d0aae07a4001804f07624792411c0f10e45000e039802500060eac06f91d71c15000e0f4855700621de43a5820d23ca000c95480a08f8f057c07b89788f3b1e743e3805690431b6455b47c7841a227c18c832b045e130425784bd0086158c1f587c7254610bc3fe81e31afa377c1ee881f88362d623fed2a9155d1f1e1068dcf03c64ae23cec00101061d360b2816104aa0352041c07301bd000644f800d001e0c64195822f098212dc19084af064e12f43fe881f04b600045ab81e903de1e740418dc51c661d34703479d864e12f46a78d5d1aaa1d362b185852072347a041c4af0982227c1958321103e096c5ab83eb0c66097c0128319045e08346938d3f2552161410681611442057c4bc863302ae) (ReplayFast.packedGroup 6 0x387401f854d096e12f46c1854f85e644fc69a845f20dd153600391608767020c00381a7007e36aa041c0730f8e020a0abc19b0082008a041ce19005a055c43e80830a9a011c0348de90766374a2a6c0831ba601346f4887d0ae646a41d9cd6f0fa61fea041c08302ae0df43a7803f1b1221f40ab837d0e9e020c01f80410aa2153c70e856d0e7e418484a854d21be15bc2da8de900ae389c3ec8565040217d431783b28adb0df43a7803f008215442a7806f00f215b43a6856f9c461f2c6f4456d809235ba2a7c00702c2205c40c9061212a448c1c380790096153c6bc92b31b05153e1d28d2c876721f441b856f0f9642542a8838706fa387486f83a51b8a37246e385b50cae15948744157810600b41d9809310fa38740af81651c16013c03c873f20c2153405d822702ad15361ec8d5287db012406c8d6c8767010401f809310fa05841d9873f00f2013c026804b1ba236649598df887674254830887d0aa20e1c0ab8d871b6a0e9607d81a882af154443e8157009e15c403c90db0e7a434c1ca83a50d961b3469081970e490e9627d8551070a0f3c8db4083834e020c0338dd310fa069c0418067074a2b4c6a183b3005a069c023887d00f21cf431583ed0a9a08f46f4454d834e011c43e857300f21cf431581c90586434c1908065096e38446d28699072a38dc21990890d550ece0d380471bde35746ec8e33004e36ca1d2c3a51c3a16d40d3808300ca019c569887d1a8615341d98e0f1bb2368c34c881d1c690ece5698d43034e011c43e914910fa2b4c04183a51a86153470e85b5034e0194033881d076637446cc91271c250ece0d3808300ca019c43e8dd31b361a6471543a59c3a16d40d3808300ca019c569804707660e94066854e874b18bc0d38ad3002a005c039887d1c3a057c94f85490ace17841e38d43074a2594556809d15d10ece31785871c1621f42b680271c3215ac1d98b568adb35746a68d511ac60ecc34c454f834e001c2a780270ada35522a7cad30106382c70c85371c3a18bc2da81a700ca019c023887d096e0c841d9857100f21cf4891862b21a6206431683950b3e1bd42a786571bbe369c094910e9afb0c642578d6ba16212dc19086f49aa715441c24d439c160ecc70c4aeb87e2436a569c1a700e6272e03480de90fb38740dac87d139606d40f78e18836b21f44e58d4315a635640d3806b03692b4e5698def03da36ba569c1ef03d236fa4e5c0011a7106d643e8d951bde07b46d785671ab2069c00381b5028e35fa43ecd7d1ab2069c0008d3910fa272c6c8487d95a6157c6be8d5910fa45ea569caeb000235f46ac8d39034e01ac0368065227e01dc56981a7008e35cc0f18d531ad6090c04091431bcd35ce6b98dca95d7000469c8321064e2bac2c282f505fe36466e781e31bc52bae6be8d59034e001c8c3855f0372005c0008d3906420c9c6c882ef15d60cac190806703aa44fc12f4d918336157c19384bd055e198492385a69ab301046ac4d7d800234e402b81e91bd134d61958321208248cc81c4d319a62372c6d781df1a6935662b38227036d2c7e03d8828800300046fe4aa981ae069a000c32b064212bc25e800110520174030806300be09646c98d951aca36640f281dd0476368c6c8913f236a42bc6d28d791b4e208e21783f108362ec2000c001103f001c01c81a68ffb058c0b2853f0a82008a000c00102320c84193882900c2208c2af8de90ffa0f046f947fd903e1ff40ee8056905303740d34823a55637bc4118dca8003159c00081b6903b161c3134001844e069c40e807b000120766f481a700c22aa2000c0010b591ff66eb81491af91d3e0b18165033a01bc01143e98aba00dc87090ce825706643a7862b038a030c09587228003000443e832b06320c840d3822f01be018412c8de9098212bc1f48e1d1ab235bc6e9820d04764aa458f40018002153606681a6836314140c1400190fa0cac18c8001045e06c2000c05d000106c60d88829102621f43178e1d1ab234e470580270a9a37a410687fc8a9b374c2be804d1c32350c1d9881d0a9920a603492ae836321f484b81b10c92017418c832b045e06c400391871bd235647118dd31b8608f441450ad83ce443a2a6c54d03ce167a84bc16502c236a603380d494231c1c58a487d90fa43fc0d3806500ce0c841938a110756425a508d0ff10fa069c033806900ba34e403280bd0c5e28445758d3f1b521932813cde91c4637d63938dd29b53069c023800702c60c640af84b7064212bc1938161032a0bfc180851d091e0bd4246811121260afc8c382011bd2388c3bf8dd29a7f12dc64fc32121112bae6f481e31ba529b60968aea942312dc195832104b60c9c25e81610c9a157c85d908905ea11945088d3f15a629b45188b87174a42b4575c6971b5129b60b0860b18aa29b464f8c2504d604b46ca4ad39bea078c6ee4a11957e28445758af315a62bb43059026a24b2bac55f80c1142143fe0d390ff00c2037a87fc0df034e017c43e8321064e01ec84bc64d0abe37ce85d82f505fd21f619583210c8a069c43e80df00c2018c03d82591bd238646b78dd31c160ebc8c54aa99c3207946e9487d834e16d443e8aa89a9708cc3164aa9834e1914034806700ba34e46a183c702be033403287c712ca2aa456c47c78f8e38626a1cd431b9607bc6ec4d4383c6)) (q (ReplayFast.packedGroup 6 0x38de1a68e0a9c6b024c0b44e339e0605a2717c6212155369e310861f1b4d38ae2f3822c9c4f1c7454e4e198bca4942709d03f2161372e38e8bc69b8f372c6e38d529c231c7468c4e0f8e3a345a705c5e30dc9381e58981bf1791380e0d08daa8b5f073c2d74df98daa07e419840d382c60a1c81940d181a603426fbc70f191d37d62298490816f041c05b4217842e37ce3c587629bdf02f41f64de79f6e1b647dd4de380d6075a277c4ef0985377e33f82ba9bbb040408380229bb319fc15e4dd78a0642f26e8c4e307c5060e81581829b9f0d2419282a50451372e0ed87ff00ce0fb26e4c7b920521fe46774dc7a0fe1ffc035818a9b8b04a40a84dc38126153a6dfc325062e0cac6c340d181a2008a6decc45024a294a6dac2890cc136ce02181b69b5f228c4528548926324c449985489b570a1c0114da7869240cc82482890a9136962718ad3084d1e4e3fc83650f25368e1e78c749b33356415f4d958c3a19326a1c6a31a85364e1a5815f050a36461b986d10d461a746c3d04922ae0cc26c1c35b06ae294a6bfc041230d35e61ac8d789afb019c81c4d7ba4760b326bcc357171935d614483309ae704b40be4d6d8a5e14ac3564d6b866241240fc85489ad306bc1164d65a0560dea6b1c0190285197632e85489ac301741f64d5f87960f0c031907083a701840e94d5d811a07fa6abc1ad0459355615083309aa714441ba86f89aa3042c0bb4d4d8c4215226a1c69d0a9134d620184269a5b0d6c0c14d218c3e46b25dac727148d2d5e1b68330963f07e42df4aeb8ee615ba574c12d09fe0602569c4b907c51ede2fe82468f1b1edc3c64abf83ea08aa55dc6170c361522218c05b08612ab61a1929c955301548a1446989e611a2536c4ff25491b2e19f921085a703a4169465580a643020aec6cb0ca902160ae80848fb30d0c3ec454f868e153a4e5c037235d259602d91e6907b15a4951483780be4402417c34524a520a62b181b884470104111481983ca20f2408c37d1f091ff6276927c8ff701bc40847d989ae4a823e9c4d71e064a823e5c10902ed1f1e26880f9068e05b23a7c50906de1bd23a6cfc102963cf2393c61d022d1b3685b81808d330c7c189822a8c4b13fc092818088d311a481d456f879e133c252408784b6097c04392208adb0d2490682b88a9f13640b7451f8bde1b9225ec3730c3a1bca1f6c37520450b3e2b2889e859b0b3c18482cc82ff140c846817e82af058c0b28156838f019406a4083810634e40e3805d1551071e1f6882900c6071c70583ad1c290fb60e3887d10520cac25b8321097a0584031807b00c2017c12c845d157e431c6ca8d93047635920e3c3ed038e018c41441c7838e0fb60418d38838f20a4705805d1ade21f41f681c706420184195805d04b205841d79124838f071c70c43ed963e0f1c0e3c083038e0f0469c41c7838e16b21d9c0370aba433a0e3c08310fa387419584b706420c9c25e86452112071c2c2858104b60ecc0d38d3900ba017c23282f507da4ac46f443ed82c228345658ac314da2aea1d9c08301ba34e20e3c0451c39020e0e3808307650fa61f88e0a81730fc431c8bb4810701cc04189cb034d020e06c8e1d06fa02e43a7808306560c8412c856f038e0eac04191b306fa02e43a78de925620c841958259038e0eac25b83271ba637dc7118f850df20bd46cd8e2b058e1bac5c741c78a9e071c70e851f1ab236d405c887d07da00ac03c873f20c2057c0b2856d07d1153e28f80d906fa02e43a7854f009a01246b4454f86420df405c874f0656096431287fd010638742c1887d22d6153a312c0831c3a0df405c874f10fa0cac190804700d209642a7856f8b0620ba2a7d149204d147e03981a7139621f46f481c7034e43440238015002e3874041855f00e6355c01380790e7a18ac06f80671ba21c9c70885b50c8a15fc28f41c7805a071a28fc6230a3e17c20e3c54f038e013c43e80d900f21cf48698d6f1efe388a2b6c201236202ea2a7c0830afe387432285b5038e157c19583210c4e03646a782588a4b005c878451f8b6a35f20e3ce1d010644fc027887d00f21cf4315873f034e37a404184c1096e12bc25e854f038e01ac2b6851f0a4a15d46b08d751b4a4794040872901c6381a2b6d0db1c460fc46b7454f809e01e439e862b034e019c6fa804f00f21cf486981a700ce153c1ca80650c5637748f08da48a9f15d42be8ddc838f0e2c6b992b123cd02e66f4800701060cac19081c70b0a02e42a7825f03ad153e003854d81b2069a05cc083038e161400381a71c3a157c2da86450171071e2a681c7000e069c70e80830abe21f42a780071ba20ec40128ddd1abe15d45758d688a9b071c00381a71c3a020c2af887d076615342a7c5b50c8a15fc05cc0b90b6a00340078319095e35ac311454d804a01340de80790e7a18ac81343b38762382a0e3c007034e020c1d99161009a160c020803f004a387443e8df7038e35ec03c83e90e7e1cf410090610c5646bc39383d9223a36320e3cdf7009a0104012887d1c3a01e439f873d20c218ac39381c722520e146de8e2f07b20fa4100911c838f010443e8e1d0a3e15740e38dc5046a0034007855f063212bc2da86450c4a35ac05cc5f1017217ca1d9c083076615342b6854f029a380a2a7c4bd000e387425b854e8adb020c00381a70766) (q (ReplayFast.packedGroup 6 0xf747f1520f8ebe1f62756c349241d282e5058eaca6a30ce419b833b13094d3e3b481809aab0aa46aa51198da20a1488c4f779eee4d3c0f081ed1cb94d3e72881e71ec13dde7bb8f9903be39ea9a6cf8d1cce079c7da534b88de11e463e53498cd2402a9a3c3dd1d554386032806721c14d1626584c918d94d0e81490bca6830d2c0af8daba09236ac1984faf847e08ec7d74fcf84863f3a99fc5370a5619fa756ca0f145e099450e4a1b9d5a083c7b64a0b943628341338a0a943709ac1388a1a9bbf0aec32b91df1bbd1d363a68e6a9ac700446b1424186ca056c120523386ea48ca99ec35d06b62a82974c15901fe4ba496a533b86ca1892123c265048d03a60b080e9031545ce3fe917324a1091e0f982468d0f496c34383e6a673139485c86e2a66f11d499ac12523ee1892967c66f259d090681487a70d5e05f412082c8a6671a242fe86f0a6270cc41688258a55b04947244e1382be384a6ded2ad1b794bf697e93129c2713b4709502386c2408a829c55f20a54c962b48680a60f4c949838c0aa64b19ac99240e981d20cc28f1c0190516478a929c37502be1b441a9925285cb0b8417d40e985ca03a2148c1b9002614bc148465da07e1974261532fa3f6496c36f523382c21b44824923281d303a4997533197fe11b4602532f8cbe0a42165c36105951f2e19f87caa407069457047cb89a6480a05ac4e7069e02d43e5532d82ee4724114532b83c23a22994c4fd07f615bc63a52f981ee4be2993c50f22554c963348bfea6470a049675321840a0a6211bc2370591435e2c690d6a63f03ec81e531d9f0a1a44811c76d0f56408a98dc1f3067a1caa811c28120454c660398152a26714dc8995317894242f298ac7a105390a5e3c4872b052e084a989c65b1a994c461a88330a61f0f4440e530d845216d42b385f0a59f0cfc96792d4a6170dd436881612092418c2ed9148a613138c21753078cde34026e2c09304511e9623a8dc48f3f0cfc0ac879f0f4a1abc39b849d0d950a5607b833f02b24b4c14c849d05294c1682a86caa5a70cfc07b92d30d954c0e96686e0a60303bc14c440b8816198297fc40b01d94bf62a1802105214bee3838bdca5f303ec4f8451f86a2147a967c0ff259d4bde2f186dea5eb0d5c1ae8c4ca5e704940a852f18e0e3032977c71d18114696374915e9eff198c8d2466d86de3dfa333c6670cda14a2976c5830a914bae3838a02a34b170436f4db986da469214ac7a30e89084614a821092cb016c6dc896484a3479c3b0408d84a20232974c75d0ec21abc3d1925e8407080c18852e786b60dea972c22925bb159c96e52e3839a0962970c28b06614b7e0208828a5bb00f40dc52db8ac608b296cc5c107cd4b5e3d0829aa5334a641bd52d5867e134c07f816c95d30d8457452d38ec21e8c14c523b82522f02165c12d09fe0b2c91d8180a5a3158434041f183e21aba967d05505394b36117822b259701048cc52c9808200fc15b52c78d221a4c6874d4d8c3e3532962c13507d94b0e3838c4ca583001c08852bf8576010c15c51e182e6478295ec50506d2060295dc34d0cf6139437341b186d206c24e5c3ab13953296243847f19494ae629b85a6a56f0e641e452b186ae0dea957c5630ac20af2956c12902462a52955c53d0a6a1ab2954c48b080241d2953c58f0d594a960cf819d04b5440e0e6910300ca0972754cfb71ed2083c75452a38696354408591e0a5430adc8ef81b6a2c71b548b1529d8802122c93ec4e3084d49e629a85f2a4bb04d409780229aeb1b4c6ba5221807e010415e51bd84be0964707c58b22a937de7078df7192135de2718d76811b02348de51c7a38e4882929d049248d33e623f8cf8a48f13b40af9251229216d408b523389d21b942ec91489bdf04646f740b789d60d2c05b52219a361c1c64851c78df6471a902c6932409484620484c2a41b365c39547b7837a1eda8fbc76d23cf1d640a851e581de40f2482c903120a008a8f0d1df23a20ada8efc2b70ad20aea8e3c71319252d5e1428b56a33b07cc8ce50ff89fe11b487f51bf8466342a8ddc4d50b8a1b6a8dcc771062146de42586eca36300ec08847f78b7217d20e1c4e90bc61b9a0e0c1c303821fda8d7c065027946a6287818aa2bf38448af51a58a1e04e40c5519d8c061e4a8b0c69307f611ac096843e9be737cc1085097a12e0bba708c7071c21431e288903e9f2715fc8634f6f8d260fec366c4ff0d993d7e8fb81549cdf134c8b04e4f9c9e3dbc7c98e6e9c9f393c0f381ed1ebd462e2d08648a2d7134c19c916181f205b202ec05d00c209628afd0db191d455e19282a70455452636791db022e14442c38e12a2870d2415a822702ed436e3818c929cb70d2415090da9c9f393c0f08e5aa26303e481e51298a7214fc3115041869206b48205127801e00840885125869219e42f586e0a24707bc0f18f98a1bf437c3b65031868e40c287fc3fb0d9943c6286926ea1d30ebc74050e1850a0baa86fc75902a5358602f8d60a1b7087c19850d180be04f2863c5810df143060df8f8ca16f0c9411450978b1e019c0eb507f881a130a152c2a5066141be3d3875ca08300e4114503b80c2456a813c06122a9369e1b98da6a047048c1654d5189ce35427c2c505217938d60778e349c1f1c4c7074dc78a220dd46e34e079c0e312a7bfc6a50df1) (ReplayFast.packedGroup 6 0x16ce07d80f712d115c656680f912c114a697c8ace897707ac7d8432fa0c6494426f81948653059c0ca432383c601348d393b481af035c70692ed1c36211c71486b30d8238b49e68e1681af0cbc06b8e1b064638a46f581ef03ca34ec7008dd522724362191cdeb03de34ec8578e0081af211c19485290ac6035c2b88e251bd635646ad8b4d1ae238a41918e011afa1ac471643239c5214a42b180d70ae238946f585c106520cb419184ad0da212ec6ea825b047a38048da8d8b085e106c5df8ba3116a1bac32840d78ac60cbc19486d5065a1b4c19184ad0976066c71089151c4a15d42d9877f0a9216042c28e2d1baa1a2c6ad8deb04b608f40f18d3b1c02035c85791b51ae238a44118d8a8d1706642aa86950f82434c392868b21d91dfe710800f230e0cb418d877e922b38842b186d5065a1b4c18d819b0afe152400791870eff08bc3bf8e00910f23c437d88f48eff12b436784bb236a4b2c6c5842f1c52106c36c89228ae31b5436786450be112d648a86fb122d0cbe2b88563096a0cbc294832903361dfc423d3251c01205e36986cf0cfd1dfe07786d50da612b436784bb085e38a44b2841b171e2c2444385c50a9216845834571896a0cbc0778529065212b436784bb0efe15a42178e1b0ae238a420d8b0915ee1714423477f9c3615c425a832f06521b4c3678deb0c7a1dfa25ac32f0a520ca436a86d30d9e066c71085670be218bc25a8e1b0ae21dfe423840f083619fc71444b58daa1b4c36786d1096a16842a488930df6225a328c6d50da61b3c0cd85630a9216042d085f120350cbe6c5832f1a52386a197cd8b065e37ac20786511c4215c48e48e290ab20ca431e859f102e41848ae86950efe34ea694d1b51c012e3e57c866915ed259636786d915e10cbe6c580431c020ab4197477f81ba356a34ac033278d19462b386131c010cbe8f88113015e0cba309c0430c2512d657986fb15e10ca625a8329076234ea194c3291c1914a625f84ad07ca35641f144b5896a00f441483292786386a25ac65106524f0c294805f002e0eac36a86d3096a12b425d819b1c36158c2a4869526b6380234ac52b21764332328c3ab232518160cc89648a53385c1d68e0c865f0cb418d81b30372159c117432986fa1b5419684bf0da60cbc25a8323095a1b44194819b27a215441dc85292706435c2a4856b0b121dfc023806d00d2018c1cf8d2b05ea098c6948d331a923514163824303322e2c5c48b8f0396181434a86508eff4f441dc83ab232634ea329c63703ca014c3bf4529a7a20ed41dc83ab0ad2159c295855105824654023806d00de018c6958d331a7a35046a38d290ae64f2c6a285b3048614a49e68d488a53066432982c70a5244bc0e553d1a5da386a9e7c06323254bb60cd856325d94e0e36a86d306fa4e0a9e6c6d30da2163422786a8a64b1b4c36782af26494f2e36a832d06461b442c491d704b218b29e4cc5d0e1e317a976c6d50da60df497653c787ba0e129e2c45123d94f0e1d78e0c876715f40ee86550f2a0eca867c20b219d3a961058ea49acf07ac10583b304fb359c13e505189c64144217424186b60cd4140837b04821ee29e0c50506ce1fe43058771236d4efe07c82511cdd4676060919c9b4f1b446d353bd824647dc85e52cb855e4b2a9ddc349206637e43135225885a10049dc8427094e48929dcc05f0f5d4ede05883e6a76b01340f18078a1db15f487653b3871a31e29d8c03703554ebe0d28f68a75b136c8528426a75703741f352c180c2075a74bc01325813a5674a86d91d2d4ea62e48ab6a74f05ac9d2c7df0a2d4e8e26e91370a39174626384f30ba240f2816c4db091240b29d0d03122ca06029cfc6cb22ca18929cec3730de54e6e2c183a0a35b17648d65219818248629ccc33f02d94e1603392b4a6ef1a3c221524786a6491a8b0c4ff22c14a9619c93769ae70d846b94d2183fa3482949c33f2525102e147840a9f9f0cac04185c1063208ba7d7c02b00ad021e95280868257014409547d386861f4a7c8c1eb03ba3e92779c45127093b6e9cc80ba9daf3e4476b8ef3047a3b6a7c8cfaf1f9e3e429ccc01902214e5e1a1816ea72b0c4c177537786864dda9c9c011000e02ea9c8c7d9165d4e3e73581df1f1d4e3627b84f909e62a6a9c5ce6b07623efa9c4c35b0c494e1e6ef82eea70b01b41d353838b2215229c0c54b08b507b60f681df1f493a4e1d78e749d07400c7418e92a6ff0d34373537d863a0c4c15c40e781ce04429bdc1dd03d239829b8c19b26e14de627686e6a6ef0d1c5a44d5186963542871c40521c54d661449358a6eb07a402b4b5782c22d5a9a6c5e5257539ee73d934ca6e70ce40b7500387720ec48015371833e08aa741c3af1d054dbe26484c718c94db63828c60a68f4d1c7e2536b8416082475e512d8aca44b42fc53698996131c641536781f205428abc34922ad4d961a182710fa54d8e71d912387ba3a2a7b6c34d250e1b9a736cf6d1f22077c7364e7ba24639ec0f28e5c9cf7448c73d507f850e41fa693c52f1a4d41fe194828920fd4d861a58e0305760ae40cd8ddca6b70ab49ad535f815a008a871c28721c54d762b391e880eb14ac03a4ac99592099c55b535b855e10ba9acc6751ec5482621482b5084d108e2119208a6af0af415d8349036d35ae1a48d6aa6ab226c13288b0a6a7))))) (q (q (q (ReplayFast.packedGroup 6 0x172448543f7a2520fdc6a0853890bf02f404980de87ef217c1c0871b07ed217e1fb912908c6146c3598de90c7e020a360c4df0d6514e643c838087ef44a4360838110be118c23385fd0a7e14e4313891309ea07d41b984cd0da21c4428b893f1006201445e83510fba1d7c48383cf07ee02f412c8905012605bc19c88ec920b14e42988017001e069c8c082288d8344a4231853f0a72189c0fa837311f6036412c8509002e1b0437a90391bf923ee28486d1002e069c28d903e91af10ec7a9446388c614e4298837d0b4e0f0a43cc71f10f1118e431838108c61c6c47d48c3899a1f7a45cc339277d22369d292d491070a1495048679cde03e47af46eb86e61baa39ac71f0e6920262428516897712ec7f04735910621bc46e88c311720584446886708ce13d428a871111e234f408b91db11b217f41e788d7017a0fdc39a88090a2d235e6fa83ec91730584482888c910722e446188830a2a1efc1a688e111ae119c6ea891a91af0df4231886711ae418c1e283c30bca11e48f5868b1139230e26584c911e234f446c488391060c042428fde910722e44618531001e119c48d84a7110606e402b81a5115e227248dc8dd09ea49d445989118ed21fe2482c4e5117123a607d93bc8fbf145c3ef92928ed31da428b48c986ca4e7a45cc71111e1229609493be912f03dc0a8488d8da2431a439c5e324a12176269866f2079151e1a885e50dc10e062a3885d11d222941c08339001e008400e8017112e35f469e890509ae05b43af87bb06f621cc45c826b111922be1a8921e90e723a4457854710ba23a445283810672003c010801d002e225c6be8d3d120a135c0b6875d205249d4393850d10e6189449448a59266225a2a3c547119223a46be889724a21794007853103762294446830111a706941388f688a8f23a46be87bf123611fc0078021003a005c4888905114e151c383893b248e14344398929092204fc0928da111a534f62748d489a574b54916841c95d711f403b8154957f4e2409291f692670d641ae835b117224ec3938872924707cc3c9c0c10f2524461bf84eb11f302c41f248d38a1a24442a18928912f24cc38e88e88dd7187412f44978bca2afa1c0c89715d60e042ca80ef06fa234c48d80fb11920d2c0bb80dd078e23e424b86ea91a723a449180ef070216541be83531a5605dc06e83c711f20c0469e4381912e234c0778381123603ec464834b01ba05dc575cdeb11d1150e281815b07f62bac9c4438191a603bc1c084e7085e14c42a180dd1c0205dc1a98680912f23a442e80f7112e232270dc4eb016205da469c8d3111924c638e893091a70df44698463078a23e249bc35302ed234e469837d126e4a0c47c493786fa0f1a469c5390a62008400b85ab11a624dc46480f701f6217448d848b125206341808873027e4ab249bc0ef1c5a21744748e1b0e2624dc69588a71bab143424848d391a63754714885d1c5b225c4744e298a62150c70084910cfe229c2868e1b915e23a2700c67b1af937560a385310a7216ac0108017001e150c46481b90d0a03dc245885d031a0c0409f8f3103d23cea469c0ef0702234c46480f701f6217448d84e7085d234e0778531001e234c1428dd5057e23a40db889710ba02bc0bb8deb89da248a44bc0ef112e34ac4914dd5869a35f2469c0ef0a62003c469834905fe06dc15e48d385fe14e400b88d3028e14c42d580ef0042150c15d8dd5091624a40a186ad0d263d326eac147002e246c44b841b10ba3d2c0c6907c9afb24dc38988e89a7b0ee47494d2b870219ec272842e92471c4c49b490d9c720ec475748fd85021a4c16548e59ee23d9c0f18e58917b0dfc2f780b320ad22be383893a914f1b3c0af84ed207d225e07c891a912703e49d348798e3623b2433c86710aa139c27688f111c2218c47485310a8619fc23c934890cf218c474871111e21394470847911c2059c89380f91e41218e29885430326218c42a886709be136c478912711c219fc334847f01f23cb2433c19310c60dfc47e837d1a7a0f1406e906911b2005c0d388550d6623d4433876b0ebe1f6444e92390df623c2433c19310c60644437801711fa0df41e280dd034e1acc47a836911ba14040c08625023234ac47248639a7a219c284851d09b625944318713067249d4449892310f222f4737826b1e0521e61aa83592112187445e48638e26218a433cd3d1ab6137c91c88a71a9221e4383886690f31c1c44b88af10f22434138835b0fa5356e3838713128d35261bf92769a8f135c9cf4d3d9a7a14e429885a6914f137c367837f0702229a48bc9170e0e23726a2cfa907e23b526a0c15f09c21aca69ec37d078623f269dc85f0e16219a47ec46311fa235a47fc50708b523f623188fd0e0e23fa47ec4630a12147426f871311f9259626f8f88914f05844b248a19142241c2e688a6914317142e388a09a570df41c0850708b934a637f88f0971f155c8674463801e005c23186ea969b137c57bc5070a3925a606d8ee692cb142c261496184123b0a48ac3b72005211e28684c28dd71bac42348b5876a3a12423ce8706fa0ec47fb482389ba4a323bfc20907651bae1db837d0dd51c961dc90e88dd70eb474046c18a361ace3688509207d1a5628491348d17037475c805704123f02328c2d72229173e29585350be9148e32a85230b9d) (ReplayFast.packedGroup 6 0x3d864518267116d24e638f870712713c5627492f69e0b099c3e94ec98c3a096a761c50709121472728c4891ca1246638f89189d67048c6c94e7388ea2afa121c243047e3e3a732c19d033e0dc47594df18e261c7449e48618e26218249ac4751255231636883752091216638f87131269214642888591189373638f8d789b83437c95e493791ce1c1447948d189da24da438c8d110e222dc09182671e751cd6316864a8bf306740cd85f91be236c40f08dcc8bf306740cd87350bf23702472c8e5119619bc49048e58cd619a446241df91ca39947ca81df1ce53ace06782589d5f3de47db82091d65213e00f800d021e067475781a5109e3b247858f0507663c52757c19b00ad3a4e47d8e859cce077c7c64e6583d20774732485981ee216234bc697101939661ad835d10ed229623688a49ca3136c57b485181f203ec4284e399c8a0ec478f47f582b6140c3fa489989be44d42f192428feb0f3c3fa484f913203dc42748958e0e1c7c44a888b1c5b142493a4e2989f214142818cf29c4b1c1c4564e2386260baa2dfc71f0e2223ba255c5d30956422425384b320c60c5c2df44ab86260c7c83184ab0b7d383649390a29c071a846c84e018c3a1be26facf451e2e051c73b489f84be227c12c4deb84a240c26eec46b1edd376e3898c1e9b0f361c3ae41fd83fa46b26eac1931892370e38f8c1e9b7f15848354db7881204c422f4dab8d421a6c2a4437f83ea0dfa6d3c1f520ee0dfe12c904706fe08a26c9c47f277d364628686f09b1f0d6c6c6d1f70301362e251843c9b130d343714d87a0521fe26bec50909be1bd46a090889ae348643fc4d2b89a603fc6954d6f824a43fa6b5c2f30fe20f0a0e9c2dd03a5089610f8225066135966b286fd0e162b926b2cb1b0e2e2b9a6adcae316321c0458b4d4d8b02197c2a44d49841a02826a1d35d07cd35062c390630b6a218a69ec069074534ee2da85890a9134de27c934f0a2d34ce35691190d51022e2db808b07ad003e007902e9a53003c9b04c9f801e35aa5e2c00f1ed92ece0078e0296bf003c6d54abb801e4d02554c00f2671251e0078ddc9287003c92e493f801e3532068c00f01a124ee0078da69267003c6c34929801e36fa493c00f1a85247e007924a9237003c6c84917801e364a043c00f010d055e0078156913f003c44f42cf801e0b3a489c00f2491243e0078aba920f003c9484905801e4a2210dc00f04352386007929e91bb003c94348a7801e4912443c00f246121e600790f290df003c85c4863801e42c22a4c00f0a91008e007802290af010c8c148558b0a409a39ac0d703d607946d646b3a6361eea2fcc1eb03ba376a191c02706450c6e06b832d097e0c6c25686cf07ca36da2d9c1dd03d234ca2b8c0d71b9a36c40ef8d368a9b15342b88bc30bfe2f122b8c60b0c06344a2a6cced17661804674453f8a561aa20b5c0f902d514c6007836b03ea0a1412980d302ca3f3c964802321c24b8a289c347013a413225ac325062e0ada231c081155108560d2821487ef003c053935e8147003c05480a287d316cc2b8438184e209dc5af4017a696005a1bfc00f0ace227a1bec00b22210086382871f18dd007680383dd1d71005e63f846d190d003e0078191110d003e00788790702218c28d85190d65003e0078017003a12242318380803b218c44340178042007400b851b0a3221bc367903f0a9a0fa448b402190c600761c081950a260072007c855001e1cd41c0401d914e0fda007c855003a14fc298837f10c6146c28c86b3001e40fc36784b500420364325890507ca17e2010c01d06f9003e010800f0326044400b854d07d2215c48780f91b111ace00e86b290ab007442a888710c6146c28c86b3993e1aca443c87907012156010800f110e218c0c9851b0a32044442a88dd1a76241c07c870b123d23766c58d89207d2156010800f02220074470885511ba03e46c68d8f207d242e1b89200920f03e449348f58a121bc2476c7bf0921237647688f50bfe237243cc73510f123c61b7908891b302bc11448bd868639ba443c887070122ce7bc8e7d03d23eda455c3690c4922863479020913b420446c81eb03ba3e62443c71b0e0a250a411c20f04123f12126c24d0ca10df61be8e2507e235c21bec37d1c190fa600e837d1ade0fa471143eb80ae4dec9c7401d91420e040c983eb003a22841c088231a7a13742e080830d6621be6ad8886803b22f442a88a107020fac00e861d116623740c8886f0ff21dac3af889d247223c46e188aa803b22f447a86fb003a23c245ec8bd003a356a482c8630a36036400b81a7207e0c6c19680d704510076450838110c6146428d83eb002e003c00e86cf247240fc05d81a691f73d847b481e31ca123667c681e11f6922f6007801d117a02ec1f588a107021424431851b03220374359832106320cac0418d390dea1704327822b1bfa46d48bb879c917b22841c088ab91f6218a450c3eb0e6b1cd42314893822a05da360cd65271117ce7f083af1fad14e623d889288c71c7c38288f487ef0fdc4a3871911e90fde3868d2887d717cc1fb912908c6003c1bf801d0a72350436083eb21ca02ea360c4df0d820c64831489d90aa22743ec88d88be70fdc29f85310be6170489488790702020c36043eb8da2142428d853f0a6217cc1bf903f07d63874450893f1156)) (q (ReplayFast.packedGroup 6 0x16fc0d08ec90d9e21340ce800d033e00540cd801b04aa227418082ff00fe0d343278b5700022d7c88c8355120612342fc8707057a22b22fcc1a11d9216fc0ce884d0336095444e83010f7e0bfc0cf834d0c9e000488c890308ce01cc44d819310a60d0c433892484ab14ec29982548b7f213447d81a11d920aac0ce819b109a34c40cf830105fe0d3488c8e25001a06843678ec9109a0c041a6819f002a06740cd8d3100362d7c1aa82ff22321efc155862f04e2240c0c9890110c90af619b884d04e221dc360892c855706740cd884d1a620684367853b0a6600340cf80150036226c47d830105fe1efc1a68b5f16ae237c88c910506d60b64436847f1162099472782ab120616ac246887f11c604947a042ab909a06740cd8e6c83bf213448188cb11021c7c9aa41a1926206842df88cf11de0674426819b113a14ec29985ab21fe222c0ef88df0cd211fc7f741a18556213429d8533001a067c00a85450342066c00d89310da216fc6f888cb05fe0c041b78abb10a222c4132889b0eca06d464f42ab8bf20af418082ab05fe24c4426819d002a066c82481a701ba34c22fcc2bd033a21340cd889d0a7614cc2df893121fe003400f892b02290af62fc884d0a7614cc0ce819b0b7e24c4430889d057a222c87f88e51f750af6426819d0336227444582bc90c30bfc170874e8bf32134299819d001a067c00a85450342066c00d8875113a393c2fc80730b7e24c4284888900fe0bfc694874f0d4a0dbc33f8f6f15760afc233886110a20ccc43388de911321340cd819d0602227243ac88910ea213429d85330b560f0447d4875909a14ec29981a10336222c2df89310b5643fc24681df060221d41a582be91132224787888b1fa210b420d88bb11bd2226444888b0d7e3c4a447c4e10a39222e29d85330a8a16fc49890ff0cfd222635f853b0a6615142df893121fe19fc0a48f3e910b141c83848819ec2239a43fc8f30d1e238a43dc87b1cb2399445f487b91e60da41b3886d1cca22c2426c881109a0644445486981ee3c2a426c88110d20d6c4488939109a0ce4445888f112a3b2443f887b04ce0dec3e987b9110a40a47058f1527120d347b388889273064c445c71f11152246448888112721c640c9888a9273220444888510e32222a49bc34d0d0924c6879894511dd233e0c98850918321b4467819b11c6015c0d288c10f7e247446f4903927224da451c71f0a8214ec29985451261216e42d88a30fa6240a10bc09d042e1f62430c86110a5371629d8533033a066c2d38dc4a0931b441b790489be337c4475870f11dd43ce4a286fb11e534a626d90f2925714cc00680150a8a006c33f8d2912553dbe29d8d5e9d0b0d2488c492591be1c1c492485986e23dda2dfc5bf10b2239a47dc19d033623ec7b78e84a293010c21647cf8f9e4e02897d23724d61bc2894c64d0b6a193a893c1ad1765038e07180510e4500160288081000941d61459268825704ac3ba4e35896612c48618e3520e9129626a83cf094944562729106a2230d4c9bc51078ac2157c36f50ff8a12136c2d590f3891e1472876c2af233143a600580070285438601e918c85a30b7416880eca1b3058c4538fcea1af1c3c5714b1ba1ae2b9c3898b1aa1af1bec3838ae4897712ec02b4da786d607d412c81cd0d9e0d446d388a702c64b826d3c3510d9e0dac0fa8fcf213e369a73ccf19028e39e2867c36b064a0a3444f482390463aaa866c4fd26ed40b6462902c844b035c112491d86c224720b5c4d302d5144e26b851290af035c42b485d81fe2172863c269233942e606b919ea163035c8c14d4d83423532829c64520a536de2878db69c030dcc70050818aba4ec283fc561220d24a618f8928936b035c8c443e19baa26d2045c3e1011536b606b8dac9a5f035c6974db181ae36c20bac2ab02ea044a83ec34325d10a5e19e8296838306640e04e138d9e384a82bc36b262541362b18d4ea07f058c8f1503d83424bf281cc34f265940be1a591e0a05b05848a44327864e41fa813c3612639396e06b8e5a9aab035c6aa502186a24c2a494c32d1251400e28690ab03fa36aa7ccc50d1b561bd27cac40508513de61a58e1a9d930d447644e2b816638aa0efc8df11de14cc0ce854503360f0433f866903bd3dde36793109ee30dcc19848d9869e23627b7c19d0336397647d81dd03d239727b6c70311e53b262f29370919706740cf88ca892f0d4424b4dd99e0605ba6e2c2ff1eed22fe1ae8359117d223e38e888e92830dac17a48658e0e219249ac7070e3a2502490c33909ae05b2465c3731d91214643a88cb10a22484495c533001a007c2a2819b02223762428c8cb10ea14cc006801f0a8a1a04087902d11ca2142490cf6d12892426933851c919721d44a2823305fd22ee389892090eb1c4c43a485190a23c7243ac875119624ac430893501ee2afc7b748a987f634aa43ac92b128a21844548349118a21d445d8909127b1d7481493889213242426b8339033e066c6e2816e917722a41a4819f033602cc11448a9928a22a449e892b10c20ce46f88e2d11760d647b8493d84ea099c49e8e2d11753dc61bd87b920524e247b7c19110e92516383871312893db626d84891f113776133837a918b0584462491d82463772480c3390fa60dec3dd875f22d6247470589009ecf14cc2a28e510d09) (ReplayFast.packedGroup 6 0x18cc31e9010a3eb47d411652119e423a1c0a38f50a40339ac73081e51d1147ee1178567045147e66fc819aa3ef1c4463651eb8e2229a28f1c4ab10c2066c30c8d9086830d0419f89c6911b1c4463c47218e222e7a38cc71117c111de266847711191c3614080f705391c2638f87088dff1bfc390870d0e32347238acbdf190227144938c1e8e131c6c3888c948dff1c5437f870919291c5664b871519314786382871b192d306660c8c150706304a8e8c50d24e942ae28685db0bd624ec43090aa95a712a456951c78a8e12ac480827ca35b444c86251a790c236428cfc67d24f944ae200845b00da44aa8cec35706b22e228ccc50f06ea1bd408b91250c2a21828cbc4e910a14656337849f1a55464e2df886c8997132c26689c6a313133426389bea307106c787510b889e442a42cc1f510b146060b19210a2bb07e41174f718da207d47b8514ba1063e8a8a4ce771f2e078c7d8510b9aa6475c1f651058bb6461488850ff9276021a879c81d2111436609d81330045427e4099022a0df442c5f0866917b141b61ba85d70bc221ba824c4a9232d408e14282f48a4b1a9c34f8524883b19a420e42a581ae0a92392c7252505224e2548409112503461b880d08cc3101c3305003803210248fc4f99801204544684f878bd61a127b7c5e5208d3db61458f76859306fc1644f6787ae484a7b1c54909793d86009800702293d0e3448be699f3121467c4f418a76192a5bac70716e925060e789409c6703dc7194f3f891e0f12789c7071a253b267c381cf126508463c4833506b207cc108931a9cdb0a2c0114e658bd6176c0cd4e598c06488a727c70f19110b9e173865f254d38963fc8c729b4b123c6d24e138da6427a706c54923b52ff607b80f917f937c61b081231bdb03e49d04dc5878616346af4daf89b21b2a6d5c5e707cd369e1af880c9b33140c6734225a08e08a41bf828d044935f60918d36846f1dac3b6872b0f5608da6b2c5031a61356e1a888529a8306fc69dc26b1f1934c630180c10ff2422c9114be7a04642f2178c30105e1050e0358142978b161c367881d27760a1495541b3836647ec8a44abb89c60fdc83649398b1a24e2554c86111f529de42d886308b52736286840109ca1b3c36f90630cee0c4c18c886f252a42224a3c5810c9925162b0864e9287168c327493f89ca067c36f4939a0e20ea403483ec926b139437186df062a17a42ec854910ca3d8c2df4931897a1874351869d057a192a496c36f0d3a1be2495c4071b69249e14092ce8957185425548f39aa6100428883ed11e6117a492c0cf07d903a607491da923f03bc4684919869e02bc0bb49138a1e14cc0c5490f83f207dc8fc490790c221bc6c883730b12189a482c40109ce19ec085842e920749443fe85d3033e240630c8e0291f7143420083750a66354c0c5932711e7119424591d691df032c063802291d706fc16648e78c161bb2472c6632481238e2e086632221238619c8f030d95237e190831910a5237626f851c91b719bc69548cfa45a39ba466c5c12221232e3b98180918f1a4c1b0812d0d9923163f98773115523061b78852917f471c38f91c70e221c1464c48bb843a3552068c0d1031522de95d867b1b3122c614291d1057d22b6365906f1019229e2ec819a914701a4405489b89be1b9a411d36b104522568749120912310e4445c4351e8522260218828910f064453b48819e863d3421a8f4690ff21fc07b80fb139921fe4cd80f917cd21ee6b28d5a838b08ec02981c490ef15942db819a90eb07ac0d440018002369a438c00121b121be0008f9890db0004801486580023832431c0011a7521860008daa90b700046a04853800235f2298c0010a61028e00080a287ef00041fb400f8002003a428c00117891976000865c909f0004554484d8002251a36ec0011c2517e600089428b7f000449f40d1800203422a4c001124d1516000891e8a830004489453b8002243a299c001120d0af600089048437000410d42ab8002238213ec00111b9077e00088a683430004443419f800221ba0cec00110c5066e000854880470004011401f844a06da00dd14b0dc5005618a86dd0cc100368ee820904f9000600a800d0342213429d8533033a067c0cd85a7113a0c0417f893511460d3488c84df20c600046984015802a006c42680dd034e003447581a10a7614cc0ce819f0336169c7b682bd1139006e00d819d03362134698800d11d6067c6e282ab06020d2488c8f6c80370034426853b0a6606740cd85a7113900360d0800d0036077c2a08191003d15060cf890311ce12147d98ded057b0c0417f834d2231007e0d08ec9001a007c458886d03be226c00d896511e6236c12ac60b1245007e42685bf03423b24006889b003606740cf88cb1206137c00f41df909a16fc0d08ec9001a226c00d819d033e09940ef88b109be064400fc51d01b6141c12c836b11810036383801b0b7e068400f834d06a63b24426819d001a00540cd871f00fe0c0444e83bf01b6213c46389651199007e38f801b0342007c43d835912ca232c45b401f8e3e0684705801b1d92150429d8533002a007c2a2825512ca232c46281df1b5e216c0af82bd20920be409e8870857b068400d89651d92077c0cf87bf123211fc7d9911905fd095600d81a11d92240c45684df0322147428382bc8037))) (q (q (ReplayFast.packedGroup 6 0x1e84401902925b62d2c242810917c6498c57352db86d649442e985dd253e0d4c27692bd0362046405e825d219e073c4588301033a0bba2f8c34f015e411c51f85f083a3074412e4a3f869e07d405791fa8b5f0dac0af834f03ea02bc82391fb1c26150429d85ae923f4c04468410986a613b41b5815f050a22c48b1810910a20af4203869f147d04261b5861b0d4e097481180cd123d040e0848103259703240668022844b0dac0af834f03ea02bc1129076a59313b492885cf0cd939b61b5815f03ea00047bb80b50192033473652bb990a0e0c63052ad8d3e0af442848b18d9e057c1a9836b050a0cc40fd916309da073c0e6885104fa477c42685dd11614a9e0e6825ca53f02bc7b751e186760ce44ac50ff8e3e299a3b2c3730a1a49bc37a869b0c421b3c0fa83510eca399498150ab8e3e47823b2c35106e607d406990ab095e020c7e785c101561d943738087035e19cc2df50ab86e607d485591910eca02ac0d790fea52b1c1438f8a6a9bf737ec4e4473989921ce43df8705252a4e943ec8b4b22d62dc239cc4c90e0a4a549d28738a52b1c7c4e4447b89f211ea59cc803100a40a43af90bd167149de00080d91edd1ce636587d91659091e1af81bf048d09a613481f306ca0f3c3018738801b003402b510ba74a1f62776c1231b193b569a1875c9ad303dc9de42c5858a092a23dc47b11d1090e2f08d68801b3ae40068fc0847b3bb41218ed9047a3b526f1c58b1bc542ce06f807103bd2ce61f087d91671117622e845a9f5316843264a3f84fa36d251aca350bfe28fa776cfc71f5208ec77642c5858a0c42446c71f111922de1a688b6894b1b1c252401f8ace007a386c45122150ace19f870c854b0acc15248758aa621d234bc3630d2d37de3848df68dff1bfc8594341866a0d027b7c3511edd174623885d08d2f04a434b4531869214c26b3c63d1acd1b761a986dc94670d641ad8a329bff0d641ad8a3a9afb12ac1a6866d04fa12a437085dd057a21846da49e386760ce44f14b3f8fb22cfa336c34d04fa1b8a0b5c71f0cda05ac5c98a2f09924a1c1198b8506c235f2336c71f0cda4d140b5851523d622fc1b282331afa1abe3888c208cdb1abc336870518de132427c8485252a145a6fdc7d9169519b611986af06ca37ec9358c15090a048c3368d369bf71abc0b58dfa9afb12146be4dfb890a1324119836509f234dc28b8123100640a493b46af82d61abc3828a6a8d5f05ac52e8233149a0d7c26484850e36299c82787fd24a238642b28a1d23c607cc48986730a2e290417d880305020cf46fd8dff0d5d4a5640190290ff231ea948c0af1aa1247e08c813302a2028c48f528d83ee07e41eb466d899a4dbc48189ba820f057c1b786a50a1a19b436882852232041c08093bb10f2162c09d9022a4ef29343fc8c16922713d427c8a5e8a731f643658b2484c34e444d4416b8e3e05aa118d1db0d361a8408b837502c20d44489853920423994370826109ca16f48c28df9054e08c229cc91306ea12ac93b85470ad221ba0b5c18d02d622340b591f702d614e424284f5268a145c402875f251346643ec8aa98e222d2229cc16b0a2a22fc242816b268a1c2427a8517100a1d7c29c9199268a1b2c38c453992262aa429c491386ea02ac05280d912252aa61a4906d24ee08bc0d681af03ee07e4554453982d614e493ec711190514e69a2853923331c444e34539869241b41ba8539012649dc11781af0fbf07e4437416b831a05ac4dd8c6324fa13d426684850a2e1f7c4028bd50ebe00848cc8b3d0f7e22f4632527da4d605ae0b5898924fa4a1e3828ba0a4fb2e5427a84c9090a145c402875f0fb22c743ef8b7f2332471e38d8b9c82d749f48e3816b05ab1c144e4416b82c24a1c1b681391b7202f406580d924ce121426484f50a2e1f7c40188050fba1d7c7c887d90bfa182c5f18b4b069a4d342f28c85045a19240b581ad035e42c49a982d520454a1e24284c924ce13d428b87df100a1d7c3ec870518462f8c5a5934d0bca32140b583dd15ce0bfc0ea81bf1f3549f68f091c786ea49f4255823323b621bc35085dd127e4a0c8e389bd182e31c44938bd6a5070d3433c86e0a38f0dd4255886f0bba476c350893f090a045c2fe8689099213d428b8803100a201c3ee87a70ebe1d647c880bd07da046411991c713520b340df8962a38f1b2c3ec91c726ce2d028e3d1c702a22f6607c8bd8a4fb476c08b86a121aa273493e871b18ed49f624281170bfa132427a85171006201c3ee87591f2202f41f681190e3627149b38c80a4ef41b4116526b8e3631aa934c60118ed499e3828c7aa4bb3ff41d79010a3bf213446841bb8376010c02088d0a37b21348ef4291852246f2925c1390d4a23ca25ac03d007612d4820524983c2015a923c615033507560ea92370b0a191a922ce6b1e7a051c78642d58d3e1a9c16a4f9189ea488a449c879045107867c88f8f03c23f0a130c629103a0982230c46108b6444c2008892a3f3418c37084e525090b5616a91f8908f1b4442352438abe4b6a920c3990b02118289bc4a7226d48c619280ed10f1457686a915ca43f14343365219811e49fa909c1f70121460e01d8428a2bb4574313445d83b611728a7c39b00e141d611791fb0be1405e09990749fa3460c7e846338a56453a318c6310c66403c31b90168c67) (ReplayFast.packedGroup 6 0x11c44f7812904a21c7c5ea49ef8e3e30520b5cbed001a413c39c84cd026a27bc60c816b09e611c49d24bed826a2fb269bc26b253223aa0b5c71f02d5306638f8c6697db1c7c8fb4469a3b611a4356473b824a094612886ca8937126c39d4a51825204945284b3f895619b448bc52b122d2ce616e90e28f6f0dbc37c87b705e927be255811723b618644edc69d0a920af4941499d93de267407d89da93df03dc07c8bec922f18644324913a2ca22f2403c3610d261b32171c2e30eb905ae0b589ba8e7304d401045f5866a0dea09ac71f0269174601f8eda85fb40ac0a1c33706b2377209ac135031a098209ac71b028604d4264800d138a32245a384f308e2442a0a1c71b05fa098409a800d191211c48558c892042139464083fb022e476c1ba89c502c2236c5ef814317890b8e3f6924c84c304d4130871b14cd098609a8261209e0bf492887fd0aca0d4c0af800d0ba217d42dc85b50e363224092847109f21b4426485171a6e200c59c835506ca40a48518331173a29b417190448ba31c6c09a904f05fa003464487fd0cc6132405788d101de04942388d370ba20d941b08c81173a39b460f453986fa43f217ec1350e11098609a90aa84a303dc1284135826a1ce417e8801001a1ce417e8485026a494c8ed81170c32185439384c912261ab4234834d100e13cc28b8803100a1e9c3af853904c24bcc4cc4913890a132434e8549057a24fc941880709e6145c402875f0fca14e44cc929b137d201e63984f52529200608b86190c2a476c2f28547246a24fc32b89450d09197e59f89bc826b1ce417e800d23b61a2408b86190bfa1c9c2648485111a13d428b8803100a201c3ee87a70ebe1f943ac8f91017a0fb408c818d251204d435686af0cae197c976871906924aec8b682bb01de1e9209ac1170c2a476c2a48135025e077c121926b205a1c62234c1170c2a1c9c8ed837502c21b4432b865f0a8e0cc40ff8d5d13dd0bf639c800d0a2a413c4898f9908e2200425584ed24a21efc476866d0bba1864432814125ae367c6d0891709e6132452f8a61149a1a4c1e783fb05fa11a248bc91725ee0a3460c491789920d8469b4801801a1ce482789131f3240fc30e84bd08e213cc1a5815f0da213248f581250a2e34dc401836120521abc53686dd050a245c05e81fb1002440c8de503f801a1ce481f8912a5ef132497b8b84a07f4bf47cc4fa9909a05da7ccc51514c64c0c0a08c1b02461c4464588ed090a3d42489c00d0e72413c4898f9909e63ea497e84bd0d121c643578be723d53ea696b884f828211c428a835309560bec7a38491092a213c30c8fa89f33244c23884f309923e6430e84bd12621a2444691eb024a145c40190290fda29b422180bd07e209741748f569f330dbc0af86d125fa3864255835324a21774709c8650c3240fc42782bd1c26451c7cc81fea5fb11c4264872125fa47aa489ca6317b613e49818c1b17ce1a2425e8912a6074aec4988913890a244a96bc129024a2932489c9130992298c639891117314aee3888c8aa52b27044618bdaa1d705144a285488e731ce40c6800d271a1c1494a93031a46003498084851ec61ce492885d30ffa43ac5f187bf04fa04942648d3706ca2e8414692baa1d71ff433184c9067a049496b81a521d54b5e28b8d37100a0c2496b4739801a4c0c7b1930109e611c439c5303801a4c047b188af09ca151c33185e524a21c144e48c8501f21742980c70519194bf609292f786ca34da7b1c515117d289e5138271142d369e2558f630bba418a5fed2ab2739050e1ba81610da207d406980cf04a60fb40a1825893df358c1f648b78252369a085c285021622dc6a849a197fa268407d89ee820b4ba408242c986be0b2291ac5470956476c08b858704f91bae368837301a607d41a486eb246a032443881df07122d7a979c1290d264bb6949880d06be2622082c6d106922d5c0fb836f050a05846fc8105057e19d433e8c9f0a9218646a94105821a04142fc88ef07d94ba6368834916ae07dc1b7828502c237e40d781ad0a9217e46a9909f07d94b8e0fc8548a53719bc98f502da52646641a884ab0bca40b437084e50cc64c7c4df526b93821b2c5ed4aad866e0cd45964979864a0c5c15d491f88e24bca10ac33d04e6069410a821301260c3448f421584e608520b5c6cb17a90036006816b0042143493a88098e3e49aa3b2c337067225e238ad31901bd0036006816b10120dc406791a9031a36e428a90ab1bee476c08b87650d36114c22a85bf0e364a6c95387152506170496d8aad25c31c7c4e252db8e3e31da38ac71f0e294a9e38f8b46a537139494d89cc901305ac006818d23a24a9c382871f0402132427b8dfb0ebe201440452a786e2033c8d4813702621c1438f91d10a2a2d2c95388be89ef13d427b8c7aa54f077c7b7528b819a4a9a933c0a323bd43ae38f8ae69a471c1438f8b4a8dbb0dac875400d82d61454827800d0a1a0dcc8e890f10dea37dc30f86210db90036006929509f21324404428d8c363ea2006d0ab209e4a5438f8803205213e485e800d02131c14611400d82d60dac28a88bf24a2174c2ee85c10ffa4a7c1a984ed0d9e18bc40287d502be499c945809311a2348c084853b0c8a216c146801b090a07ec12783d724920bd4226800c8213234407787fd0cc64a7c4038759100a)) (q (ReplayFast.packedGroup 6 0x4ef43b587a10d6a0a7210ac09b17ba0ca404d8a6504c6270c11983531c3603bc19e8c87024a11d40a887570f121e8410a8ae084c7026c5a2809b04c64c4c63442638136270c04d8a6504c62f746348c1d22e631d4134850317362f9c344939c84c7026c10289c304660dbc367815f06a645cc92887fd273a173c2b291d30ce2246c49482e704b508169168c6881371c742de809b0e3a2ddc1318cd5040a31241748a9d019e06341f689ff023218246908c088c1305641ab8337050203dc8ed8689101a22b43d487ab093a1d7c3d08745264205a2303c357066e0dec4ef87ba85d333bc281837325fa342c28682970dea3d0c60442058e3a098c66a809b040a0ba454e42058e3a098c66a809b0c0e46fc73980f90409181e38e826319aa27fc1a98e1b01de39cc8df420599fe049e43689350bb217a433885bf10c9026e38e809b18922ddc5e3934106b20cdc5f88a9d031a27fc0a187bb0ebe277c45e92f68137384438e8dc9153a2f1c9a08b7704c633540c68d2113fe050c3dd875f117a33fc9258d0b08ea1ef439987590f721e3c0ac8511058607cc1ac8337125e302407b8211112e33bc10281550136025408c8127023e09fc1f687b70e521cbc05e86890f02442412290ad0c0e182433386c49b931c745bb8bc717e337240a149df82b22fc2495c9df02b224aa174c0cf07da0db491991db062e0ba412c4d21869a48ca5f8c0f705020812495c9df17e230d407b85f5050224aa602c2fb24aa3012495c2050f7521b66908935127e19dc310886484231d7c9cb8169093a084214bc2970bb217a48c98861053319cc495429789d24dfc69091970cf2188443642058f421d7c0b6816905320a7424e820f040a0a5a6ccc4ff1b31238e2ec85e90a91085610a81a511c540f6198824f05e9375e2f491968407056419b80f70405238e471829e9a4b11b49df4d198f7212849a14933894e062a2a1c6251bad098e38e85bd0a861c74624835716ee0cdc1318a9d031a27fc3ec87d30eba4d043d38bc723b6033c34483ed0232203460487bf1b2633fa2dec7071a31150e708826304661c745bb8a9d1a160cdc0c6847513fe135c3ec875f0f76050c5e380cf07da046412893bf25ed098e70883d90a86098c38e8b77189230246778503217a1dac814875f0f724bf43ec81431a1627fc5e390f10c3e4b222a1ce1104c60d6c1ec82330e3a2ddc6778c091a160cdc1a687bf024a11d467f8491277e35bc2a18d2513fe1a2488c92c90b7a428a17ec15f22c64b22131ce1102f20ca4131829307b21b3c17e83730e3a0f844ff92fd02be0d4c92887fd2622342c2e785650ce243c481e893290b7216c37a42fd85261c745bb8bc705fa4c5a6ebcc451bae339a98bc15b07c24c5c98c5255978231145b981411b7a365c359426386b6098c26b939f1b9746fc70842639c22372c1b583d905261b3c119871d13fe342c0af84ed06a649443fe931108ea173c2b28671157e24cc49485bf01de428c0bb82e701b2098a86ed0dd05e906ee1a984ed24aa06ea6e5ce111b964ce49a0c26f04ce2dda99cc35b0bea1ee48148625237f1c748df51619002276c52351598bca12ac4578547094e458413e861922b1458619c8bf70ff240a43dc9295159d42d68b090b51ae54c8e62693231a0525164a2886ea1d722bc27282930a8e46142f290ea913f0c74144c3250512227a996c91d16d52ed65da8c0ca64f187425e8947264b12ac25e9275094e067298ec3cf0f694c6e3838b7a90bb09ac42e51598b021bc24f8c955136627c448e89f89afb12ac49f819f0bba456415e4b3f85fa1fe2480c9011af9276e2558b3f028a1a8c4ed5319978e2ddc60486b318914c4e8158c74a45b2e6c81fcd6518e9217619c903e8407135c04e93970ec21e8c39b82810532080c3e948518ece05c2043c35103ea08ac82383730da2034c0d780870c42187c49d84af10a11f2e3e5922d10b939660608e58a62349448e987fc94ef29dc701530b90c224aa981c27704de2b1297ec91d11fa4bde67f87bf18114bce9668cfea5db2d1404e89c2a2b315248ac52cd87f611ac46d520b8d921a3c1fd920b0dd910761fd841c8f6b13ec3da481da1121bd42938587103a1ab422392968c8f0d3442945818b02191a134c50304d146e68dc87f8808b01d4022529b89b610aa94cc1df04594a561ac928984d60dea941c50906de1d3c84485450d3a1a8c30a864f2486066a935c6690db548d63b984a4a3fb15243a751f78ce60af23fdc7fb074146f63e1825ca1fb0d3437190630cf219cc29d82bd0c9a161412e504589be19b281fcf0325a937966f286b2a05b441c3274df3813a37cc3ec46b386b20a0435981429b0f361c3ec502b89ae172404e87d923fa493a5e2c375022e476c0b09125127608c45e24f9984ce09527c8c4d726e53db68ab92cc9db7022c06f4e6d86a217ac2b086e69c2740141db8e889bbb0c0436e82fe9b4f07d41b58f6c8ff716243fd825d019a0e8a6d0c3cb0b060f12476c00701a9213e0b58739026a003428a8bed24a627bc0a08c1908e2294442788ed1b3f0bfc7a3484f826a1ce40b58bed13de494c0068c1914a2213a4f7d2510bba386427684ab06a6057c368836f167e369c709416b826a202409a816b0e3e26ea0b5c739026a003482781170c322fb40b589ef069a11a24f7c4cd1832) (q (ReplayFast.packedGroup 6 0x972085c17714ca0654098810b18fe13b40af809b13b6324c142834d0d9e060c643821517360dac45886dd22c607ec09982f50d4e4ab2099c13b0266499a10ac09b0262276c6498c7504aa0994570418386d21a3c6b741778262026c0c181770e0e360c19b87bf042a25545508a8d120236f46c94215842a31345018eb31a05085648089f10a86459410a41778306092438384ed1b0604c41a6809b05d21efc3fe92510cf219cc15e853b06522a846268d03024611fc7148d8d01de05dc06c90fc85d328e45e58b8d12021efc5e0891d17710926383813101361efc3fe86790ce609248f18dbd1b06050c3dc90290fda150c5298a85151a2a5427d86932499060e0ca82e902621ff433c86730e0e026c09889db267a0cdc5508bcb162a22c429d827104ba0dec71480bd03050bf666c87d314050ba604d813113b61c1c124c24915410b9e2f184ab1c1624fc18986190b021bca108c4e504210a56064928e84231b7c33b86711e81080e18a8e2283770d0c75941318422026c0dd813104062d144c08b371656065498d86b316ce2dcc10cc12905d1080e0988b2b037626041088b37124e2daa098c1bb0422026c0988bdd13462f3c1018bff032a1c1c0bc89a3179e0d5c19b8c0d176a199c5c185c10bc6099c10b892a84070cdc6c988bd02461d7c38387bb176a050c5c14131826206ec4e180f702b2084460e828105ce0cf404d82fb04061c9c067837119261b241b18691052a46a408c880d0f5208644ef4295983a324c34883630d920a043558c871f7a1a5c10c87a88407270c60e8281173607cc1af9203052904c617381bb0422026c17d82fd0e0e19ec30480cf0e56181c07b815906e21c9c1ab875b235204640988137061e080c2f18642861f0a04187849d0f3e22b435882b28eb70a0435592c71a1e38243d282190ead1cae39392ea8c130a04395860704ce1c1c5e586090d6648ea395c3571322050c3dc87a7240a27e497586b38956476c4e685dd10c119ee4d9867b0e4e4b0a33dcd79171a099c3e98c350bc6199c96142fd82264be46c08d8505fa0d5c14086b30cf61c9c78592eb20fa1c1c681467b9322249c5dc42fd9366310496780ff05f9199e25591db022e161c49f42e78376065210cc33d0f42497c39542039406080c66c41bb86a606ec10c8b4501361c1c9938b7a843306ec108809b031a2cdc5958b45144a056c38388fd16f63014481907916d611fc47441bb842206ec1a9809b031a086499382e706a60bec0c693270cce19ec60e9027192519ee4698a108653251c25e421984220bec0dd82190cce056c1948b9b15c209949d746678cce2992194c8d30a520ca46f28ad6843308445ee8acf1706291c6bc8337251208643dc42e7a5f6303210cd0290ff22fda108c2e70cf6270c5a28bdd15c2026c108893119260dac07f819518fe033c6dc8c8709fa1a3c23a81510232062c259821918d21d162f18dd08433270c5a280ff18fe139407b81a5067a1f6497684d70ec61d84969878b0f460c3410c8f7f24c519ee1738b4517ba2b840d281bb00ad0b9e04d821112624c6c04d821112624bc418082e7013608444988a1104e2234c97591f110d10b9e04d8211126206ec1808a1111a64bc2108c2110cf6270c5a28bdd15c206945cd81f301360c0407f819518fe0db43978c9306ce0b9c14a81391b7209fc84b82ea8e5f12ac48b8d7c8cf708445a28b9b013627bc6498ae104ca0634532825518e914a6138826715890ca65c188d315890846383867b06520c04108809b0956245c6be872f23b61a7415e8549046614a2397cb2b16422acc4c08b6b06b22172294c4910a522b3c99882711f6514a6248864f0226168c8f78ca511a614a478c467b832a0ca604d89ef031a1c1c1944667942a234c523432997962dec1948aa08c870fdc1f3449b93864bb426b817085cf2f744e180f706ce0cf464384fd0d1e31d430586ed10921d7c3ec81690b7a31a20a8c0f705ce0542108cbcb16f6324c1338359155a303404d849b1542050c0c68de10f76280c3e9821119b216f604985e307cd126e04d8179032a27bc5e58b7b0653324c124cb3f19e502de1b38248813702dc04d8c8e85fb2b3c1408ad6853b11cc90342698802211a05bc09b168a457c05b8269069a48cc14e426981362f741808ae104e606942cc826885d303dc23a87a50d2613ec173c25109361d5214ec0b7013631a40c6829c81ff19bc07f92d520aa498a134cfb523de3da2131d0bd17ce4ef43b586b505cd085645e87d9198d02de04d90db013602dc5a2410188ea33e205bc0b7042a026c5328c1d06c2048c0808b9b04d231a4274829704c6321a134c09b0b9209a414ed313138509a604d8c1d02460d841348c87120a31fc267847f18ea0f3c28190bd1b1a1dac07787d524da2342134c4ed02460d84131c475123a4cdc4038c7f01de0fe433d842e8203026c53290c718e902de10a809b04c631d40ca8a65218e2e6c14b8c8708ea0494281836f069a057c08580b71c36446463f80ef02022b840fd83fb004609cc2cc8151039a1d543ad90290fda209c536924d087a0fc4344909d0c860ac446642638136299410a828506de0d346348c7504d240ac5cd82fd1385085604d8b4504c6026c10a829d17b90b9e3d082b2853b299460e819505020cf41a98e1b01de31d428190bd17ce) (ReplayFast.packedGroup 6 0x122c38684250016001c056810d0c8641442ef867510ee21847c986190b251096299842085c70b8c737442187da0dfe87188ee86e304a4349843e86db182c93443678c0631ea11bcf63069a08dc39c4363a3b613a478a82e70bc6195c8168684865f032c962432981660d248ed81170b0e4572187c34d046d0bf604983e6825f04bc871413986ea36e490f86a50272427a11cc5110da205846bb83d307a210048cf886111f644ac6db810d157508de9198e0b215505f60ad8123046e05f411d823924b10bae0598daa85d30d6c36042c58e4e22fa137c23123b5095626c88e084631a8c34e82ab07cd07c61b2922a83ab3a1c1da8e1282ef019484d81c681d30024476409b80fa01ec011408d811a147c04683510d9e03a404d816102ee07d448580cf06e221646ba837f04b2034c05581df0b1601ac73280d11eda129c9bf4177811a026c0c680e906a21b3c89287bf03e217944008547115e455c25484a7052208c417f81d502ee0954137831f045e029429980ed03be23bc06e864b0c9e453c85f426f82c23ddc13781f70a65095635584910202095462290f91fe109be07688ef031505de8e490c5045608b418f817684630a445ab81f7046209ba148c0ab1aad09be0fb836d094e12a42fc92310196062a118c36d239208b405585f90461095635592c7092204047f84231850a0ac408891ab04620baa0f8c0e9011a026c5e2915e82ef03640c5409b811a026c0fa8177032904ce89285e50266151a0bbc0af09da40e43fe409b81360652098c31f0fbd026e04d82ff011a13b445781f102ee457c046809b0ffa03a492884ed2286176c892813111b23cec18f886f0281092619c8866840b161c0cd4131811a179404d81230261026e074808d040a026a118c01322b50816367800104a6033443841f1840a4c0c5e3826b1621026e04d81f1032908165cd8c8f04da2b820f8c08d1c32457a04dc09b0329041e25784b710b634fa04dc0e913b602341a880af11a203bc083809b02ef389c532409b813639cc99b8365173504c65c6820514a5042e003810e81d3023408580e9253e06547b78497008249dc0fa8161019e0dc4148885881d3457c098810b06e602340fa83510d9e0654067851101d104c6085808d015e23440fa88d9008628fc0dc410b821604c45cd8c69046205dc4e184d717ba30740bb89c3011a1794140835f06a2092464986c901ee0cfc0ac92d302da068c3ae81f10455092604685e506a220041974231821604c45cd8c690462023460e8c8f1386135c5ee89c301ee0cfc140835f06a205b4493875d0ec231fc3d387a309ca1c0c90282b31926321c33184010dce176c2f58861032a23cc08c842708ce0942118cc8f031a40fc532413182624bbc0bb89a317064bc4046880122b2291a10ac0d9045d08166248c351aca30f2098c10b011a0bec0988e190a8e22bc33184e5042a1c1c9918a028263042c17d808d026208147088e272042139410ac08d02264be40ca82310922040478c4205a2ce04c6098808d015e234407784ed031a042c17d8351040a092470892510ffa176c2108425033e19c473982150a1a29da124c5eb0cee444210acbc11a1609bc0a08dbd188a2f046cb8240840b4944046810b031a02bc4688f6120f6441407784ed05f60d4470887fd250a067486a86f11b2213c46de809b20e2363c4458f4c8217023408585e5040a08545cd8bdd18d229940c688011386324c63a833f01ee135c365860b0a020d9c3ae8761108a1e8c376868f0d62321c14f8db90346036411642158e0e0814085808d042a45846064215821602342f283510a8e22bc8fc84e5230a1cd4875808c840b042c8b381779c320232085d1a5021605dc6498c8f17362f746348c7514ca180c0c689c309ae1b2c3ae87dd040a321c6dc924b017a31fc911847f2329081626b86cb0eba1f7423a84fb04a237bc9114177821602340988e110e3a46fc6048a9d13fe408427292f282630634713410b82160814647410b86b6042c708871d237e33546048d4713fd042e04680af11a203bc7398dca8137339c6cc8bc11a1634c4666408d813604c41a68e0b011a2d1404d81312636276c48081e70f7e2cdc5b9932d14490236098809b021605dc63481e70f7e31fc23f808d183a08540c689c3068603e49df8131031a270c1a1849b0eba1e3c39b81590136079c64983630d92092405e80cf18ea2e6c30581f30589092608c8131031a270c1a1849b0eba211404d81e719261a441b191a906e22e6c63a850111cd08566498c1d0d2231fc23f84cf0d921aac643849109fa04a41fd8e31249a1fbc6d187b0811b04c43df8c7f0136079c649834d0d9e06345ab89c302b20d0c07c849b0ece08540468c86842b1b2499441e793b6079a0bbc70702ed02366dc80cf1aba02342e9864a82ef04c43df83370216026c0bb818d03ce4bd46818c4d14060bf41338bcb019e0dc46c98119025246a468741e7869a045c480861908d105de09887bf066e026c0c6836d13b6280c66c8d030fb2364c3af81190f76050c5e580cf126643f2099c64b0ce614ea085c17702163074532813319261a44634813102463e143b5876d0ebe1d643d587330f7e1f641668c7f138611fc3fe815315c2198c0f386c4826704c41a6809b12021efc6438c7f216a02f463a80c1173612f430e93250b1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38dc0b5433d8e3e1f7c19e810709e611bc16a80210a8d145e38c8bd8804313944578d230e0a008427285e3099a22bc6918517100a1d7c3e5c2fd272d1c16266910a8a8f1f7c19e81070866151c27485e30dbe198c9a587ef05aa0fec3e545478fbe0cf4083843326961fbc1fd82d50e0a348c2a386630f9734ac1234705820e0cf416a87ef0042027438287cb17c51fbe3828c848fbf145419e88be8427068c96c82128e733e0406f471981ee03ec4df46dd8e3e1c62276c2ab0c950cf619e810722810cf638f810709da1b7419e816a8dbb041c27684f308de122c39388c3046d196e094825089db253c0b583630f410cf671b836305ce29049668a6084c324e48ed4107867a1454395826124a6041c1fe833d24a21ff41a984ed0866145432d80b11c3612dc8508471024a1f7c1b788e30dea12cc1f2418983121b749de8c168dbb4ef46ea90c7165d196e263833d84c221cc42742618e12145445f810717da02c40c6843f07fa0bac38f848b06ca18943b587e5024a10cc38c8aa903e60cf413090c30966196c1b782310de9196e38c848b02b6050435782fb05024832130c71920de4da498f927c83134ef45c241078e3e1b7439c87bd24a21ff42b2835306e61b440c6815f08661454130851f1c36176408384b708de428409287df024e152443286851ec21bd432d818920791f7e0a082fb1e8d1f5638d8c8084c31ef40c6826110111ef61a993268e731c2436e9275094e12cc47c884e8dbb145445f87390a2a21cc395442188421b7451d436786da0d9a3dbcba1018231ea3d8c27715e1021e36883730712034c04392cb0b8217ac44f808320650dc623a8370853b13ec14e42c5858a37da3d2c3431be51076268841c8f431c7c8cc479f8a0635c20d9d209036512761af849c8f1f134c89847898bbe250a1b1ce3706c51da627e92728eb714bc985473585d61a1a395d0ab22bd1a361ad868c871302ac1c4472189f23662388c535122d1c360b18da687fb0a4c1fe428385260a0a09ac3d902691bce0b1900280371b4c00d46e79046015a372c1a51ee91b762108a348d831b0450d820d1d491b067c589611f99106e7f7841b1e311a062b286808d6713cc27c8a628d2f0d6451e468d86d20d945d0467ba01e0f7475d4679850248f233bc25f039e24a2333ce2517310d761ae8a8a8ccb0dbc17a465f8cbe318a32ec6a3055516362c68f808c5b3d64806843720011826138895e89df099c135895c887b0f5c27743ef86ae295a0bdc17b07de10f2300c669137d13ae2c185aa851337ec63741c383860d2414983fd03ea1454144851f243a37da144c84f098d07ee368837301a60d2405981fb1f9e3dc20fdc34903ea02cc0538389045e47ec14480228387041c42781c309d6041c71b829307fa145445f9275096623e20e8c1cf2045041e0e88bed03a20a4c1fe834d0e7207ec1428373020e458c964816a83f7074439c800d05260ff40b592c922e62ff20e8c5151bee0a4c1fe834d0dca13a42ec866d014e070c05890ab23be188406681d08387070c82740a783f603241e980a701210a2606682888bf314ac2968dd68bcb4094311458f8b8a493a2c0ce83122a0eb445a45438f8639ea299c0dd1a8514060f58ab489eb338407c89e889c70a3415589431e810c3e01e91c284fb3d4421d8ff683fb1fec7fb41c3861e213c14983fd061e033c28a82c5069a178c0e186790ce614ec0fe825d0c92161413e430f8a2a0c3c6fb44c9a236072a1c4c1f506920e22187c18d061e05aa24bd23503e10ff61fe8283084e08dc28a8195092e0d9442786250eda1d647bc80ef123d125e24b884e898f04d440444b78e3643fa130c3d904c1126e1328922884310843058603154910865458601150d0a0e38f828309921084213823714c613e43888c8b0f7e4d2c3b48e24850710841418c1888bb039422e4421801a0a0e38f828307fa1c4471b8c8a8507126c1fe8427050638dc28a88bf096e1c7c71b888d09f21fe43b590290ebe200c21044b78692487405982430261108671b919909964a940b680ef08424aa438884818902145a210c421233112760f9826524ad0a0e71b8515117e08cc38f8e370d5e12141a5836509f20a0a240c48118bd126e1fe8237092f38dc245c71f23d511e6316857f0c9d0ff621382370e3643fc38f85151bee1efc64084c708f213e448892da8507386c09180ef1b19057633283fd0d1a0a0c0ae44698eea06aa213c4270e3e2dfa213c4270e3e471a213c4271c6e10fe38f8720884f1c7c2134425843e08741f342378e3e08dc21291c6884f04d45c94425884a08dc38f8b7f03ce1c82212c2370e3e4a1a11bc2370e3e0ca438f8237084a04d45ea4425846e1c7c21283630e31109611b871f048d0ca638d8bde848f1c145f14239913a45c473d4237846e1c7c0c6816b04720ca40c682eb02d508e60c6816b0a2a08e4123832f031a05ac212826f825e0fdc1374425831a079c242918923324a9444684f5274a1086737927c847306340b585150472091e6908df68473371c0c6816b0a221b440b081e723322aa4357811723b6133495286150c32091c2718239090a35b4356865d0cae1094077810d02da10843b0811923cd091e08b85fd031a46643888c831cde1d743c7824715c9109625c9308847314441ba86d102c235dc11c83d307a2) (ReplayFast.packedGroup 6 0x317a235c60308d62e7a263cc6d001a3244242848919060a5c1c18c5e890b00346488485052e317c26384dd001a2bdc64844c799060e0c6364485801a3944648446b801a32442fe85ff24e23262215c5030fbd0b8e3508e2e852f00346488193001a32441718e51001a3244171848d0a0e44d400689c7190603e464882e3091a0a5c23f8f208823024404d42978226320c4e38411001a11fc64882e3091a10ac0c88a690246308463c8c6d09a632546b282971c2e38541298b9e88230034641847f19220b8c2468f51001a320c23f811318da3244171848d08564514862807d00860f2c00e85f70abe0d248fa42e3801a32442088c8b092e29a427f812508d6123c64183fb08ce064c46389c7184203e43a784830d120c0c171446b801a3244237800d19221044284846b0e82320a235c00d1922064c645846d138e04947a880f908da103c0bc837d218a3c82208c42b048d0a5e6368b49254a0a5c2fb809d1c3e493c80387f50fb61044428442b801a3244237800d19221214641842b1ca2322a22fc53b04bf24a412f442b801a32442428c83091e11ac64c836918f2140c0bc845f086611d409286250d1e1db43b893c10d9a416c4258b9f07f24334376828d07e23d448068ee700ca44048bf842a896f064c4e34485801a11ac64c845f1922060c6458507091a1472235c00d08be324428481931c5a271c28e8d29173e12346418365191603e4241445f801a31e464884dd09c2136c63689c71906125c534845f191611ac64c8e2d173e03e41b2848488bf003463c849714d2140c64884db190613844e380f908be32647168233173e30841b2847f1dd9117e0068c9109c2271c24b8a6909b6320c07c8c790a06137463683cf095e12b41b4847f08be1d7496a8e6f17c24a947768c2104a62e7c305879e88bf003424b8a6906d232442468c790a06129c2549029108a3e143fc81b1257a30845cf80bd02320dac146845f0d121a7c37685fd0c9a097c2d18928892f00340c88c9089171dc428291b6890b003464884db1906120e27f812508da3632240c00d0326324223dc125219911de2af878688d70034648846b08df0644534446b87f613f4364815b06d215bc3b9862488c329a437e8a66887f1b4c36a819a884f32fc631871719810ff652e871714fd0fbe19c8f0322d50f8e1b991d8874f0c4c8be439b80c60e9a1b6ceaf041608347504353801a0d4a1b1c7071a290d4e04688be868313fc3fc83cf071a0304846433d83122a4a0eac1d50772384a194c00d168a480c5ee431186222c243358acc862319a43378ad0861700343898bc885ab00343898a9e84371c4c10d4297992a2d242e48c6c85071c4c38786fb192d08de11b871321ad091e12387030e0e3252123cc990e3a347211bcb170e3a2b92112c00d183a23f4532421b8e0e30420e1c7170e022a920d2c6fb14d5068e235841c82f70db40bd41898e162a3a0bdcb9d0bfe2e520b5c35b07dd04d61ad86968207246408182248267056c24b4109894e12c444484288043017c09f4015866a4ac2006c71f0a2a003445f872b02d638dc4398f15048e0b5433192930ec21e8c15980150266042200ac00d0a2a1cac45f8015260205ac27b887305aa008410d848326d904ce00685150e5622fc0b5887305aa38dc1238015260213dc78a866309d2178c3f78113090a461423b90171a564db41fc913707c60f9c1e980ad07ee026c86c839b08ca0f1c2d18524801b1c7c28a800d1bee0054099817b026a0ca414b828282f700540068133046605ec0c484b709f21c6c24292e11ad2370a0c4c17b0a2a00346fb813509d20a4c00a8133046614340b091db06ea0bec0c489cd0226121438c8f19103a114c49241898bd21764430417b826a14540068df70a3e0a4c00a8133046614340c6835324a202c425b8e1b0bd2176427c80ef120e2184437846106e6119c0c44135801a131a099c71b1911003638f801502f604d409991d1120208dc2138bd714821fe43b5875f001a0b9c28f88730bc62c944cc91890f9504ce5ed82830e4e04cc71b87bf0f7a1acc5a18c6726961c144e0417b802a05ec25581a3001a382c78a85e3062625120d1c00d05ce0d8c4398c7d14c6270496a89270eba306c81489310ccd05ee149801525764744119843f0d5e0a041af816b02f6132c1a087a102b24b4c94981a30ec21d7c39b8e2b0f46201455482b303e6198c8378311253a1b1c250848082f705ac00a92bb04661abc8e8843f0a1a1b440af818d091613e423d8be724fa1a246bb8d91111a0f342fe879e82d7005400641358dba4aec8e88282824f09c49b281a506161e92006c00d026a319a00ac515067a1cac38d8015067a070c38f8bde820f0d1c363812502b20fec07c8e6f27421d7481487ed0f6a05ec536401582d60cf4083871b0a2a37dc263851f25c24a9c1fe8dc3024e14546fb837309e611bc382880909d2133445486630dbe1b8c2f488e321461bd42df84b10029133638f87d488e3297c8158a1c87fb13341fe416b8e361c7c0b543fd88e2196a0b5c3fd0e120cf4083851517be27145ce847102d61334464865b14ce307c395816109d20cf408389c50a22476c08b832f0d46238c96686df0faa067c3218405252d1ff618a93948fbf396484581f08e130cf438445479bb6313a15ec67105790cf608387df067a)) (q (ReplayFast.packedGroup 6 0x2e4462a842b14b50cae195890e87ab1c0c637409183ee029404883d520e917964e2824113f5172663585c911d2119c47988ef1992122466788e714fe179455f48ef91e617248b5875d205223e4667938911dd23e647983390e0e33742e48191046629fc7598c3691e727840c985c891d323a43838cdc91df064453f48e98b9223a466484db1f1123a64738a7f11d217241198193186e2784476c3391d6523a666782410a4a239c53f8e730bcb1c4c2f28cda91cf06442e448d9867238ca469c509063e07d40fc90f323b1149612083e10a4a234c3838d0691a71074468c0f91ce51496120841d06b60ce473980f9024a03dc38984cb1a0a191c1b7837318862eec3498d37160d10761f0852503222a3c4ab84750e121c1c8b580f9087a2a94966876106de132c3f38647083a2a8a292c167048309041f0c08d1bed0906292824107c223440c9895691a323f448e84cb03260a0c3df89f2848314940c989570e0e281c120828290a7132c07d89f284830dbc4298d5b06660904174827112d514960c8818d0a4921660468858919b054424c8250918b1004204811491870dac76448b589be3622458c1df248522a6046862f1bed1bfe046862f0dfd22860c8808d09f21c5c3f747ff8e3a1c0c63047cb8b2e166457647098672364a36ac08d0f491ace120894b03221c22120c9750f9625f438486b3091225ec36a897e802b048c00a8d1904811f2e1ad8707130e1f2c4bf8713130a11fc3ff871d13051ffe1198973120225c44bd850311d11b561ad8709024a4e243b6905b0e0e261c3e5897d091e25dc14e86890d261b523e5c7091ade247434486d58e9e25ca359c9750d661c4c4c246b392ea1c244b28707130d190e29592788bcb03dc3df84ca89d33d2478d81471cf911567248f47029a3bea229d0870bc910f6092812914a9106e23a88a08197476c0658116826f0aac32140cb85fe032a067c7a50e261e7a065c61510c218746e383750a1e032c0c5845508a60ea409b86d1031a02340b080cf01ba10f41e1864f0ace159444e84e9244a4ee436a8487083510f640785610b460f9c912807f001210f2067c61d1b8e0dd428780cb0316114c1d483c509d2121c7ef40cb86ea143c04680cb019e036c06c86b30ffe3e4c8ed82ff022e185440788610ac2490c2d184e9058224347f18fb11fce083436c87a48d670dd428780cf01961ffc06d808d05fe39ec44f433186920cc45af912701561f2a274c7ef09d21acc6a08848913f1c6c446c7130e3d222e99f911e9113180c0df88448f970c5485b4529811a14a442747698a060602294c7130e09133e30187f90d4107461b586a703a10dc61a686e30cc61f2c63b8c8118d6322426783cf07f613ec29487ed06e2307c4608c970d921da43da812502b2299c0c789c48a531f8c3c785288f9712346408c6b07063172294c1931389132e3e584cb03222922266c4ff024a37b2265c4cd134a2f7c1ad81790f96132c2948c07024a18943b5876d0ebe416c8b58c01091e2fa43838c0f1112050417d8f4491131f2c3a78689053a2fe2294c7cb099a26945ef83391ca230046c987070246303c1198bd089972f7c4448bdf099a26942948c0122d61d748149389180e08cc5e884cb217914a63e584db17be14a4444c707181d14a67c487ca801b0034294408d801a023243bc00d260d21b60068dbc90d300347034865801a311242ec00d1641216e0068bc890b3003468b4851801a335a427c00d1401212e0068bce909300346144845801a3072413c00d189520760068a8c901b003463f4809801a3402403c00d190d20160068d0c900700345384801801a29923fac00d19211fce0068c688fdf003462d47df801a323a3eac00d17b91f2e0068c088f7b003460547a5801a2de23d0c00d16b91e7e0068b448f0f00345854773801a2b3a3a0c00d15891cde0068ab28e57003456b471f801a2b8238dc00d16251c2600689808e0b00344e146ed801a274236ec00d13451b560068b048d67003457746af801a33c2350c00d18e91a5e0068bc08c0700345cd45c9801a3352292c00d13fd14560068a9e89f3003465944f7801a346a279c00d196913a60068ba6899b00340c98c088997140c5fc44c79bee49c4123406d80da017c1e344b799fa1c2c63e44978a32130a242c46d10cd120679183af1e3d11ee1d0847a86831c1c1a042838e261c7450242478506091a23dc9c708df1bec4e443a18e0e1c4c50443418e2632ea14bc1f5261a411a0fec1fd0742091a0fec00d192207f41a08c8b0912320c24089c7052e22f45a482eb098d11ae00480070712035214bc00d192207f41a08c8b0912320c14b8c5f0902271c07c87610eb22bac57243a1801a32440c88a6903fa0d0464584891906119c1198c791842140c1b08eed01f212da1a0c00d192211bc14b8c5f276631e400681250682325427f81fd192211ac64c8e2d07422e7c3f9877303e111ae0fe8467118a11ea1a0c34118f10e8600684671922110c344868f0d2632643a78c2086830494219829718be0e341a091ed074216242358f5686830a5c7df862f0c7e190431c8ffb1ff23ff42af90ca83fb003424b8a69192207f4636869519320da42428c8b18f20a5c62f838d0c4a132c092876d20b643320fec49714d21214645829718be31e41c68341173e07f4265c297090e) (ReplayFast.packedGroup 6 0xbcc1e580ea831f341c3838c8081d7074c179833521060b74171833301d60c8c28782e30a3a137c4a540eb831e0b7403582e3064606f408c80eb0d12115c1ab82cd149e30bc95e876b0ebe147472884df184e1f1c61642cd859a1ea43d6875f0ee20cec1b092bd0302140c651433b8a3a137c26d8a750f8e29ba0c7c2dd00d60b8c19181bd0232063c075868908ae0d5c447895113ae0cec4d54357900613cc424833b8a0a35ec85e418f86460b74171818f066713cc3f7870b0665063e287818f13ae26e40c7851d09be1c044ea40eb823204f4075845b09e2141c4018849217a1db43d589390599074e19182dd03a61f3c28791131ad644820e9c2dd00d6383c3f88323227245e485381d305c60bcc25480eb027a35ac17b807f00720e240c883e50dfe023403a86490fbd0b8e19182dd00d6143419d82e322a90cee286806b1b8e1174075813c866b420c2c043318e2632da191c7c322a20cd419182f306620f244504335866a0bcc19883c906460cec3ef8965196e1c4c62e433b866a0bcc6ca833505ba371c0a0433585e60cc41e4832305ba0ccc16e8ea2866725cc042433185e60b741e1889486470bcc16e83ab112a1602186c83910821ed2159c6c7079e1ecc417429d81b2354214bc19111521f7c35280ca830f061c1bf41fb8e26180a0d7d229074d05ae2f081af0cfa3ab2069c069221902464b084ca810f0d2436886eb07120dcc0fd81f5010e034c965907704b2024430f817d0be20ccc03583ed02d60a5c0fe89b712b225b4502827702463cf214bc6eb03f6021c1b983890da2034c96590770c3e17c40b5828305031c3c4e2416b810e07ec3758281084e0a041c486d106e6034c96581f504b2021c0fd83490dd602440be806b07da0ccc83b82970126135c14e81fd160205ac67a833904ee376214ec2810dd61c3c3898c7685030e24368837301a64b2c0fa808703f60d24375809102fa0ccc83b829701260a04281829d09b20acc2a787630fae163c2a7875d205242f46ed42b383f607d43688373010e0d24375838901a64b2c048817d066641dc14b809305020a741598c150a063b542a742b38e2e172214ec2810a060e24368837301a64b2c0fa8259010e07ec1a486eb012205f403583ed066607f40b58339053a2be466d8c3904ee0dec9a187b8853b0a0404381fd0a060dcc0fa83890da2034c96581fb06921bac048817d066641dc14b809309ae3e443ae876320521f5c14e90bd189d0a7604381fd06e607d41c486d101a64b2c12c81fb06921bac048817d00de017483b82970126188492785c1045606bc2d3893b0e4a0f1c3d88de885030e24368837301a64b2c0fa8259010e07ec1a486eb012205f403583ed050207f438e8aa285030e24368837301a64b2c0fa8259010e07ec1a486eb012205f403583ed07fa1bac0fd8349010e0dcc1c486d101a64b2c83b8297012607d412c809102fa01ac1f6828111d2299a140c4d90b8a493c3ed87670a9d05f6438833082070cec1a2879e819f033c3ea83390db9033e19a833f0e09021604687f5010a14543ef80cf031a213c081870709ed040e19c8827100a04a41ab91db0e4e1a2442d8d370e35033e04285150fbe032c45f40b7a60a0aca042c7df019e023445f808d104e048c0fe8357016e08d4375927523a212f408187a509e2201434486af04e242f423a9337118e0b2c3b7876d09460ffc18687590f56416c0a982cd08860a74014838f0c0a0c8c05f8084816f02340fe885b0d5e1c6c13580b6819f02340fe882706ae05e43ef87bd05020cd417d902711fa13dc40291d10a1a216c00a817d04ce12840678be7032a02bc34486b71b221bd4702880f074d1f7e42c87130fbd25ce37d84f292e308cc4034907920e2944619453f8a5e14fa4b0c66b0cde34124afc55f0c9521a66d68db103c634ba3c9c0f701f2300a330c4df011917d61be807e86db0db4754440b8cc2102c09f45c78bea171c9d48af88b8f171c2e28aae8beb172455a85cd162d0cce1b5922e860f0dac86e410386b649d48e884bd094e201434482e91ade0c1419c833710120b2c42787a50206209a05bc35b10b603043fc8b3f0ede40a43d287910f7217d497387bd060e0ccc19c80b70f26091442784f70bfa21a40af80af2146446412192e292bb175c6a549158d9e24524aac55d03511c6638189c88a2f145c38c899890a7132c07b88528d2326c434889f692970d0462f86fb18c1251e61589d318ba329c1ab83ee928b0bfc44e49439fae0ec473b401b8dc6418c00d8f86927313cc3488848914f17a445349359fbe0ed47f046678a0e199c53147b78b3218a40bd8ef70e061edc53549338e0629aa481c359120524c63858aa6925f169c6d085ac92571bc4123492998b226e427f8125274124967a28e7702963f7a491c90f13d1247e3148fd91fb622442a6491b91e244ba0f6c05703da4cac730491786de091a48ac6d1048d244609290df0c49243e6ff833906f61ee43dd90290ebe45ac5478bbb0ff233821b3c0c1131105ee1b3817b192d0bc61b7854920460bc215fc2bf050a0bfa486c2ff1d0a0c02448c8911fb9242e09289c0920f29440918a7c920b0bfc15b490386b6283247dc52519f523e60e18aa291e71c3c2e448ef8e1e299a474c71d0e262a8a473c8111f0623d21b3c17b06ce2e82215cc5d18a6))) (q (q (ReplayFast.packedGroup 6 0x128e38e87188343023491c84a10946048c0928c4703423c4a251c08d24722a5c21e870703422a92250ca67024a322224fc8fb1901110e586852515c511063469334885717242f284d7124205b4204ca6719120c0c99b440592f22d7a1ffc45102dd0ff6202842e879312e4204921300450f1e92883fe871f1f0c7c08258871b0e3400a437388ea225a162c2c507450d062fd83e906223c72162d10d231641c210cc6cb01ee3d7a03bc0770029074e1e48581002906ee0c8808d058905e66bf816f878e1c9400a4169870600520a1c443093e110207ac34b1f5100560a187ef01ea3164728814318ae05a400a821918be0d1c3f7816f03a63acc1fe416f828603d462c81bb0466318207ac1430fde0ff40a18c5509f606ec63087ef01ea0dcc1ec843302d2005410c8c5f09b214240bc8475024a041c62b816f172210ac3fc836511921dac4948bd311e21d7c07786150fb247f40b58b3a82df050c0dd8c610fde086471693c881eb074c0a1869308ea03d41a08a5a81eb050c0b480150432317c26c812904a22f4c6f580f101ea0dcc1a381bb18c2235427f8ae90ed61db43af87590f56416c3ec816f02a6110c59d8097009e021c3948b910e7e23ac03c43738286314c1b9876b0eda1eac0a1821918be05a400a875f068e13640b78093037631843f7870f18ba0e3c22bc2310e9d0e3e0a187ef037631847168b9103a61a4c09488eb15b10dce0a18c550fde06ec63083731c5a06445c887f914b50dce0a193c9043305a400a81430432314c26b87ef037631841b987bf17a61284233848918b2196c39d81d314b61cbc1c743738286315c1b9845717a50dce0a182190fde06ec630864706e60dbc1ba81d314b6247462c8901024610aa250c1430fde06ec4b28c6088af050c0dd8c6102d2005449392cd03a608cc62c421982861fbc0dd8c6112ca050c62a87ef0376318446f84df0a1205a400a84570f7e12245e98c590432074c3a788f111c61a8c5699297127d115e0a18c5708ce06ec6308169002a12845e984a307f631641198456894705a400a81430942236c5e944a1828631543f781bb18c2147c59d8e370c8e31741b983751722431c52d4457924e074a1ffd065022506ee0a187ef03760ff60c88a5a837706ec1fe81d30dd2050c81383ff129506ee0a187ef07fa074c0b4801518ae06ec25043fd8dd2252c0a1834114b614140b4801507fa3164092868f030611d40a88c5707ff1efc5e943fd82861fbc1a08a5b0a0e0ff42448c5709be05a400a83ff115e2cec45e875d205206c422b8b910182315222bc3410286296c81481b1017a1fbc26f88af167605a400a8ad908ae03fc30d8617208a2f4a1ffc14318ba1ba43ff43fd828623743f74341828606443f7433181ee132a173c0f7266d05a60a181930fdd050e38e834106621c1c251814302d22eb4655835903260fbc00a41698286143c1a084a309f225940c98493002a08cc19c81d306f61eec3af8947120213cc43f87d902d216f41ff41438946143c1fe84f9068239440c88193002a0ce41bd87b92052050c656862514e5050e2518193002a1efc198923905ce1cbc0e984f30c0e050c5c043fd8946137c3838ec307f9143e1a084a30a1e06440c990351ca21c4c53a82e9195d143e28787131951143e2518193002a0fbc27cc3590a1d0d061a0833109f21c4c5d5450f8662128c1ad8191146113e6135871315e113de2eb86150c950d06198870709460d0491c84f703a613e45aa8267175913e64b2872f0466124a27bc4a303220cc4279833704ce28c40c980151d662e8c3df8e51170223f45d244f3894648e40c88a1f0326005419c8eb3169e1efc7288b2711fa2d421a0c3310e0e128c5d48cb904ce25945a981910326119c0d0851f14e600540e985c90246135c3848251194e1efc5f443318e3a128c0c98015068238b427b8ca10a060d041b984a31c5a13cc5f48647066113ce1a083730946142437a86891c5a13dc07b8be71ce6074c1198cac86831c1c2518341193a13dc1ad84f3032600549b28af286831c1c1a087ff19710d0638384a3068232ec26f83fd0bc6394471b8f150c9e4a1421343418dae0d0227bc70709ee221c25144f7894606442518e2d0e3a29ca279c70709e62d544a584a30e0e48e438e8cb889e7128c71684f30e3a2d4a279c71309460dcc6ad8e2d0e3a32da25ec5e70c9d128e046871309f1128637487070e06252c59d923918b9115e12e864d039e109e88385aa87ff2f9496a8c9a87fb32c41fe801518c213cc44387131ce6234465d80f719561efc5f543fd832613ca1c7c8a118b90dfe25490a486af141c484433b824a048c56a433583220232199d23901190c8e7a983af1e9d0b8e1eb840d092d0b3657a8afb15822abc56d8f991425079e88b808c82872c9c7828be4802b26e417182cd13aa1bb44dc871d13a638b491c898b0d66099c19181d30286273c480899b002a06444a841438646074c37682cd13aa26e438e89d324721acc716898b02861ee43d390290d262ba445b895103ce266a191c6ed059a27544dc871d13a648e43598e2d1316099c11989db0e5e273c43f8113092611d478742e38e0e275a166c7131371074e60981d30e2630b20e9cc131092064452781d3059a30ac91c8e2d16622e1c59f8c24859b1c7460941d398261c1c61740eb83a6) (ReplayFast.packedGroup 6 0x4a5a0efc0571cee07a47d841a180be17d2087d2cb04b9006600c810e829f1c0c5d040ab8016004c03f400f83be224a000c00f00e602340c992390156119c28f822b0002068424487bf0bca0cc40a741a1811a02ac28f923906a2198400780dd0dc6418c115800103260684114803d215e0a1c00a807f00c617ca143d0af0cc2023424692dd239217941b88f1701f223ea0d0c6cf06a219840469239001e037405585190a3e1b8c83185db045600047e7819100e6064c94688d321923994143848d03410a1e19581f50c524a342e4801509261bcc22584470b26018443c803b090213d41c18bbb1a0e182c92e422b878216b2000c00f06a2198404686e301ba48e400088d3045608a2000c287011a003c06d92390c520004153c2ff0b790a1e1a88661011a02ac37186630a3e146400780dd1f9e036c0c88073032648e43678287045207d494688d308460c8c24684a3054e02340c982e286470d44330808d01561b8c8318519001e03747e786cf0a3e0a1c114928d08464324732832b2472234c0fa80db0322064c00a84930896111c2c98061079200ec24082e3894603e404692390e3a1edc56e428786a21984371800f045742bc2de41c78a1e27220a7c5e50b92132c26b8f5f273102ae04692390326003c039819112ca147c330851d0a0e053c0d084a3011a48e40c9800f00e606444b2851f06a2198437186630a3a141c0a781a120c617ac06e80db0966484c1bf82a701de03e405581c70b5a169c4188d4f212601ec04d928504ba2ecc0768119045612dc143841b19090a9e153847502aa1d543ab90290fca1e3c1718a6111563212171cabf06790a9e38e82278e0632320d0c18f0c3e10ac3b0875908fe05520a7c08d0cc21474283835120c617ac1bf86e30a3e259400780db01ba064403981932472460c3df8301037208a40fa82270bca172426584d701ee4e643b087590342053a113c6290b8a3f8441685ad1a9e424c21483ab106e247c11e8fe51d62118c76e41c7801e03741a8808d2472003c4b280ab00e6064c33086cf038e046402f9121028204fc6af83c300023e542c482270456187c15387b709f613ca153c61f050e13cc13b8fd2850f1c74292422b82f6153421093890eda1d6423a8152844f3c9c0bd854d1ce610820e3cfcf0402089c82580630f8644346e2825d04563c3414381c71e4d0a1e77f8ef91d8e194c780422b84563d447a986bb1eb108ae12e81491dae0a1c0928421141a08ac51d42878a9a2b0c5e1822b8b32407a113c3c3002a12041918149126a0c0417f82530c52089a055c0ab00fa00f41be8229002a412c2d681f509020c8c3148149044f071c804422188aa39e40a4814b1c8103263388d34811724bc0ea400f8cc2003c0ea8e6d011a48e404585830b4d029690883cb02920534725408f8cc22bdc046408b801e023491c83c50be1003e330808d06a21b3c00780df0a32418c37185c10bb617ac04580830846130c8648f330336006c0529181011d02960469239001e19841a8906301be089c05586e30b82020c28c86cf0116108c0c984c301ce17ac86486850bb6066c799801b0442029415b890d0a3e064406484f909e61c7427d40c98cc202341b885251e2502961438327011f112c859401b8b2216140b7400f801e0a9c052808f019a21c406481f50a3e19841a880ab071247ec82385db1ece1b8a007c00f014a023c0668871019202340fa81bb00461c3411582fb00360504246845104af250c00a401b8cc20d4406c91fb0dc6006c97f86848457023c06680c900461c3400782a710e20d440fa81bb0a3e19843678b5f1766095c11586f302820bfc48282bb055e37d2115c08f0e1a029406481f50376147c046923906a214b429a85db113608ac58f86170282169c1ff400f854e029404780cd10e203240fa81bb0a3e02340c9866106a21b3c089846b1766008c00780e709860f5c2db889b0c2e08aa153c5190119006e1a8831d050e006a052c08f019a0324046851f24721984244848f0ff605bc73685a50a6a0f5c28c88710cc20d4436782a6811f02340528489091e34f4330808d014a0d44171887103221b3c06a808f0a320a9a171c66102de39b404680a5091e48e42d285350a3e0d44367801107ae036428c8fcf054f108c37141c7884204942a640a58cc20d44371833505c6029406a80691b52071c04692391ab618a430d80e90cc205bc73680a5011a356c28f819324720d4436780d90a3204447e790630bb60f5c26190c9081a1a1424684472046005471c82a7028e4e2c2828f590b92125c07c818e892f0e0c34842a79cd614142e48383031d0296330835102ca02940fb82291eee1b8c153801a85c70cd430d808d247219841a886cf06420b8c04785190dc6130c864840d091a112c2d6816e85c70cd430d80d500d2181c0b78321092e19cc04692390cc239b4190851f0d9e16b42d3848d0a6a0b8a30fc18f01f2179224bc08d0cc205bc736851f0d9e1a148c2865907ae125a30dc0190026035230bc4b907ae03b415a91848c0f19841a886e287973c8477e814b1c8907560ea83cb00291816429851704ee0fa22f8c0150b5a07522e2cfb10c6e3f922decfe10c823ec22c0c5c90bca132c26b82508a1f03e464245058c723a341d88ffc89f7283c573818315b913e61f590ed229113ce56f870b161d)) (q (ReplayFast.packedGroup 6 0x39fa14bd1db0c5e063414b8529019e02141a38713101a211445288068dbb2abc0b48ab08a0b20b428290068c63192431887de8d8b00ac0f480788d6b403c1d78ffa841f0f7410784d4802b3f7c00a8e768be717cc74646a38d463982357c6d903f91a960a38f2487631a9400a83b11fed1a9674083ad1d0d1a8e1d88fa08d2339ac1d88fbe8d07157c2b081e68ce33fec1d88e8a8cbb197468244d589aa2cf2336c283138919763898c808cb7298c0918c1a8ca71934069816e8c8f1c4c54c46338e0e33f2316c04900f10d9e4de8367129d0afe15f83008c4318844918c768c43243c3598957167e264a30fc71313d6256459f8994877339dc1dc8fe08c2f1c3c0fe460b95fa45ac4b344a380ee128c7444607968e2b8c64089c50beb0d0c28f45f387623ff22f5c70712b50dce3838aa682a3049427f847505ce03dc1b9815106121d5c35893148bb701dc0a945cda2ca39ba0e1c1c3126223e2230c46114d51496737876109531f9c254878e86c71c4c1b144ed8e3a24ca254c66308a9116e7ff83b11d1d10e629f90ba88430ee474543df8a6e14ac2e78350866f4a1488f432f806e015a191c52516190c3628b811320de3c72185c5c905c74d4c75842d586720cdc359426f93ea03dc132cc0301f2269a109c4db09ba07542c1888b0b56157c58d8077090e3a5413082130e0e05a4684421382d2084a130c42103fa1bec637421383fa1bec64241d18df6071a0d1c7071a1103560e880d48317129c25490f708b505c600686030f3e099438f41398e22428c34e84ec826f024c19141058c3a1b1c18684a71c0224b432e83e6819f0414067412f85aa1c4c1748804820b06ec0ca40cf86de14a408283e1019e0654288808d0f7a08cc08b91db04c21abc40284390d1211d446681190316036c0b785a30425033e0678529020a1c4c40087d505c636ba067c3e10a52136408280cf0e261f546d7866b0ec21d9c39988430466476c36d88070d12170423a91c50d8904161f08529020a04bc0ca8713065e02343d2885b04ce0d643e983ef10a209bc404412f832a0414294808d254a1fd43cf860303e604e40b8812f065e1c448ed86a10d3a068c09b87f28347180c0d1852884270e3424a8ff683470f3c0f9871f04ca0f7a0b8c80708ea1364406849101f2068c33487e90fd61f9c289871123b61e2c3b3883f0fe61a740b886db0556024c10682130d810416046852902b20c2c3fa86c709b2459c400813925d204144038e2b101a1fcc0d187e3263a1a82185c08d061614a419c808d0e26176c28a808d046620142e682e88bb702341ac810510120fbc2e6c26b113d17160ad91b88b673f842d2c3af1fad15c643485b30ae1143e28787f28873185470640b78faa19ac05b405d86d607d402e434182260d0213ec62d04fa10e421a8f4e8b3f308c37d8c208b3b40041d88e908b3747dc22a4597a3fa18544784225844a1f522c9cf8302dd163e638816918c5155e00086328a9b157c9d54535902a0eda0b9c1731d2d143e26a87130a1e0004428450f83221c4c38e85c924722a043838cdf1c5a2ebc0c989e319821fe481487b9252a2be226ac7a103261e8438e85c90eca1acc383871316c62d847168335144228cc26a8d1f16b239cc7598b5b04662cca26ac7a11ca21efc5ad82e716510e2644083891fb210ec7f84389886e2242114c28506923f3c0fa838923220dac00f822887bf173426a850f0f1a0f7a099c125026514b60a0837d2202220a291d0e51ab241a20d1c0f90345039e9ac82bb01ce36d228fc38300ee219a17ec48d169906260c48a8f0e3a29820c4c2fd1526147c511818914c1147e2918a6085fb298417e8a23103a48e428f452385fa1c1c54942fd903a064c7168953146e0d64133851f0fa629ec71b85e3148a0bf446c451f8e262a420c4c81d0a3e48e40c4451f8e022a42287c34324c914161d68ffa89fb22a404244f58e2620021a2c347068a1aca279c33705d106163cf8603101a200435088070cd213440ad83650e42030409283fb030a0acc3b587f30fca479470d43df813a17341ef44e58df607f2102c6570409137e3e5849916190e9e18f92e5074d12de67b8e2d176d0eae24c838f142d06be18f8313035d01e61d58078876f0eac2cf438787560e1a1c2c3ab07090e561d5839487270eac1c9439187560e4200ac3b70029128e2cd801487730ee400a43b5876a0052243c487002911ce239801487630ec400a43af875e00521d6c3ad002912662ce8014871f165c00a432da11e0e3a195c32d0655125e31782368197064406541338a0604ca02dc57d00b5120626a858e88fb49bc48d40c989ca032223bc64508ed11ae29e875a88c719843364455916a023221fc4fd241510ae21f8c9e872f41340b7405b80b60e5c0e544298df631ea210c7070e26337a20fc7070e262f3220dc7070e2633da206c71316f90ffe79283dd1d35042e009810a82770df434140cd827603340e683068797133c400400d801a21741358736879303a430d8110870711f400a426381ee0d8409183830932098a1c1c0b704a21ad44564351a0c624dc36f433d80ca49ea198c5631b6509e61058557047609e43cc87970ea618ac29143238fea20042a782e3a2ca133a037c59100de2212143c16f23ae1932115c57f09be441c28c848f0b4a191436f893f083e) (q (ReplayFast.packedGroup 6 0x295a079cf4f075e3d4a067c0632219032e0e184608163096c0698258815f0e8c0b740a3a0b20e1a04acf3f0019023623f8fd08113156c8e6400d801a0f82042ce5d1d25005e18a87fd1bc60bb2007c89d25ba39ea006c0a301961f5406780af06a6187404492370146032c058862f0112021433580cb015e0d4c30e80890e3e2224350808d0146005c04a880101820be40679237001a19e44038f9f1da61434200812f0cae03a430d86f5028a0c4c19e800e819f022406588448163023400b82f901621c7a051c0cf015e0d4c30e80890196025440088450c061a843cf80c1014607c43b78791093a1c7a067c0af06a6186430a861d001a02240658845019e066c33a935908d61a2440380951002180c35080c11ae61db43d5812d11d61c7a067c353001a4a4429480af0c3a032c04a808d026e090a063cd591afe193a05ace5703c63d92057c0af06a502c60b890c0815f022417f800d0c961704041864d0abe032c04a819509ce02bc058880704d236442db88608163211404a8801044a1a4c165827f254502be0068089019602540579291016a13dc0d7822510de201a054c4790c9502261a980c7019602340fe81030d8e1e7c0678095100202a4301836503e602243ea866b01e617f435083cb018217143b5876f0eda09fc41d87910eb220bc12587f3037a02c4118866512e2046404a843308ea05dc38a40f3812a200404681fd243e201c99d876b107604e2044c0cf02be00346a88133228e022432540a9819e0dbc006861d052a03cc3ea8285053a354412e80a9205e073459c802281e7023411988070c3a1e7c0fe866b01e604e641781390fe503ce14980951002049427f808d03fa040c41c883f20521e8c0c0830906520a6a063c353001a032c04a808d1002033c2d79291015e139c05a801712320d940779337100e143490f88c50c3225741f380c6819718bc04a808d06a600343898515010a033c2738233100a39cc077891901e5031e057834f065608ba051c0950146211205bcf2f03ca3c2204ac35311521f7c04a81bb1b8e02dc06580c702ba11d47ef415d812a06ec40388650d2e35043c340c7812a0bfa05bc095016e22a43ef82ff02ba0a5c0dd80cb092a031c0d6807d021a43a40b88e671e76051c78540c7812a22a43ef80c70196125405b82ff02ba119c14b818d0a5213f40dd818707da04646f580ef02c205c47d84161812a22a43ef851106ea0bfc14b86d102c205ac175817d01be35840b3417d86920dd445487df012a05846ac821d1aea05f40cd86ad0c2a354a0bec5a10c3218c20b3c34902fa10149468422818f031c1f680cb1ac5057604a82ff016e22a43ef8095052e13f40dd811723b618540ae913f02ce15b40b88de682cf19f4102415d812a06ec6e38945012a223427e40b7812a13f40dd808d031a14a426c815d002e223413580b7108905760ae809505ee13f40c6852909b206ec0468017117e371c7c68889037e3734470884a82bb025427e818d0a5206ec3b9872b0e820d7c12a871e828b489c414864e82871934431816e8203140c1c684731b160402098c6c1003a1352097d2d10d02193a08ac4dd0782147406e84b320d104163898c3e8203140c2398125071a050c99983f281fb12ac0ce40f5824a3702051c123100102561a9818d019d005e0fd885a801b05140828131002e03f436b8095052e040c067834b0202028c0c2800d025d028e30e864925160d2c0af828506de458c30e8295109a045470084b1094e03d406c80a305a2097208ac5491b7e158c15f4101812a04c4067810109220d2c142836f002e03f436b82971f66003430e8295220614b44269386801b00340c241058b8204540828145812a0a5c07e84f50e262034403891d1089041600b80fd0206025414b80cf0e26200440688070f3e1a840ad872109a20fec33482b30db61fcc0588104822b0454098834b052e025407e80170e260612099d1190696033a098c0fd012a0a5c36b88770bf6124408087131002203440387d5024a03ec7ae85391e59045614b8194802f025414b801710da124408081411b3d005e06780170262080407e8095052e0d3c2d78e1b1002203440386a10c06143c1fd8132802f033c04a8491026203f436b82970b5e0454400880d002e1a8430180c10cd23bd490d8ede82631c4c07e41158b5e05dc2d7861b01d202bc1a7815f06de04546e78e85048637e40fb8da905e103f6046862f010a03f414b80950262033c40288090a2a0d6c7398d6f01de1a240a2891881fb03f4098c08d0fe903f604a808d100a0a5c28a80f38daa03cc138871a81e713cc36a40958c5e02541198084812b1c4c8e8823f012a14a41a582971002203430184d10cd203cc0578243099e03f42e0813081fb1db43d5876b10761b6c1828233108a048c164871e81e71e7c08180950a524744406866909a20a5c40084cf0ed620ec36d882f0b824edc3f940958dbe08fc14b84f502ce033c26c83470a1a1c4c42286a106c219a4371876b0ede1dc43af883b0f2205742a790310db6024c07980fd0b8249d430180c1012a1e7c1a482430261025604a820d0b96170c10381c104891b8e93a84ce8dbf1c4c4064131826208ba11fc50d24ea0a5c36b88770bf608cc17d8fbb0dbe3b8c0fd823b047e3e7c91b8ff48dbf03a430d8115235e3c747a5814701b6) (ReplayFast.packedGroup 6 0xcfc12886cb10ce012c25087610ebe1e8c3dd813325ce19bc14f81e9005504ce20e8a9681e318fc0df812d02263c3438e8516805700ac5c787770d8902d605a8091037e04b4089864f06020eec78b8fd70052155402780f1070a1f243a1807903be1cd44ce40f182263c5c17192df03be0fa205ac3011ced02a61808fb0812306fc05a80f1026639c404881451e22193c1dd80a8812317ec7ea8091025a41bc08982830e2e1e4c7884133837e04f40994145837e04f60968112826702d4099813d1d1504ce0998137028a03c40d78141122e04cc0968145037e05cc3028f1a82e704cc0a280f105ca08c4123414581e202d40df812d028a0c044598340826702d40d7813706fa0c0427440f18002198405a81bf060204b41e3932f1e3622cc1f440b5837e037409683e70602044c09940a99ff6013c01480cd028e03c40d780a900f204dc7aa8e1d06fa02d47db88b303c642e47cd40b585e63f140f18fa6815303c40a38fe31eaa03340d7813702820df4179917705b207c47e282c31c3a05cc2b880b50602461c6aa832b04a607e4054824682e71cf43158f7d1f4d03c60a68147009e00a40668fed1eb63f3409b82f31f5a15f40f180790e7a18ac8698f7d072a0b0c89e40cd819a19c204ec19701e2027404b872d0ef606aa066c0cd0842403a066c0cd030e0052066c0cd0b5a1df4008939b03863874710818d08960f5c2dd864a819b16b43be939b0386160c16091b3210607cc1f3902502be20440b9813d084e033209ec6a51ea9033680d815f02e6011c71f8e631c9a391c2bd82c7006a03348ed823304b239c411d8b89018602fc51640cda036398c163857b1c7e011c09b8e710152008411d80cd018602fc23c412b880a3f0a08ec64d048d02e6180902305fd027e3838cec80bf04dc0d281fc80b70d8c2728c8c8043106c21481fc803b15fc2da882b0336064c10381f323e50056243801512d2008200ac487003a06f405e80151f8208ec02f805b0b0615fc7fb825d0172402202dc05f090e3f0400a8021003a42a402b809f00b63fda04fc05f105a008202fc01d090e005401081151ed606f405e8fc1200a079411d858904ba402431b8ac680b71a2c1d9403b8256477200ec01d007600541da85ad1f4900ee01083830076420c08a403ba1c2018400a8585231a16a43bc80ab007200ec2b088b10dce10b40f38b4116da1c5c5b74021802a17c200ed14b07620d2c08a80151f461bdc2c2918d00ae16a43bc80390076208c2b0924307ce007421686dd07022cf200ac213090e129c24a801501ba127404f8ee700423e8c2c290a7069d0086243801501ba3ae402d80810041016e00a809f004a4482010c01501ba127424380210afa3fda010c0150156121c00a80dd093a3fdc75c834b0476014c04f805f042604dc010813d08660b0c02d81cb07e21e0480487490c8a141400e8d48813f005406e849d0696129c24a84871d723b9c7a88ff70066020402a809f1f4608ec08dc57d0187030c08d811d0991030e0cc872d0e521e143a881cb0246030a04fc0dd1d720204019807321c2463402b868b0076065c79080e30e8e1dd4001809f21020f6c10c4015894e084c1d880152735129e1e5835701ba0ec49cd8212893b084c1e5849501be005481b44958426036c1d880151145084e08a81d50263018c2354015802a070c0c6808f0b0616ac243855f0ac604c406e8212802b08cc17f882d002912463898bbc83471c4c0d1448f998605a4672448d8f7e091a244c24b04b2149a23cca570df62962239c70318f511866888aa3157e07f21d1c15f074502be0ea815f015e34f40b74453800219840b7846101be0a1c2294461825a00049c9846102de11ae40d864c88c319849c9816f07be424222bc301077102be000812d01be4e4c0e080ae88a70f7c16043c78cc20f1a211c89d06810f861f08f22880b0ebc7df4401a0260ebc7ff43eda0020ebc80a43e5875e3e821f1cff91f863e941d98ee887c30ebc78f4371a00a3f0477388191f4504561b8811486970d2c7e043cb83020f94259818c875b04dc0d0437f8e520dd63c081ca826308b4098437186e20eb47fc4371876a045205ac0b503d20774731436183020594821435f91d223bc5344357838607ca1a9d241256d0d3e7ef83ad1fad0d2e1d68fbe84e709cc56d809d12c504567fb83af2009003608a800c867b3694006432ba0ce0032194c4570019084e109800c8613148c00643058b2e003217ec2fd00190be687a800c85ef12dc006406f80de0032115c22b00190bb6872800c85974a6c00642c9a47e003215fd1fd00190a761bf800c85370d5c006429791ce003213fc371001909a6333800c84b72374006425987c6003212ad2830019092e47a800c848b230400642439f12003211fcd29001908c68ec800c845f38b400642258d2a0032106c8990019081e4b2800c83f74eb400641f7a74600320f9d135001907c63a7800c839b41a400641c38a0e00320e0c489001906fe247800c835f1234006419589b600320c9c50900190646285800c831b147400641878a3600320c2c4e10019060626e800c82fb155c2e74171801a23c42da91fc82d74aac37841678a3200320b0cf812379057e728800c82bb003426e857f08a504e647f800c826f064400641339e3604be171899c825b064c00641038e26))))) (q (q (q (ReplayFast.packedGroup 6 0x2be3678b1a807304dc0d080ab21a24ee489093c507c204ac01e807302320014233812d007208cc04e887b0002054c3aa875720521d7c0578a0f1b82071a057c3770e3a289c3b4860a807304dc0d080ab21a208cc890803907ce178c01e8b1b013b492495984ba812f4f140b74071867e0542031c36905cd001604b81bf00c600143df83010b6500160df809700c602a404e80db03820eb40028071039a0f4425c83e7015e01843d793090aca04043268f73040a0b3c1b590cf05de19d4180410182ce06fc04b8063015201c400283e7039a12e404e80af00c21ebc984856502e2091a057c1bf012e018c054812b013a07041d68073000a01c40e683d107ce04b409b816708ce02bc19482f10bda159482880ef02aa1d543ab87dd0fda1d7c080810d20621c74230410d8bca09d4359410183fa40c44e0894f137a049408040af83820274002807100c606fc1d680db012e02a40b380af021a12f46a19249163504363148833060d02be05488f1023902a617f85b280c7027406d81bf03820eb4002807107ce025c09b81670b5a157c32282eb0bc616ac85d8d430b0a1bc402b825d00c6008402d838d1f7d018e0108b1b00b60e34031409d800a01c40e684b907ce025c0b381c1037e05bc2d6855f0c8a0bac2f185ab2176161437880211636016c1c68077013a39d46d9883d2611025e03881c1037e34f410980de80e307040df807101ba059c9cd84570f7e025c90a8f831255025e7c1864c80e301c404b80050166037409b81c1037e065423385ad0c8a15fc56980cd0b56447c88a845b085e1b6407781fd0d22002c1178b1b00b609c455f8a28813b008458d805b071a01dc7298e5f03ba39a204bc00502ce06fc06e80b302f201c42d6864b0bc6177c2d590bb0b0a1bc41f58b1a80e303740b74063941607740928f3680b32ae43838aaa808f0b8c26a40458c9a0114325400b959209ac1388b22800b00140e081bf008e07e400587bf222a13ac04b400b800a011c0df81c103f24e6c09b8005008e06fc0e0812d03f2002c04b80630022027417f805922da0b64179806503e2037c58d80bb00ee0fac69c88ba80b30bfc03181bf0d22059c02c830503e2157c2b0856320be033422d805707d601c410586d901b2095455b409d808e06fc12b4063837e095c09b800b0382065417f806322da0bcc09f910103e20ff427c8b1a80c706fc04b869102ce438c02c9275060a4ad42af85610ac622c4066845b00ae0fac04e400b82ce07040df800b000e0df44058691012e1efc08680591bea49d403182ff256a0c3c859830500ae0fac2af8561019a116c04ec20b1041025e180825680c749d40744059838206fc21c8b1b00b6167403b8e4b08763a02023c1bf0382001403180dd01b60eb405580af025a011c03f81a70f5e009401e8057032e083c054864b2532043c373855d04563dcc26a86b3045e0ffc07b843903561dd412c809d012e3b9402c8ece84b33ad474e8ec10876016a04bc3dd012e038c7aa40a9815e06fc0e083ad01b6037402387af00fe009401e8057041e02a42af91a0841f065c7e18f531dd23aec7f08f23010208242ae830101c60a4c23440a9837e011c03f81c1000a018c06e80db075a02bc05487bf041e3ba47fc8055023e3f0a107c1bf0abe42ec2d58075208212d418f80b8808f00140e081bf00c2011c087c06301ba036c327864b0afe16ac2b1924300ae1b9c26a9347021e083c75a8e9907663a9a087cffb1dd60ecc7d3404780c2011c0df81c1000a018c06e80db075a02bc0878fc31e7a3b647558f8f1f7e191404080330afa08f4061410f815e06fc0e083ad01b603740028063008e0184054817305fe0b0c3df8007015618bc0b3811f0abe19142d58305021e08f42b58075040209647d08d45004109660e587830f36107c13d411f9ea63ba475d8ff9023e3e920b9cf971f623d147588edd1fae047e2be8081047600cc06140a981ba036c96e83010152015c7588edd1fae1dfc7cb406380c605ca057c005037e16543268259015e0c0472a85a4815f1654002864d0c9e170404181bf038209641d680af023e1efc139807f00c60b1c02b935d043e2c6c48685a4858f06fc2ca800504b2070408f864d075a02bc139807f00c604ac03083e50526169417f82c3006e443c3ca887484e71efc1498595000e009401e817300ae04ac43a87750b4a18ac17f82c3221e0f9489c81f1163509660028595038206fc0fcc5930c99047e0df8498815f06fc72a80f2800b04dc0e081bf08ce07e412c838f037e070409b846703f209642d6812d1f8603c405a817d058e3d4c05780db01ba0e6c7748ebb1ff209cc019830b04da0d3c092811f071a21ac002434f96861c3c1a5c00103f90c2e56f8125141d02be2d680af0946125a163c1c1037e0eb4779816e84b316b42508ae300ee126474483ad1ea507e638e85ad025a04dc12c8fe106020bfc3df824706be07c48b681f91ea5096626f83ab024a4e242c0876d0f7e1d642ed82368427018c1d141f9824a06f63898d10834b0334195888b0d5e116a0b9d037106a19320a2c52f0b5504f6042833703ce0d02078c63b0c7e3f0a05acfc50c82403a048c091016a0f0407883011f6218f47f040f1816a0f0406e83e70602193c18540b5812206bc0df8467016a04dc09680f10996214c2f2849f09a6) (ReplayFast.packedGroup 6 0x4dc023813b05f1011e14e82f9002a0c04005812d002e11dc08582c503f641fc1c4805a802f15fc3308001223a02ec19a810103ce418c928831506260c5c18c816d025e0234108819f045612ac2dd801504b60a748bf8109002e050402380ac811b04bc0b68001223a198405d9063062e0c4c0f3857f02021a0c1a88657011a067400a9133265e0cb406783c4815b088407680ac833b0244249412f82da000488e8661017649442bf81010072023c0af83c7025e183c72a8df4825f095c06e812f1e2d05b605d857f026b0404180410d89da299a07ecc7b1696272464b902b18dd02ee000911d065602ea067c0dd007d02ee000911d0b5a02441038830808f006401fc36d008d006601f8019017502be1e7850307e6232c3f040ad81ba036c208408d8cc20434831404d8af601348e781c880eb0f040df809125ba04b408984bb07d23c5a007c0751a4e1aa2005c00b015a064c11f812d001e168432283010496422423e8313015e02342f38687001a02141a0408d832608fc005812d001e168c18085a1015a19141259089062602bc2fd830d08fa044c09b86e90c5e0d040678187011a10cc34d88610a8216c492d8085077e036c09a80fd1fae0fc476e41359f723b847ed8f9d1ef609c41d940fd81fa20943e88fd70aea0e4207ec60d0c2215dc69d408d8626064c1828141011a088406e83a6819f064c007800b0602168c182823f025a044c09b8039031a05041e08df4815f198407e400f832608fc005812d022604dc056822f026a06bc05781f102820bec897800f06820ccc1f480cf1df502be057800b060102be09a822f032608fc056800b026e04b43268619030e02bc0d7912902da1f0c81d816e82db044c007834107d20ccc0ce8efb0406033a09ac64d0c32064c096800b015a08fc1178207053a357c0ea823308ba4b7417d8422815f0ea405781af078502be11781db00160b940c9823f025a044c09b80ad02820c142a285dd0aca08e4057400b826e002a046c193060a349c03a90fb0d5a092a005c0ad011a08bc00581af032604b42d187890bc204d4039864d0bfa1774233823f030a05b4952886682db1acc30f816c842707c411882ff26f90616096821282db26f44b186b3129e126c4c441358c9a05bc08b8103a7264432046c0ad0326002c182808d0c32166c0d7822f05fe05047a281351f62040c092833b02da306a08bc65301bd02360c9830505fe04b400580ad047e08bc12590890c9a0c7418985a10782166c8358ddf05720f246ac80de801702b4005808d022e41b430c86451abd02360c980ad0016178418283490bae081c11f822f011a41ac4308dc5028219146a682ff21120aec1aa80ef1e8a3ec409a8103266e0cec32d816d84d62e2a081c103149904d609481230c8e196a046c193015a002c2f083050496191417f808d0d861ae47f9408d9fd61adc7f8400b832606340c284c5044a081c05685c1047e08bc09b808d042a08bc0c9823f015a08940c68137040e44b40c284c50b82085c952816d0ece210c93581fd026a002c1f7421788fe1acc30f81fd06ce180479683c91de908560c48215137e1c4c4fa408d844a0234109c1890b8208bc109821584aa08546328b971b0e31c210ac491042e2cfc65e4213845e26fc4c789e7167e1aca046c0ef044a44b411780f90d66023410a8267042508560fe89bb129e26f4300815b0a0610541594155835e1f0a057c31107d23ca2056c0ad0326096c1958090815b085409b81930c9e168c18282ff0c9616840aa812d045e47fc11f80af00fa0c3c88980df010a02b401f8ed104420d040d78187064e488415b8319219102be0c9864f0b460c1417f85a102aa14f4096823f015e05048d681af10c2101c09c83bf1e2e39dc0a68fde815f064c32785a3060a0bfc2d081550a7a02bc437821d001a099210ec64f0b4616840aa853d015e08c46a6864b040a21bc10a8193060a0bfc096822f23fe08fc06f8f4505fe452417f8341019e4d5c2b688f7043a0a92067c26f12060c2a057c2150326193c2d1830505fe192c2d08155025a08bc8ff823f0da218bc18e831306420d5437780cf035e02441e080af01be19640c384c31da20f6405981b7010a09bc7a48f351e763cc413c8ecc84df0cec185818914160fbc4a440cf8326193c2d1830505fe192c09685a1047e089414d80cf078a099606e8f4505c6241a067d071019e3a5c11042158326193c2d1830505fe04b42d0823f045e09bc11891db063a0c4c18f83c901d2186c8d7821504ca0a6c7c0421581220854950426f845e09bc09b80e884df193c2d081550d36163432585a30a7a35341028193025a08fc117826501224d5c09b83c884cb036c1e2425993d61c4c4de425596821c4c5b742138e262652105c369091622aa0fccaa70a0633da0eec2a30225028e2ae80a32101071e4ad8701129d070671a81f283430cdc71b888a82f31c4c1b941558c9e192c2d19246823b06a484c83b6821f163c383848e821b0c4c11841018b360caa073c6d901cd03c621e8c4702462a5a05ac0f10169039e132829301f609ba057d2bf01cd02761e883d303360e7c0114097837e07ea01cc1c3035e0632004c097026e00e400281a108a211240c381a1015643441199121277200f409683e10386207c004809d07d202bc261927f0d6a193c148832b0b8d)) (q (ReplayFast.packedGroup 6 0x12e48d390bb08ca04640a98755205203440c4851f038e2562068c68d0ed102e6011801306ae037405c81af0012070c1f381cd015212e41198465048e1a9c45340b9897a19346a18f732491029e7628e9f08763ada03fc25d06d619da038c1dd05a101a60c0803880bb4b5c32d403d85fe0504034402380ba004c011803d07860bfc0d781bb0282138c034c2a701e23d1202ec03d00f605b4053809b00fa0dac145805d003e4eaa030c34526a207f202ec023249203740e7836b00460f9c15588a700ba131c1189086807b004c01180ab002a00240c881c3007a438403083f7039a12e4232805da27212ea01ec0130046492401e807f0a66017405440238a9a008c06d825d10aa16141b5825e804714ec2df815c802701a401180710172004c0e684b301a207cc2c883bd03d90346034802307960ef40d787388173160c89d83e680e3008c034807107760f2a038c06900460f9c1558399022e073425983bd03e5008e03480130046037403881af0f8607b2038c02300e102760c0809c804701a42c18181004602760cd90250baa169a011c3bb0abe07da009c069031a0274009852b073a02e43098589004620f4343864d08aa190a011cd59039a0f4c25c85c110fa0c0417f81ad1cb60b6484280228173184c1f382ed15a601040ab83d3037206dc01182a1117603b4036c2d905fd004e03480b9031a027406b819b0ace0f9c1768223098201c40d79071033e004c2128ddc8027159c1f38041002644dc03680d10ad2088c370833d0d0e0ab40d784671c361e2405a85e5093e4a9407c93bf08c21c4c250419f80d2063404e80b90336159c1f3913700e206bc2b482230dc20bb41e984c1033e07fc3438d330f12189c495419f8ace463a05cc181017106360c085830ac6066c05cc3d1204a35640e6409d813a0c2425981f2813b01a41de81af0a8501a60c693cf01ae05e48418181002a00244088191038611141b08e7b08ae0bfc05c82a1055a04dc3329017064201a4225830f01be027405985f9018e091a0c6c17901ab420c9244069858201a406a418586d602e20bcc583105a420c00a91a30ac60faa0b6c16307ee069a038c0dd03a9018e096807106b605b4031812d00e202340c289dd0e26098c6688c330e5e05e20c2c35b05ce23f44d6871d00221cbc1204063825a018c038c9bb00e2319a031c06302f31c742e44063825a002c0bc8c6f1376018c633417980160d6c0b6c70713ca0b9c6694109878a0ec2008c10904c2002c0088015025a05b40bc800b04660bfc12b8583089e16ac12582310abe158c40d8699272600fa0bcc2610212002c0b6815f046604b4008801502f2192c30c82ff015616ac8d892af133a3c5a0bcc5c108ee157c0418d91234e111c2db8187108d05b61308109001604be0c88014821f3ba41d78ee480230424130800b002a064413081090016005400882311022064c09681372252193c11786d102be21842f0816f09aa061c0c286f323620f8407c861f1375004608781370c9e17040419129001600541b7812f015211ac2228011030e0f5c423412f852e241c079410f8016002400a410b9e7a19047a941098b921c744798c6c820b159410240cd9f8618d47e3409f8a5e4ae2010c09f02f20414066812f00410336087810518f605e409b8a8b021627b419c8109013e119c672871311a245ac07c886707de33dc676876100e60ccc71b85e31e2a06bc3d180cd16d22fec3319280820b05e40c68e37013e002c0b6849304660bac096813704b24a940ed8105033e1c4c671419f8e26067a0c6c09f001605b4249823302f20bac096822f026e044c17d81e7135e305c61d8b35171203e40c641e783ce267c5eb8bf511da290a0f3c1e713ce098c0c441e7924e03ec4de898d0d6606361338f0a8217042c0bcc12d02f200840c6809f001626f40fe83470322076e0af8233026e31c460b8eb314bd0636087871313d60bdc0c6826b1601067e7598a88831b043c17b835906720fbc1bd8ce30f72057c814813719d64cec5444179825a05e4117800b066604dc0c68c63172a197c52f875d06ca40a43128c7302be05a4638418d826e002c04f818d03230014249418d86660b54117800b02be08cc8ce818d197a27646188eb314f106360b489e716ca3c145d84179866604b4087809f18f6330c4f68b690fb20cd43ae8a8b20524e24676815f035e123a09dc4d70431043e08781790275043e087816d013e06bc09d8e370bc63c54942911f0c9d043e37480210cc205e401c816d0dd2043a0bcc16d066a1c1c52f8c71030631ca0b6c005013d04ee3748020825f382c2f183190c9608ac327409f802a002c04f808f0041027e09780150016027c639412f825a04bc00a800b053a04ec63d8a8b13da39cc46880ef05f2339209dc707025a04bc00a800b137a297c1b4818300420b9c63887bf17ad04be00a800b0322096c010410b90e60082084c35b06b9033e2038403092502ee3838a2a815b37a469c8b1b03d2078c02b905d1ba502362498014808f0014023408588b61ac42ce405f82f2017a01fc22d007d01be37d8b4a808f011c037808d056207ea037c29d05f202b40238015001606540c680171636016c05d83bf00de025c15a808481770e2484981fa815b00540058137002e023441b910100d6452458d408d853a0be2023c29d025a) (ReplayFast.packedGroup 6 0xf0405a800307b205f47e18639202216d400e83010e3a118c30b400380fa00341e080b51f86037475d80350066007402883850f8a036c3a580031dd100d610082090335007600683c11fc1003600a800d077e00747f0801d002a00341df8fc3002a0374006801d077e3aec00a80db001a014c00e83bf026e4014774803b1ea600d435c901480a315742ac8057215e404a01dcfa504760204019812d02923c8c0288057249200ea029c7f102d900fe0058b1a803b00743618fde803b003401f816d003a1b0c7d14051a3920ab404b8112803b00fc00a800d077e036c2b9801d0d861af48b7900a803b007479e8fc102923c3201fc015001a0efc06d813701d600d401f8573003a1b0c7e0403f9f461aec7d5403588b245d200ec641002a1b0c1b88fa30aa218ac0f28534801b00541e180dd025a003475c8eb1007e007401b803500ae46d474d403f881e106420b8e9b229a3afa00ec0dd001a3ac40c58eb51d72007474e81491d3645bc35f8ebe803b037406d8e991d563ac475c8015025a04dc03e829d031a050417082f901823b040c480bf086a05ea006c0db026e00fc0068ee71dba007476581491d9e050417086b91de1007606d800d1dba3b9c76c8015006604b48da805704120074207841702260ac4777401da382028a006c01500fa00cc01f800d01b60374096813700f602040ce801d1f7e3fdc7eb80531e9e01440a48f1f236a015c0cb855d041201541c380a30f820a4c8b4872280ab103c20b811305623ffa029c13f02820bcc17080e105863e84800819900a615ec1bf403f853a005401c815f0272062c3308fdf1b7e1afc7f3401d80aa005403d80dd01b600340ce8081006636ec096813700fa030c7ef8fb1007e063409f81411e2e03841618419003a10d47f4854b1f2e067c2be8374803b3c5c14e82f902f6268466283f1255e4d4c00e8fe4807f3ec402a8f4502e610dc4da817b07e23f9400b8477007d030e17f801500f6037406d800d033a02040198dbb0586030406189b5256a44e416b805704fa07c40cb80c5002e016a062c055052a026c07087290ea21f34062839507e215e480e40c3810200cc08d80c31f463e3c79c8d45086e05ea061c0550afa030c79e8f5707e210c208dc055010200cc00b847700220f747aa811b1f4d067611a92b5047a005c407801107ba4d1c11d8fa681830b0c02a80db025a04dc00a807d00f6063409f82f305b20b840708231033e1f340d08393033a08d411e80c1011618a20d0c57d0af23eaa0cfd0610e5206642908fa31e0e10641c3419d8f021f340e583951f4610d47d5417b804205ec674418b802a00e40c582fe825304a40e4419ba4c2015a0c6c83702be431200ec645003904a6094839482f72bfc13b8c7282db44e414d87c281c7020401981970412038c3ba9080828b0514009416192aa015a0aec77700f1056648992bc82af233c3c741558d7a4062082c5b50209054e08684ed0e0e2a92074c0e91d6904560c881148277172409d84ca824f29040928bda81db242c4a740e9875e3aea05dcf39028e3c1a05ccb75168502ce1f182091d75027e045809f00160642046c6b107d9011e005808d0c96011c327409f8e0e017c54d83390116027c0df81891cde4b343b084a91495027e0c8808b802a002c02f8015001604b404f81590666023c12d84f10042022c5318a1d14d60d0c36480b3031239bc1fd92cd0ece29042b78e3714b902ce00a812d0016027c045808f14c611d41998a1d0cc20a743df8a4103660c043728a0e8117096c259833300161c1c04580bb016606243a287bf1506292c0938a188167002c0478a9b090a4b340398a4b1b42040204fc5eb129d022e16a833323c102164fe84f312b5008e009809f0a5e008c0b781550115008e009809f1cf60c0417f80230a4e0214123867308a902160c9892c8047008c0d78013013e39ec17f8301010a1224009809f0a7a14dc311816102dd021600986570d3a11541234023802614bc0454013810a008c0098108810b008c009808502dd027624f85e511724efc07c8408810b02cc04e819103860214011801307d6006c1558ad304ae0bfc16f82f308c902ce042802307d602e418082ff00460b7c00d8d4f05ae44ec2fc9137016607c40ae40b38df2091a042c0b3010a055c43e80e90bde054c05c40e99ab2158c04285ad209a055c43e81b70046037c09b80ed01d102162b180050046004c04e81a1217602120abc5c101670f9c0598d7e82a7087c486824681db02e417f836b0046004c0b7857106020a1481980ed07ce35fc1f540ed81720c0417f836b004615c41429033002604240d7816f0abe45ec17a81bb06fa461c1f540b98046452401180b90046004c0b740b9a09a077a011c137004602e409780ed013a19343c484bd1ee647a492441179c6e08342f1819c81db02e4097801301da045c1e1414f868e325208bc14f0d12008c09680b901da01cc06e81cd079a12cc987803d11e2045c066827704da05ec5cc8ba1041628ba0a7c023025a02e4076807301ba07341e6803d03e218a408b80cd04ee09b40a74117800a119c24f85e509a605644338303067205ec64b843f191103b600685ac817302e41ab409d8b42168c04e40b981720f0400285ad05d606840108023025a119c0e180730026037478a83e7039a414c030855f0baa))) (q (q (ReplayFast.packedGroup 6 0x4a019c015001a04b400985ad03220014348825705fe0c04119803b0afe191488f8101034a116c58d81a306f2147c019403b802a0644006825705fe08cc06f80130b5a192c2af8d590b56161401d83eb005f000458d4013802a0644006845702de0ee417f823300260a1c326864f01be16246ac810101aa2c6a009c015001a115c0c883b905fe08cc0b7844f025a0014123800108a60a64009802e808b068c2e68d2c807b02ec730400f8c96157c00785e30baa469c58d85ab0a6e004a007c00d04ae1a4432585c10106157c00a8167030e003c90c80450d9e174c261844d234e111c2ce82ff0602061422a82af07d617cc8a986a280770364007c00f002a092c00688111a7e1b440b38187025e111c261816f1db6192c2d6402f803a2c643838606801f00bc00680df001e031c1f5400f801a16b403b9200801b0034001800f0002002433091070b5615fc2c2812f1c0604b406d8005005e097411e803b163a2e5c2fa898880770b543838bbf0a3e265a017c25d047a2af43838aca801f000c00780090076192c2bf800d005e2c6c0a2801101ba16ac9218563000a04b405591b10dce0ffc35980f903462d0201dc00f0012191401d815f0abe00bc00180db163616ac29b858500260974008823d083e05a45cb403b80060644006402f8012003c001802f0abe191485d824a805f003c09680090006192c2bf93ab008e057c11980ab05fe447c2d591b11fce3c5c7f192af01cd0026007864f000600bc2b2803b022a057c40b8003001a00bc01d812b0b6642bc007864d0c9e00f42f1811502be059c0c380db01ba04b4082856522521bcc8d883e1001203cc23280cf0d0a0a4c08780e901c6015a01ec003001a00bc01d811502be059c007864f0c9a04142b2867f019e0024232402f801e1934001802f1caa000c200402f80060034017919b007a04dc8bb808c807b0034001919b0b6500be001800d025e0014055812d236200ec05485b3025603cc1f0823301ba036c1808455163600d409080e9005e00f4870805703d6083a01ec12b023e07941f2403b800604c40074037806a049402d4033874218040fe400f800604bc096800d0b5a0014039800f048e00cc11982a6801f000c00785ad006e4f3c06a4037801e000c00089150b5a02a42d98301065611541a681b526ba1594339924900261fdc328403388ce19b432e88670672053a007c003025e16b400782a704660076381871d15cd003e0068005025a119c0398b0712d608dc571800105aa219a001c0dd000600340df81af078201f403d81a7003a002c327800f039a045c25e83d31636498404d801300ae0a3c0f580510975003e09b800d07820074327864d0016003c03e80110002498401b80570202162c14681e10599007600683c1001e036c0968137000606fc0d7807d08ce01cc02980b50b7a19047558ed906021544019808105260e143e287c90e961cc4050820124c2015c2cc81a8801f04dc03d8055025a000c00e8641001e069c00681bf035e0f04233807300a6002c326803d00be0184038805b15be27043678455069a00ec35b80f90562076405b407180e6003423381af037e000c320812d00a6002c02f806109f607ac02b90af26ba396c22a8355006a07f4266847a80c3062463e80f51909017e039800d08ce06bc0df80030c8204b4029800b06ee0de402f8867013e2444319405f801604b41d08001020213bc359828d0c11014e24f85e500a6027201ec055007a0a1400783d9001a06bc1e0807d08ce002c326805f0b0e041490b853f02024d5c3698d2700b600d407785310881017e02f8002807b000c00681af07820bfc09b803d00161aac02fc6b71fd101560068037860201d200ecfb106020a4c00683c1003a44a4326800b0c5e3ec4007807b034e000c0d7807d05fe0a1402886cf00020d3423181d924c215ac02b92490aa600dc08e405185fe2c6c02d8035024a3cf416e82d9003e492201ac13700bd00760068fb1001e0f6403d81a7035e0f0418d817d060204dc06d8187007a00742fb8247046e472c486821f249100760068301025a05f40df83c100020d3423185b90b6a415c066862104fd003e001800d037e0f0423380b50c9e0244195812d268e0b8c0398035001e0f7400e86e7045a140402b401da15e0552007cebd1ace1af402b90af1d7d000e00683c101ba000c7e1800f07ce193c33d85c8801f01ec06e81a7003a00341de83c100fa036c18082ff050a01441ec800f0d9e000422a834d24c21594339805522720b7416788c30c9a05f4960405580ae036c059400f80a2003400e830105fe0a140968137000601ec06e81a7077a06fc0d783c100fa119c03980550016193402d8b1b001e08a47b99249003e0b6c16c901511ae3fe2007c05b07b20c0414982ff01b604b403e807324c2003c030805700e20b740594071814e00cc10486b3090a028a028c01d001a0bfc0968137000601ec06e81a7037e06bc1e0807d08ce01cc0288011039a12e425f83d301360154005864d0bbe12f458d81b70026015c89981e106d6093c0384055813a00d42504051803a003417f830101b604b409b800301ba0ef40df81af078201f4233807300020d34930824500ae014404e818f0bca014e12484a080a31154339864d059e02ca01dc587026900d61bc828310ce1972001c62f001a) (ReplayFast.packedGroup 6 0x42c1dd80068063007c00d812d026e253c01885e90bb200744df80151382060c48e89c9057e26a2018c12d003e00140fe8031001611ba018c12d003e0a040fe402f8716001a015c12d0741007e0158005025a006c2f1800b003e0e82016c097000900ae00f871d025a001403485e4803f1c7400f80290036178c00e800500d204dc099849f22d61d7481493891e2500a600d85e3003a17a40968137000a064c1038467035e05c4004401f803e06040028039067200d402d8037271234943b5875f034606fc0e0401f8302001401c871d0326002c0f981bf004d007600d8005037e032445380038006368200dc01b03ee00140d781bf01220cac00e801f0e3a009e19c81370266127c737875d20524e240de401f803a07dc0028091065606fc0d7801b03fa0d1c00f8c81191200963348156803f07dc00280910656185a00ec005003607dc048832b035e04b42f28617003607dc096800501220cac141401b800a07dc325864f0f1215fc8d18006802b01a4002401386d641c4839832d064a2502004c0f10139001e00a8027000e00240068e4b003639dc00281bf035e119c09b812d003a004c72291d500660ac41f5845520be0b5c1188036802704dc096801d1cd60014009801f01f2270438e870700a6002c4fe401f800a2c0c63e82770c66002c02940139cee049421d81891d2203e416f8949129e0fac389801312b1007673581131c8a268428b812506f2062407d88671299006e17f8e76801300140038009000639da004c005035e001c00d800907820bcc036801d07d6009406f8e3b026e01940a0917706fa0c040f882d3230e007c009918f2246098200ec005035e007409b814122ee0c040f880131635009601592de803b00141e08057004a0cbc1798e611cd606fc0d7813701b245140a08e3d1c8a0b0c0e2801d0f0100967358005035e38ec09b8209028245dc0f8802f00b100762ae9061212a0e941c3401b800a05940b1809b1a71001e0398109026e00a40128007004e00c400d82ff0586007479c8041005a00ea00ec2ff05860c0400281bf035e01cc8bb82d903e20074016803b07d6078c6f4802a8077013c01d8004803b0c040028dd300560fac00e8b1b08861684080402b917635fa00dc007004a00a41798f3d1b3601cc002801b037e06bc013804f20be0c0417f81f105ae00f402b81e90056007458d84430b363d5201ec3971176031a018c07301be061c17f803105e6006c82f803d1b3a366c79e8301020207c401f8b1b05524dd2018c005035e0bfc03980df0062002c2d085a3060204041428b1b015a0fac157804122ee0df403282d9081610ac8c340419e7a078c79c4031800a06bc17f812d037e119c018809c807b006c6a780671026075c88384c68063059c0188f3d1e7218fc0f18f55003a157c0b8403180e6061c00281af22ee0df40f882470002441c00e81b707d500a6039816e804b001c039802702de04247a28005037e06bc09b812d06fa050486282c30062013c0028dfd1e2e00a403c873f0e7a41843158f7d1f2e01ac8588057004a157407d8386806301cc8a4806b1bfa42c40ef4007800a04640398007124a06fc6fa812d02260a4c74b81af1bfa009c027816f004a0cc442b8001229200dc0058236804b00b47d88073000a015c0ef86c50aba4732003c027009e001c012811900e600143a69245037e04b48ea81130222015c7d78293056203847e4855b0d623f2c018873f00f2417c1f54031832e001483090950e52272c0d583d9040202642e88eaa804b001c08c8027009e01cc002802500621d3492281af037e04dc096817502260ac47e482c9006e002c1af81230d623f2c82f8f8f07d600ee8e78f7c8063010c9224007823201cc01881e903c6015c06b803b000e010c1878041034e05bc17f8301055200f401fc24d270900ee002803b037e00c40f4805703c607bc08c8147025a0bfc8ea80730f3a00f479190b11052461c033800f05ae22ea01dc03103d2015c08c8073007500c601680308077074c8da80a480630014013804f00f21cf4869803f029600ec018900d20be3e8a018c005004e013c03c873d0076051c869803f0e7e42540df812d008e00c408940479e0e417c795403f887615e41ca403ba1a618ac2be812880630a4c1568160804f00147df800d1d02009c06c8ee5009200c478f803b1e9e052c7eb8ff7037e43bc14982b1055a3ffc02b8faf03d20224362403b80623c7c0068027000a02548a24031804e03647728137001a3a047df8005029a051c0148ff71fae3d3c0d7917702820b748008fa10af6078c32a90e70c59009e09b800d1d023efc0028eb5004e00540d78fd702de00c478f81471e9e0bcc8bb81411f42400416181e3009900c6006816f002a3f5c00281bf035e3a0475a8027025a04dc7df8e97236a440402b8f4f03d21574018804b02b900ce089817505620b2401f8236802b00340844013855e1152007c00d01bd0026004816e800b00540c8800d0066036401d825705fe0c04119800506560f9c58d801100ee4d8a002c015001a00ec0c880130b5a0014322855f217616ac2ce8585001e000444586b108b500ee0198015002616b42c191d712be468a019c015001a061c09680130b5a064400280330b06113c8d1911f0abe158c883803b163608bc119821301ca0bfc09e403b82f2)) (q (ReplayFast.packedGroup 6 0x4dc3838a0900020bf4359808504e225ba006c009000a001c005801500061c1c006800100324e24468876b16e2483c6654019800e001400682fd00020024383801506b6002c0018cd3001f02e49b28b0e801b002438383390026003400280070016005409b8d0922d623443848eb30eba0d8c08c8c51205206bc01c904906a600840fc869f0ff2011420f80bd06d6003a009c7130011003e22f85a303a9002600a8007001e00840048005035e023c0fe801d20621d7481487f90006006c6f58123002600e425784ad0022057c00586fb0b3e32145d0866904a6144c00c401d800e001400781af011e07f40af800b025a074200dc003000e001400781af011e004401083cf002a140c00481fd068e00e4262800d20621d743b387dd10861afc36d85c10c960f142fe838b07e500660038005001e06bc04781fd001601ba009c005001e06bc047815f025a044c2fd851720de0c0478e400f801a0024002800700160054001812d026e003c0fe8001003632346338b430fb21d7481492bd0362046402e80bd01be4e4c00f823f0f7e007413480190292052c009802f1c85007e0068005000e003c0fe801f02020cac29b852b0b42050a00fc0090006003c0fe801b18fa000400280070016323400a8c6716861f643ae9029026e4af409380ff15bd00760068005000e002c00781fd0036323400a800318ce00240008b430fb21d7481481b1017a037c09b92bd025a06fc3df8127003203dc1808f1880370024002800700160054001812508ea00cc00d8c6f190a135c3df825117c5006e23a8015024a22ac3b6905b005e4332007c6fb00120d1c00280070016000c36b803700b6349426c800d002a04b409b8c8502a211d40df8be31bd60a7401080ef0596198c33e8675001e1dac3af883b0512153c36d83490126170406f8f51208e05da007c01509fe0014003800b217a29b40688c23017a14ec03f4009802a04b40028007001627241b481370df607f417e89c101da22ac0c184750d1e4cdc3b689bf04161b340778733037e17f41fc82cb11ca1932003c12d000a001c004801b003a272438781fd0cc200e4007401d8e06002200dc71d0013001c0968005138a17940d78009040e0a0a004c007025a007c2f24007802a000c00480270036001c2e48c9711561dac3af87d9168e000427240078036000c00483d50012009c00d8473000600540928433025a35941e7800707161f0c0bf80bd003a03f45d081f504ba02c42fe8355015d0076003838b002a0da42ff80ae8037009c21980090326003c0fe801b00460074638401b8012009c2198029001e07f426c801509fe006c012902b00622d0423681068053064c0048029003a3202014c0150066009e0048015000a009c016802918ee322428181af040e07f401a8c811be208cc60f40358036009a016c0270012000c0028c67035e081c0084029804e0024002802d205600c40148b428063001c1c583cf002a35942818193000207f400e800d006240c43ae87630fba1f5c1fa885f090100c609680f9172e021c28b402d804e00240028c73005306bc1038616804f002400280271912325c01c866109c9009e0018005005200e40af866103fa009c00883471cde1d9c421801502b61bf48dd8c7b0a06104c25240298006319c6398c8d20561bf41a58b42804f1bf464240258006004200bc0150006331403187bf17dd002638e8008801f064c0018137000a19840008207037e0f7c0078141002e0cac23185b502d5005e006812d02260bec6fa400f801a00040c98003025a23c400b816f01a6040c0074009802a0d6c19c80030b92135c38380250012132c07b88e1273e1b2c689876103261e8c00e8cfb08fe19bc09d829f03d20c8a012c339002a00140af80390cc2007c119865d1d66151a00fc0050072198412340098e0e0ce400a80091a260494692848d1a0d00260968137032600740138207069a119c1228008803b08fc0024015802a009400f8137000a022c0d7809e802b005409b835e802b009400a8137003a00140148133035e1c1c1038aa48053009400f8137000a0bf404f4025802a007c09b801d03120014533800b011629ac0d786fb14c607f496680011482287422a83430cc6055a00ac003026e1c7452e862f003e00541af401f825a04dc4a7801f0e3a255a00fc12d026e253c002800b0bd5007600281bf003a081c09b808b02a5007609b8005037e022c065801b800a06fc0ca8242802b00042384003826e001400f8003002a29840df808b0035005600f8015026e000c5318031003a07f4011c3470049000e0018015003e00740fe8e4f0006006c00a8031003e00740fe80330e1e127a00dc01d000a06fc112824680070054018801f003a07f426c801b000a002c0118c8d024a11d40198251190a2f8c0df802d0cea000c1554023803e139400ec00500d2006c2f1801f0046081c00e8c89003e089a00ec023040e006c2f1801d0062007c014803b0067049423a80f909060c0c9df40298036178c103801f026e0432011c029000a006c2f18137001a008c00e801f006613ec01a403b99021c0c6424035803a0004018801f026e298c5a18c7d02b23232019c0290036178c00f81370942089c00e80010062007c09b812514c2287496683430a4a049a014c01b0bb217a400f813700520afc0a0805d000a) (q (ReplayFast.packedGroup 3 0x3417e8001081e00541ad800b0006003c00b4003800e004400687bf00020054004835b000a002c001938905ce1dac5f9920f16590046006819500120014003800b002a000c00980190056004401c87d9127a0d8a009c013001a065400a800906b60014003800b000600ac38387130022086c01c8d471a2900660048005000e002c383840c802700340af8007000a0024005812d074200240018005001a06fc00a833900324e2473982e900221dac077829d09ae1d7c16593730126004a00cc007000a002400583628027003433a80050012001c0058b1b04d6107c146854123210036006801300120014003800b025a) (ReplayFast.packedGroup 1 0x38005001a06fc0088021053a0bf4000800900160054096870700061acc4fe8b3f1ce6265c0778211051a0af4165400380121c1c0038011000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32442 : (runProg 6 (evenMask 217) (s32442,get4 s32442 0) p32442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [43] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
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
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  intro h12 h28 h34 h40 h60 h64 h72 h76 h80 h84 h88 h96 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s32442 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R (R Z7774 u40 40) u104 104),(R u1 Z3 1)⟩,⟨Z1095,Z5185,Z1095,Z1095⟩,⟨(R u109 Z2110 109),Z5634,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2796,(R (R (R Z6504 u28 28) u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4270 u84 84) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),Z5283,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 Z2259 60),(R Z5734 u96 96),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z2994 u124 124),(R (R Z6848 u40 40) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z491,Z4594,Z491,Z491⟩,⟨(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R (R Z5395 u84 84) u103 103),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2396 45),Z5845,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3268 64),Z7184,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z747 u16 16),Z5097,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5511,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6189 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3500,(R (R Z7540 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,Z7828,(R u65 Z32 65)⟩,⟨Z1131,Z5213,Z1131,Z1131⟩,⟨Z2172,(R Z5661 u96 96),Z2172,Z2172⟩,⟨Z2831,(R (R Z6612 u40 40) u104 104),Z2831,Z2831⟩⟩,⟨⟨(R Z270 u8 8),Z4336,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1335,Z5306,Z1335,Z1335⟩,⟨(R u45 Z2304 45),(R Z5764 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3042,(R Z6948 u28 28),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z517 12),Z4666,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1491 93),Z5426,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2494 49),Z5899,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 Z3284 64),(R (R Z7265 u40 40) u104 104),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5121,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1812 u103 103),(R Z5541 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2660,Z6267,Z2660,Z2660⟩,⟨Z3564,(R (R Z7597 u40 40) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1160,(R Z5236 u96 96),Z1160,Z1160⟩,⟨Z2213,Z5688,Z2213,Z2213⟩,⟨(R u64 Z2858 64),(R Z6753 u28 28),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z320,(R Z4426 u96 96),Z320,Z320⟩,⟨Z1359,(R Z5331 u84 84),Z1359,Z1359⟩,⟨(R u109 Z2326 109),(R Z5794 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3066 60),(R (R Z7014 u40 40) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z561 u76 76),Z4718,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1507 29),(R Z5457 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2517 113),Z6012,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3357,(R Z7341 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z953,(R Z5142 u96 96),Z953,Z953⟩,⟨Z1864,Z5572,Z1864,Z1864⟩,⟨Z2734,Z6380,Z2734,Z2734⟩,⟨Z3632,(R (R (R Z7660 u40 40) u88 88) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4182,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1199 u88 88),(R Z5261 u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2239,(R Z5716 u96 96),Z2239,Z2239⟩,⟨Z2942,(R (R Z6810 u40 40) u104 104),Z2942,Z2942⟩⟩,⟨⟨Z406,(R Z4528 u96 96),Z406,Z406⟩,⟨Z1396,(R (R Z5368 u84 84) u96 96),Z1396,Z1396⟩,⟨(R u109 Z2359 109),(R Z5819 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3206 u128 128),(R Z7124 u28 28),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5075 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),Z5479,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2550 113),Z6086,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3454,(R Z7490 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z993,Z5161,Z993,Z993⟩,⟨Z1960,(R Z5606 u96 96),Z1960,Z1960⟩,⟨Z2773,(R (R Z6449 u28 28) u88 88),Z2773,Z2773⟩,⟨Z3688,(R (R (R Z7706 u28 28) u40 40) u104 104),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R (R Z7799 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z1107,Z5192,Z1107,Z1107⟩,⟨(R u109 Z2122 109),Z5643,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2806,(R Z6527 u28 28),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z226 65),(R Z4290 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),(R Z5290 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2269,(R Z5739 u96 96),Z2269,Z2269⟩,⟨Z2999,(R (R Z6857 u40 40) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z503,Z4614,Z503,Z503⟩,⟨(R u29 Z1473 29),(R Z5401 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2411 109),Z5852,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3272 64),Z7225,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u80 Z757 80),(R Z5104 u96 96),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5524 u103 103),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2613 113),(R (R Z6202 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3528,(R (R Z7544 u40 40) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1142 u88 88),Z5220,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2184 u98 98),Z5667,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z2837 u103 103),(R (R Z6620 u40 40) u104 104),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u72 Z284 72),Z4362,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1344,(R Z5313 u84 84),Z1344,Z1344⟩,⟨(R u109 Z2314 109),Z5772,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3046 u124 124),(R (R Z6971 u28 28) u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4676,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1495 93),Z5434,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z5960,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3320,(R (R Z7269 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z907,(R Z5127 u96 96),Z907,Z907⟩,⟨(R Z1817 u103 103),Z5547,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2677 u84 84),Z6286,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3574,(R (R Z7608 u40 40) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1172,Z5243,Z1172,Z1172⟩,⟨Z2219,Z5698,Z2219,Z2219⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6768 u28 28),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z329 72),Z4452,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1381 u28 28),(R Z5338 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2331 45),Z5798,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7042 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z569 12),(R Z5057 u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1531 93),(R Z5462 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z6024,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3373,(R Z7348 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z960,(R Z5147 u96 96),Z960,Z960⟩,⟨(R Z1869 u104 104),Z5579,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2750,Z6394,Z2750,Z2750⟩,⟨Z3641,(R (R (R Z7664 u40 40) u88 88) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4190 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1205,(R Z5266 u96 96),Z1205,Z1205⟩,⟨Z2243,(R Z5720 u96 96),Z2243,Z2243⟩,⟨(R u60 Z2958 60),(R Z6820 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4536 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R Z5373 u84 84),Z1406,Z1406⟩,⟨(R u109 Z2363 109),(R Z5824 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3211,(R (R Z7146 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z692 u16 16),(R Z5081 u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1569 29),(R Z5487 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2557 113),Z6118,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3460,(R (R Z7501 u28 28) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z1001,(R Z5168 u103 103),Z1001,Z1001⟩,⟨(R Z1974 u104 104),Z5613,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2777,(R (R (R Z6462 u40 40) u88 88) u104 104),Z2777,Z2777⟩,⟨Z3712,(R (R (R Z7710 u28 28) u40 40) u104 104),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R (R Z7804 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z1116,(R Z5198 u84 84),Z1116,Z1116⟩,⟨Z2140,Z5652,Z2140,Z2140⟩,⟨Z2811,Z6586,Z2811,Z2811⟩⟩,⟨⟨Z244,(R Z4306 u84 84),Z244,Z244⟩,⟨Z1304,Z5296,Z1304,Z1304⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5745 u96 96),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3006 60),(R (R Z6861 u40 40) u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4632 u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1483 29),(R Z5408 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2424 109),Z5858,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7233 u88 88),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5110,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1786 u33 33),(R Z5532 u96 96),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2617 113),Z6238,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3540,(R Z7571 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1146,Z5225,Z1146,Z1146⟩,⟨(R Z2188 u98 98),(R Z5672 u103 103),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2841,Z6645,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z288 72),(R Z4378 u96 96),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1349,(R Z5320 u84 84),Z1349,Z1349⟩,⟨(R u109 Z2318 109),Z5778,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R (R (R Z6984 u28 28) u40 40) u104 104),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z551,Z4694,Z551,Z551⟩,⟨(R u93 Z1499 93),Z5444,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),Z5978,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,(R Z7309 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z929,Z5131,Z929,Z929⟩,⟨(R u34 Z1822 34),(R Z5559 u103 103),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2681,(R Z6356 u88 88),Z2681,Z2681⟩,⟨Z3591,(R (R (R (R Z7635 u28 28) u40 40) u88 88) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4138,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1190,Z5249,Z1190,Z1190⟩,⟨Z2224,Z5707,Z2224,Z2224⟩,⟨Z2893,(R Z6795 u28 28),Z2893,Z2893⟩⟩,⟨⟨Z340,Z4494,Z340,Z340⟩,⟨Z1388,(R Z5350 u84 84),Z1388,Z1388⟩,⟨(R u45 Z2335 45),Z5805,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7087 u40 40) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5063,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1535 93),Z5467,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6050,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩,⟨Z3384,(R (R Z7370 u40 40) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z981,Z5152,Z981,Z981⟩,⟨(R u109 Z1905 109),Z5594,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2760,Z6414,Z2760,Z2760⟩,⟨Z3649,(R Z7670 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z139,Z4234,Z139,Z139⟩,⟨Z1212,Z5272,Z1212,Z1212⟩,⟨(R u12 Z2249 12),(R (R Z5725 u96 96) u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2978,(R Z6824 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z460 12),(R Z4548 u96 96),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1410,(R Z5380 u84 84),Z1410,Z1410⟩,⟨Z2382,(R Z5830 u103 103),Z2382,Z2382⟩,⟨(R Z3258 u128 128),(R (R Z7150 u40 40) u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z696,Z5089,Z696,Z696⟩,⟨(R u93 Z1593 93),Z5493,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2578 49),(R (R Z6140 u40 40) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3465,(R Z7509 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z1042,Z5173,Z1042,Z1042⟩,⟨Z1996,Z5620,Z1996,Z1996⟩,⟨Z2781,(R Z6472 u88 88),Z2781,Z2781⟩,⟨Z3719,(R Z7716 u28 28),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R (R Z7809 u40 40) u104 104),(R u65 Z28 65)⟩,⟨Z1120,(R Z5207 u84 84),Z1120,Z1120⟩,⟨(R u34 Z2151 34),(R Z5656 u96 96),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2818,(R (R Z6606 u40 40) u104 104),Z2818,Z2818⟩⟩,⟨⟨Z257,Z4318,Z257,Z257⟩,⟨(R Z1328 u28 28),Z5301,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2297 45),(R Z5752 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3025,(R (R Z6893 u40 40) u104 104),Z3025,Z3025⟩⟩,⟨⟨Z512,Z4654,Z512,Z512⟩,⟨(R u93 Z1487 93),(R Z5414 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2468 80),Z5865,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 Z3280 64),(R Z7241 u28 28),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5116 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1799,(R Z5536 u96 96),Z1799,Z1799⟩,⟨(R u60 Z2646 60),Z6258,(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3546,(R Z7582 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1151,Z5230,Z1151,Z1151⟩,⟨Z2199,Z5678,Z2199,Z2199⟩,⟨(R u64 Z2849 64),(R Z6720 u28 28),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z292,Z4404,Z292,Z292⟩,⟨Z1355,(R Z5326 u84 84),Z1355,Z1355⟩,⟨(R u109 Z2322 109),Z5785,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R (R Z7009 u40 40) u104 104),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z557,Z4706,Z557,Z557⟩,⟨(R u29 Z1503 29),Z5450,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2513 113),(R (R Z5998 u40 40) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3339,(R (R Z7324 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z933 u84 84),(R Z5138 u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u34 Z1834 34),Z5567,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2714 113),(R (R Z6370 u40 40) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3614,(R (R Z7639 u28 28) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4162,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1195 u88 88),Z5257,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2235,(R Z5711 u96 96),Z2235,Z2235⟩,⟨(R u113 Z2927 113),Z6803,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4520 u96 96),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1392,(R (R Z5363 u84 84) u96 96),Z1392,Z1392⟩,⟨(R u45 Z2339 45),Z5810,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3169 64),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5071,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),Z5474,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 (R u34 Z2530 34) 49),(R (R Z6070 u40 40) u104 104),(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩,⟨Z3434,(R (R Z7375 u40 40) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z986 u84 84),(R Z5157 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1924,(R Z5601 u96 96),Z1924,Z1924⟩,⟨Z2768,Z6426,Z2768,Z2768⟩,⟨Z3677,(R Z7698 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4252,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1224 u8 8),(R Z5277 u103 103),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u60 Z2254 60),(R (R Z5730 u96 96) u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2990,(R Z6832 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z472 12),Z4572,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z5388 u84 84),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2386 45),Z5838,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3263,Z7175,Z3263,Z3263⟩⟩,⟨⟨Z724,Z5093,Z724,Z724⟩,⟨(R u64 Z1621 64),Z5501,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u49 Z2589 49),Z6170,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3491,(R Z7517 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u93 Z1077 93),Z5178,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2083,(R Z5628 u103 103),Z2083,Z2083⟩,⟨Z2785,(R Z6498 u28 28),Z2785,Z2785⟩,⟨Z3737,(R (R Z7770 u40 40) u104 104),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,Z7776,(R u1 Z8 1)⟩,⟨Z1096,Z5186,Z1096,Z1096⟩,⟨(R u109 Z2115 109),Z5636,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2797,(R Z6506 u28 28),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4272 u84 84) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1267 29),Z5284,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u12 Z2260 12),(R Z5736 u96 96),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2995 u124 124),Z6849,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z492,Z4602,Z492,Z492⟩,⟨(R u29 Z1468 29),(R Z5397 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2397 45),Z5846,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R (R Z7207 u40 40) u104 104),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨(R Z748 u16 16),Z5098,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u34 Z1723 34),Z5516,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2604 113),(R Z6190 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3501,(R (R Z7541 u40 40) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1138,Z5215,Z1138,Z1138⟩,⟨Z2174,(R Z5662 u96 96),Z2174,Z2174⟩,⟨(R Z2834 u103 103),(R (R Z6614 u40 40) u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u72 Z275 72),Z4350,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1336,Z5308,Z1336,Z1336⟩,⟨(R u45 Z2306 45),(R Z5767 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3043,(R (R Z6951 u40 40) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z518 12),Z4668,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1492 93),Z5429,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2495 49),Z5919,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3317,(R (R Z7266 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z883,Z5122,Z883,Z883⟩,⟨(R Z1813 u103 103),Z5544,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2666,Z6270,Z2666,Z2666⟩,⟨Z3566,(R (R Z7605 u40 40) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,(R Z5239 u103 103),Z1167,Z1167⟩,⟨Z2214,Z5689,Z2214,Z2214⟩,⟨(R Z2863 u40 40),Z6755,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4428 u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1360,(R Z5334 u84 84),Z1360,Z1360⟩,⟨(R u109 Z2328 109),(R Z5795 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7017,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R Z562 u76 76),Z4720,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1508 29),(R Z5458 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2518 113),Z6014,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3359,(R Z7344 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z954,(R Z5143 u96 96),Z954,Z954⟩,⟨(R (R Z1865 u98 98) u104 104),Z5573,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2743,Z6382,Z2743,Z2743⟩,⟨Z3633,(R (R (R Z7661 u40 40) u88 88) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4184,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,(R Z5262 u96 96),Z1200,Z1200⟩,⟨Z2240,(R (R Z5717 u96 96) u103 103),Z2240,Z2240⟩,⟨Z2946,Z6813,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),(R Z4530 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,(R (R Z5369 u84 84) u96 96),Z1401,Z1401⟩,⟨(R u109 Z2360 109),(R Z5821 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3207 u128 128),(R Z7125 u28 28),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5077 u84 84) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),Z5480,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2552 113),Z6094,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3455,(R (R Z7493 u40 40) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z995,Z5163,Z995,Z995⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5607 u96 96),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2774,(R (R Z6450 u28 28) u88 88),Z2774,Z2774⟩,⟨Z3707,(R (R (R Z7707 u28 28) u40 40) u104 104),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R (R Z7800 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z1108,(R Z5193 u84 84),Z1108,Z1108⟩,⟨(R u109 Z2128 109),Z5645,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2807,(R (R Z6570 u40 40) u104 104),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z227 65),(R Z4294 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),(R Z5291 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2270,(R Z5741 u96 96),Z2270,Z2270⟩,⟨(R u60 Z3002 60),(R (R Z6858 u40 40) u104 104),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z504,Z4616,Z504,Z504⟩,⟨(R u29 Z1474 29),(R Z5403 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2412 109),Z5853,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3273 64),(R (R Z7227 u28 28) u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z776,Z5105,Z776,Z776⟩,⟨Z1765,Z5526,Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R (R Z6204 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3531,Z7547,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3840,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1143 u88 88),Z5221,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2185,Z5668,Z2185,Z2185⟩,⟨(R Z2838 u103 103),(R (R Z6622 u40 40) u104 104),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u72 Z285 72),Z4364,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1345,(R (R Z5316 u84 84) u96 96),Z1345,Z1345⟩,⟨(R u109 Z2315 109),Z5773,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3048 u124 124),(R (R (R Z6974 u40 40) u88 88) u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z524,Z4686,Z524,Z524⟩,⟨(R u93 Z1496 93),Z5438,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),Z5968,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3321,(R (R Z7270 u40 40) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z908,Z5128,Z908,Z908⟩,⟨Z1818,Z5549,Z1818,Z1818⟩,⟨(R (R Z2678 u84 84) u124 124),Z6350,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3575,(R (R Z7610 u40 40) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1174,Z5246,Z1174,Z1174⟩,⟨Z2220,Z5700,Z2220,Z2220⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R Z6771 u40 40) u104 104),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z331 72),Z4462,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1383 u28 28),(R Z5339 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2332 45),Z5801,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7045 u40 40) u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u12 Z574 12),Z5058,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1532 93),(R Z5463 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2522,Z6034,Z2522,Z2522⟩,⟨Z3375,(R Z7350 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z962,Z5148,Z962,Z962⟩,⟨(R (R Z1870 u98 98) u104 104),Z5580,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2752,(R Z6402 u88 88),Z2752,Z2752⟩,⟨Z3642,(R (R (R Z7665 u40 40) u88 88) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4209 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1206,(R Z5267 u96 96),Z1206,Z1206⟩,⟨(R u60 Z2245 60),(R Z5721 u96 96),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z2959 60),(R (R (R Z6821 u40 40) u88 88) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4538 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R (R Z5374 u84 84) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2364 109),(R Z5826 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3216 64),(R (R Z7147 u40 40) u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z5084 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1590 93),Z5489,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,(R Z6122 u88 88),Z2575,Z2575⟩,⟨Z3462,(R (R (R Z7504 u40 40) u88 88) u104 104),Z3462,Z3462⟩⟩,⟨⟨Z1002,(R Z5170 u103 103),Z1002,Z1002⟩,⟨(R Z1975 u98 98),Z5616,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2778,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2778,Z2778⟩,⟨Z3715,(R Z7712 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R (R Z7805 u40 40) u104 104),(R u65 Z25 65)⟩,⟨Z1117,(R Z5199 u84 84),Z1117,Z1117⟩,⟨(R u34 Z2144 34),(R Z5653 u96 96),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2812,Z6594,Z2812,Z2812⟩⟩,⟨⟨Z247,(R Z4308 u84 84),Z247,Z247⟩,⟨Z1307,Z5297,Z1307,Z1307⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z5746 u96 96),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u60 Z3009 60),Z6863,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4636 u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1484 93),(R Z5410 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2433 u103 103),Z5859,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7235 u88 88),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5111,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1788 u33 33),(R Z5533 u96 96),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2626,Z6242,Z2626,Z2626⟩,⟨Z3542,(R Z7572 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3861,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1147 u88 88),Z5226,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2189,Z5674,Z2189,Z2189⟩,⟨Z2844,Z6658,Z2844,Z2844⟩⟩,⟨⟨(R u72 Z289 72),(R Z4380 u96 96),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1350,(R Z5322 u84 84),Z1350,Z1350⟩,⟨(R u109 Z2319 109),Z5781,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3054 60),(R Z6987 u28 28),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z554,Z4696,Z554,Z554⟩,⟨Z1500,Z5445,Z1500,Z1500⟩,⟨(R u113 Z2510 113),Z5980,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,(R (R Z7312 u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z930 u84 84),Z5133,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1828,(R Z5560 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R Z6358 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3593,(R (R Z7636 u28 28) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4146 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1192,Z5253,Z1192,Z1192⟩,⟨Z2225,(R Z5708 u96 96),Z2225,Z2225⟩,⟨(R u49 Z2895 49),Z6797,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z343,Z4496,Z343,Z343⟩,⟨Z1389,(R Z5353 u84 84),Z1389,Z1389⟩,⟨(R u45 Z2336 45),Z5806,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7096 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5066,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1536 93),Z5469,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2526 49),(R Z6054 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3385,(R (R Z7371 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z983 u84 84),Z5153,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u109 Z1906 109),(R Z5598 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2762,(R (R Z6418 u40 40) u104 104),Z2762,Z2762⟩,⟨Z3651,(R Z7674 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z4236,Z141,Z141⟩,⟨Z1214,Z5273,Z1214,Z1214⟩,⟨(R u60 Z2250 60),(R (R Z5726 u96 96) u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2979,(R Z6826 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z466,(R Z4550 u96 96),Z466,Z466⟩,⟨Z1411,(R Z5381 u84 84),Z1411,Z1411⟩,⟨(R u45 Z2383 45),(R Z5831 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3259 u128 128),Z7154,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 Z708 80),Z5090,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1594 93),Z5494,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2579 49),Z6142,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3467,(R (R (R Z7514 u28 28) u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u29 Z1044 29),Z5174,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1998 u40 40),Z5624,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2782,(R Z6474 u88 88),Z2782,Z2782⟩,⟨Z3724,(R Z7721 u28 28),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R (R Z7810 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z1121,Z5208,Z1121,Z1121⟩,⟨(R u34 Z2156 34),(R Z5657 u96 96),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2820,(R (R Z6608 u40 40) u104 104),Z2820,Z2820⟩⟩,⟨⟨Z264,(R Z4326 u96 96),Z264,Z264⟩,⟨(R Z1329 u28 28),Z5302,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2298 45),Z5754,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3037,(R (R Z6909 u40 40) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z513 12),Z4656,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1488 93),(R Z5417 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2474 80),Z5868,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7243 u28 28),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5117,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1800,(R Z5537 u96 96),Z1800,Z1800⟩,⟨Z2647,(R (R Z6262 u40 40) u104 104),Z2647,Z2647⟩,⟨Z3547,(R Z7583 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1154,Z5231,Z1154,Z1154⟩,⟨Z2209,(R Z5680 u103 103),Z2209,Z2209⟩,⟨(R u64 Z2851 64),(R (R Z6723 u40 40) u104 104),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z298,Z4414,Z298,Z298⟩,⟨Z1356,(R Z5328 u84 84),Z1356,Z1356⟩,⟨(R u109 Z2323 109),Z5788,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3060 60),(R (R Z7010 u40 40) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z558,Z4708,Z558,Z558⟩,⟨(R u29 Z1504 29),(R Z5454 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2514 113),(R (R Z6000 u40 40) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3341,(R (R Z7332 u28 28) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z934,(R Z5139 u96 96),Z934,Z934⟩,⟨Z1852,Z5568,Z1852,Z1852⟩,⟨(R u113 Z2719 113),(R (R Z6372 u40 40) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3615,(R (R Z7640 u28 28) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4170,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1196 u88 88),(R Z5258 u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2236,(R Z5712 u96 96),Z2236,Z2236⟩,⟨(R u113 Z2928 113),(R Z6806 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4522 u96 96) u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1393,(R (R Z5364 u84 84) u96 96),Z1393,Z1393⟩,⟨(R u109 Z2356 109),Z5812,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3183,(R Z7111 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5072,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z5475,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),(R (R Z6072 u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3436,Z7378,Z3436,Z3436⟩⟩,⟨⟨Z988,Z5158,Z988,Z988⟩,⟨(R u34 Z1942 34),(R Z5602 u96 96),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2769,Z6428,Z2769,Z2769⟩,⟨Z3679,(R Z7701 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4254 u84 84),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1225 u8 8),Z5278,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u12 Z2255 12),(R (R Z5731 u96 96) u103 103),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2991,(R Z6833 u28 28),Z2991,Z2991⟩⟩,⟨⟨(R u12 Z475 12),Z4576,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z5389 u84 84),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2393 45),Z5839,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z7177 u28 28),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z741,(R Z5094 u103 103),Z741,Z741⟩,⟨(R (R Z1627 u16 16) u28 28),Z5502,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2590 49),Z6178,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3495,(R Z7518 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u93 Z1082 93),Z5179,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2084 45),(R Z5631 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2786,(R (R (R Z6501 u28 28) u40 40) u104 104),Z2786,Z2786⟩,⟨Z3738,(R (R Z7771 u40 40) u104 104),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3759,(R (R Z7797 u40 40) u104 104),(R (R u1 Z18 1) u33 33)⟩,⟨Z1101,Z5188,Z1101,Z1101⟩,⟨(R u109 Z2116 109),Z5638,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2801,(R Z6511 u28 28),Z2801,Z2801⟩⟩,⟨⟨Z218,(R Z4278 u84 84),Z218,Z218⟩,⟨(R u93 Z1281 93),(R Z5287 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z5737 u96 96),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R Z2996 u124 124),Z6850,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z495,Z4604,Z495,Z495⟩,⟨(R u29 Z1469 29),(R Z5398 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2398 45),Z5848,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z7216 u28 28),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z750,Z5100,Z750,Z750⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z5521 u96 96),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u113 Z2605 113),(R Z6191 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3505,(R (R Z7542 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3824,Z35,Z35⟩,⟨Z1139,Z5217,Z1139,Z1139⟩,⟨Z2178,(R Z5664 u103 103),Z2178,Z2178⟩,⟨Z2835,(R (R Z6616 u40 40) u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u72 Z276 72),Z4352,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1341,Z5309,Z1341,Z1341⟩,⟨(R u45 Z2312 45),Z5769,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3044,Z6952,Z3044,Z3044⟩⟩,⟨⟨(R u12 Z519 12),Z4670,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1493 93),(R Z5432 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2498 49),Z5927,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3318,(R (R Z7267 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z894,Z5123,Z894,Z894⟩,⟨(R Z1814 u103 103),Z5545,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2675 u124 124),Z6278,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3569,(R (R Z7606 u40 40) u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3880,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1169,Z5240,Z1169,Z1169⟩,⟨Z2217,Z5693,Z2217,Z2217⟩,⟨Z2867,(R (R Z6756 u40 40) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z323 u8 8),Z4442,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1374,(R Z5335 u84 84),Z1374,Z1374⟩,⟨Z2329,Z5796,Z2329,Z2329⟩,⟨(R u60 (R Z3076 u28 28) 60),Z7025,(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4730,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1509 29),(R Z5459 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2519 113),Z6016,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3366,(R (R (R Z7345 u28 28) u40 40) u104 104),Z3366,Z3366⟩⟩,⟨⟨Z957,(R Z5144 u96 96),Z957,Z957⟩,⟨(R (R Z1866 u98 98) u104 104),Z5576,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2748,Z6386,Z2748,Z2748⟩,⟨Z3635,(R (R (R Z7662 u40 40) u88 88) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4186,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1202,(R Z5263 u96 96),Z1202,Z1202⟩,⟨Z2241,(R Z5718 u96 96),Z2241,Z2241⟩,⟨(R u60 Z2949 60),Z6815,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4532 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,(R (R Z5371 u84 84) u96 96),Z1402,Z1402⟩,⟨(R u109 Z2361 109),(R Z5822 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3208 u128 128),(R (R Z7137 u40 40) u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5078 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),(R Z5481 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),Z6106,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3456,Z7496,Z3456,Z3456⟩⟩,⟨⟨Z996,Z5164,Z996,Z996⟩,⟨(R (R Z1972 u98 98) u104 104),Z5608,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2775,(R (R Z6451 u28 28) u88 88),Z2775,Z2775⟩,⟨Z3708,(R (R (R Z7708 u28 28) u40 40) u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R (R Z7801 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z1111,(R Z5194 u84 84),Z1111,Z1111⟩,⟨Z2133,Z5646,Z2133,Z2133⟩,⟨Z2808,(R (R Z6572 u40 40) u104 104),Z2808,Z2808⟩⟩,⟨⟨(R u65 Z232 65),(R Z4296 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),Z5293,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2273,(R Z5742 u96 96),Z2273,Z2273⟩,⟨(R u60 Z3003 60),(R (R Z6859 u40 40) u104 104),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z505,Z4620,Z505,Z505⟩,⟨(R u29 Z1477 29),(R Z5404 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2420 109),Z5855,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3274 64),(R (R (R Z7230 u40 40) u88 88) u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5107 u103 103),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1770,Z5527,Z1770,Z1770⟩,⟨(R u113 Z2615 113),Z6218,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3533,(R (R Z7567 u28 28) u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3854,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z1144 u88 88),Z5223,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2186 u98 98),Z5670,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z2839 u103 103),(R (R Z6624 u40 40) u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z286 72),Z4366,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1347,(R Z5317 u84 84),Z1347,Z1347⟩,⟨(R u109 Z2316 109),Z5775,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3049 u124 124),(R Z6975 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z531,Z4690,Z531,Z531⟩,⟨(R u93 Z1497 93),Z5442,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),Z5974,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,Z7275,Z3325,Z3325⟩⟩,⟨⟨Z926,Z5129,Z926,Z926⟩,⟨(R u34 Z1820 34),Z5550,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6352,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3578,Z7613,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4126 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1186,(R Z5247 u96 96),Z1186,Z1186⟩,⟨Z2222,Z5701,Z2222,Z2222⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6774,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z332 72),Z4466,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1384 u28 28),(R Z5345 u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2333 45),Z5802,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7057 u28 28),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u12 Z580 12),Z5060,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1533 93),Z5464,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),Z6038,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3378,(R Z7351 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z979,Z5150,Z979,Z979⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨Z2754,(R Z6404 u88 88),Z2754,Z2754⟩,⟨Z3644,(R Z7668 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4210 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1208,(R Z5269 u103 103),Z1208,Z1208⟩,⟨(R u12 Z2246 12),(R Z5723 u96 96),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z2961 60),(R Z6822 u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z455,(R Z4540 u96 96),Z455,Z455⟩,⟨Z1408,(R Z5376 u84 84),Z1408,Z1408⟩,⟨(R u109 Z2365 109),(R Z5827 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3237,(R (R Z7148 u40 40) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R Z694 u16 16),(R Z5086 u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1591 93),Z5490,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2576 49),Z6134,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3463,(R Z7505 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z1005,(R Z5171 u103 103),Z1005,Z1005⟩,⟨(R (R Z1976 u98 98) u104 104),Z5618,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2779,(R Z6466 u88 88),Z2779,Z2779⟩,⟨Z3716,(R Z7713 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R (R Z7806 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z1118,(R Z5203 u84 84),Z1118,Z1118⟩,⟨(R u34 Z2145 34),(R Z5654 u96 96),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2815,(R (R Z6602 u40 40) u104 104),Z2815,Z2815⟩⟩,⟨⟨Z255,(R Z4310 u84 84),Z255,Z255⟩,⟨Z1315,Z5298,Z1315,Z1315⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5748 u96 96),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3011,Z6864,Z3011,Z3011⟩⟩,⟨⟨(R Z509 u76 76),(R Z4644 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1485 93),(R Z5411 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,Z5862,Z2435,Z2435⟩,⟨(R u64 Z3278 64),(R Z7239 u28 28),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z5113,(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R Z1789 u33 33),(R (R Z5534 u96 96) u103 103),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2628,(R Z6246 u88 88),Z2628,Z2628⟩,⟨Z3543,(R Z7575 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3866,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1148,(R Z5227 u103 103),Z1148,Z1148⟩,⟨Z2197,Z5675,Z2197,Z2197⟩,⟨(R u64 Z2845 64),Z6666,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z290,Z4396,Z290,Z290⟩,⟨Z1353,(R Z5323 u84 84),Z1353,Z1353⟩,⟨(R u109 Z2320 109),Z5782,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3055 60),(R (R Z7001 u40 40) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z555,Z4702,Z555,Z555⟩,⟨(R u29 Z1501 29),(R Z5446 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),(R Z5982 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3335,(R Z7321 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z931 u84 84),Z5134,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u34 Z1832 34),(R Z5562 u103 103),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2708 113),Z6366,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3595,(R (R Z7637 u28 28) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4148 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,Z5254,Z1193,Z1193⟩,⟨Z2231,(R (R Z5709 u96 96) u103 103),Z2231,Z2231⟩,⟨Z2916,(R (R Z6798 u40 40) u104 104),Z2916,Z2916⟩⟩,⟨⟨(R Z352 u103 103),(R Z4513 u96 96),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1390,(R Z5357 u84 84),Z1390,Z1390⟩,⟨(R u45 Z2337 45),Z5807,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7099 u40 40) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5068,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1553,Z5472,Z1553,Z1553⟩,⟨(R u49 (R u34 Z2528 34) 49),(R Z6058 u28 28),(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩,⟨Z3432,(R (R Z7372 u40 40) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R Z984 u84 84),Z5155,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 Z1917 109),(R Z5599 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2763,(R (R Z6420 u40 40) u104 104),Z2763,Z2763⟩,⟨Z3672,(R Z7679 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4246,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1216,Z5275,Z1216,Z1216⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R Z5727 u96 96) u103 103),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z2982,(R Z6830 u28 28),Z2982,Z2982⟩⟩,⟨⟨(R u12 Z470 12),(R Z4552 u96 96),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1412,(R (R Z5382 u84 84) u103 103),Z1412,Z1412⟩,⟨(R u45 Z2384 45),(R Z5833 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3260 u128 128),Z7155,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 Z709 80),(R Z5091 u96 96),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1595 93),Z5498,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2587 49),Z6154,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3488,(R Z7515 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u93 Z1070 93),Z5176,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1999 u40 40),(R Z5625 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2783,(R Z6478 u88 88),Z2783,Z2783⟩,⟨Z3733,(R Z7727 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3811,(R (R Z7813 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z1127,(R Z5211 u96 96),Z1127,Z1127⟩,⟨Z2159,(R Z5658 u96 96),Z2159,Z2159⟩,⟨Z2822,(R (R Z6610 u40 40) u104 104),Z2822,Z2822⟩⟩,⟨⟨Z267,(R Z4328 u96 96),Z267,Z267⟩,⟨(R Z1330 u28 28),Z5303,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2300 45),Z5760,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3038,(R (R Z6924 u40 40) u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u12 Z515 12),Z4658,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1489 93),(R Z5420 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5871,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7245 u28 28),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5118,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1801,(R Z5538 u96 96),Z1801,Z1801⟩,⟨(R u60 Z2648 60),(R (R Z6264 u40 40) u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3551,(R Z7584 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1155,Z5233,Z1155,Z1155⟩,⟨Z2211,(R Z5682 u103 103),Z2211,Z2211⟩,⟨Z2853,(R (R Z6740 u40 40) u104 104),Z2853,Z2853⟩⟩,⟨⟨Z300,Z4416,Z300,Z300⟩,⟨Z1357,(R (R Z5329 u84 84) u96 96),Z1357,Z1357⟩,⟨(R u109 Z2324 109),(R Z5789 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z7011 u40 40) u104 104),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4714,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1505 29),(R Z5455 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),Z6004,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,(R (R (R Z7335 u40 40) u88 88) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z936,(R (R Z5140 u96 96) u103 103),Z936,Z936⟩,⟨Z1853,Z5570,Z1853,Z1853⟩,⟨(R u113 Z2720 113),Z6374,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3616,(R (R Z7641 u28 28) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4172,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1197 u88 88),(R Z5259 u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2237,(R Z5713 u96 96),Z2237,Z2237⟩,⟨(R u113 Z2933 113),(R Z6807 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4524 u96 96) u103 103),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1394,(R (R Z5366 u84 84) u96 96),Z1394,Z1394⟩,⟨(R u109 Z2357 109),Z5813,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3202,(R (R (R Z7120 u28 28) u40 40) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5073 u84 84),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1557 29),Z5476,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6078,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩,⟨Z3451,Z7380,Z3451,Z3451⟩⟩,⟨⟨Z990,Z5159,Z990,Z990⟩,⟨(R u34 Z1943 34),(R Z5603 u96 96),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2771,Z6434,Z2771,Z2771⟩,⟨Z3680,(R Z7703 u28 28),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4256 u84 84),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1227 u8 8),Z5279,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u12 Z2257 12),(R Z5732 u96 96),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2992,(R Z6834 u28 28),Z2992,Z2992⟩⟩,⟨⟨Z477,Z4584,Z477,Z477⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5390 u84 84) u103 103),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2394 45),Z5842,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3266 64),(R (R Z7180 u40 40) u104 104),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z745 u16 16),Z5095,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5508,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z6182,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3496,(R (R Z7531 u40 40) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u93 Z1083 93),Z5182,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2089 45),Z5632,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2787,(R (R (R Z6502 u28 28) u40 40) u104 104),Z2787,Z2787⟩,⟨Z3739,(R (R Z7772 u40 40) u104 104),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R (R Z7798 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z1105,Z5189,Z1105,Z1105⟩,⟨(R u109 Z2121 109),Z5639,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2803,(R Z6518 u28 28),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z221 65),(R Z4288 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),(R Z5288 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z5738 u96 96),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R Z2998 u124 124),(R (R Z6856 u40 40) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z502,Z4608,Z502,Z502⟩,⟨(R u29 Z1470 29),(R Z5399 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2409 109),Z5849,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R (R Z7219 u40 40) u104 104),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨(R u80 Z755 80),Z5101,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5522,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2612 113),Z6198,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3506,(R (R Z7543 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z5218,Z1140,Z1140⟩,⟨(R Z2183 u98 98),Z5665,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2836 u103 103),(R (R Z6618 u40 40) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u72 Z277 72),Z4356,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1342,Z5312,Z1342,Z1342⟩,⟨(R u109 Z2313 109),Z5770,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3045,(R (R Z6963 u40 40) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u12 Z521 12),Z4672,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1494 93),Z5433,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2499 49),Z5954,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3319,(R (R Z7268 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z906,Z5125,Z906,Z906⟩,⟨Z1815,Z5546,Z1815,Z1815⟩,⟨(R (R Z2676 u84 84) u124 124),Z6282,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3572,(R (R Z7607 u40 40) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z1170,Z5242,Z1170,Z1170⟩,⟨Z2218,Z5694,Z2218,Z2218⟩,⟨(R (R Z2888 u88 88) u128 128),Z6759,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z328 72),Z4450,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1380,(R Z5336 u84 84),Z1380,Z1380⟩,⟨(R u45 Z2330 45),Z5797,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7037,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z567 12),Z4732,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1510 29),(R Z5460 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2520 113),Z6020,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3372,(R Z7346 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z959,(R Z5146 u96 96),Z959,Z959⟩,⟨(R (R Z1867 u98 98) u104 104),Z5577,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2749,Z6390,Z2749,Z2749⟩,⟨Z3639,(R (R (R Z7663 u40 40) u88 88) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4188,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1203,(R Z5264 u96 96),Z1203,Z1203⟩,⟨Z2242,(R Z5719 u96 96),Z2242,Z2242⟩,⟨(R u60 Z2950 60),(R (R Z6818 u28 28) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4534 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,(R (R Z5372 u84 84) u96 96),Z1404,Z1404⟩,⟨(R u109 Z2362 109),(R Z5823 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3209,(R (R Z7145 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z671,(R (R Z5080 u84 84) u103 103),Z671,Z671⟩,⟨(R u29 Z1568 29),(R Z5483 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2555 113),Z6114,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3458,Z7498,Z3458,Z3458⟩⟩,⟨⟨Z999,(R Z5165 u103 103),Z999,Z999⟩,⟨(R (R Z1973 u98 98) u104 104),Z5610,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2776,(R Z6458 u88 88),Z2776,Z2776⟩,⟨Z3710,(R (R (R Z7709 u28 28) u40 40) u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R (R Z7803 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z1114,(R (R Z5197 u84 84) u96 96),Z1114,Z1114⟩,⟨Z2136,Z5649,Z2136,Z2136⟩,⟨Z2809,Z6578,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z233 65),(R Z4298 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),Z5294,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2279,(R Z5743 u96 96),Z2279,Z2279⟩,⟨(R u60 Z3005 60),(R (R Z6860 u40 40) u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4624 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1481 29),(R Z5407 u84 84),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2421 109),Z5856,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7231 u88 88),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨(R u80 Z807 80),Z5108,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1782,Z5531,Z1782,Z1782⟩,⟨(R u113 Z2616 113),Z6220,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3536,(R (R (R Z7570 u40 40) u88 88) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3856,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1145 u88 88),(R Z5224 u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2187 u98 98),Z5671,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2840,Z6638,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z287 72),Z4368,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1348,(R Z5318 u84 84),Z1348,Z1348⟩,⟨(R u109 Z2317 109),Z5777,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3050 u124 124),(R Z6983 u28 28),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z550,Z4693,Z550,Z550⟩,⟨(R u93 Z1498 93),(R Z5443 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),Z5976,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3327,Z7281,Z3327,Z3327⟩⟩,⟨⟨Z927,(R Z5130 u103 103),Z927,Z927⟩,⟨(R u34 Z1821 34),Z5557,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6354 u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3589,Z7614,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4130,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1187,Z5248,Z1187,Z1187⟩,⟨Z2223,Z5703,Z2223,Z2223⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z6794 u88 88),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4470 u96 96),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1385 u28 28),(R Z5347 u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2334 45),Z5803,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7060 u40 40) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5062 u96 96),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1534 93),Z5466,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2524 49),Z6046,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3382,(R (R Z7362 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z980,Z5151,Z980,Z980⟩,⟨(R u45 Z1873 45),Z5593,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2757,(R Z6406 u28 28),Z2757,Z2757⟩,⟨Z3645,(R Z7669 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4212 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1210,Z5270,Z1210,Z1210⟩,⟨(R u60 Z2248 60),(R Z5724 u96 96),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z2962 60),(R Z6823 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z459,(R Z4546 u96 96),Z459,Z459⟩,⟨Z1409,(R Z5377 u84 84),Z1409,Z1409⟩,⟨Z2381,(R Z5828 u103 103),Z2381,Z2381⟩,⟨Z3255,(R (R Z7149 u40 40) u104 104),Z3255,Z3255⟩⟩,⟨⟨(R Z695 u16 16),(R Z5087 u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1592 93),Z5492,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2577 49),(R (R Z6138 u40 40) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3464,(R Z7506 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z1008,Z5172,Z1008,Z1008⟩,⟨Z1990,Z5619,Z1990,Z1990⟩,⟨Z2780,(R Z6470 u88 88),Z2780,Z2780⟩,⟨Z3718,(R Z7715 u28 28),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R (R Z7808 u40 40) u104 104),(R u65 Z27 65)⟩,⟨Z1119,(R Z5204 u84 84),Z1119,Z1119⟩,⟨(R u34 Z2150 34),(R (R Z5655 u96 96) u103 103),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2817,(R (R Z6604 u40 40) u104 104),Z2817,Z2817⟩⟩,⟨⟨Z256,(R Z4312 u84 84),Z256,Z256⟩,⟨Z1316,Z5299,Z1316,Z1316⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5749 u96 96),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3018,Z6866,Z3018,Z3018⟩⟩,⟨⟨(R Z511 u76 76),(R Z4648 u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1486 93),(R Z5413 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5864,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u64 Z3279 64),(R (R (R Z7240 u28 28) u40 40) u104 104),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5114,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1791 u33 33),(R Z5535 u96 96),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u60 Z2645 60),(R Z6251 u28 28),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3545,(R (R (R Z7580 u28 28) u40 40) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3868,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1149,Z5228,Z1149,Z1149⟩,⟨Z2198,Z5676,Z2198,Z2198⟩,⟨Z2847,Z6694,Z2847,Z2847⟩⟩,⟨⟨Z291,Z4402,Z291,Z291⟩,⟨Z1354,(R Z5325 u84 84),Z1354,Z1354⟩,⟨(R u109 Z2321 109),Z5784,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7003,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z556,Z4704,Z556,Z556⟩,⟨(R u29 Z1502 29),Z5449,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2512 113),(R Z5984 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,Z7323,Z3337,Z3337⟩⟩,⟨⟨(R Z932 u84 84),Z5136,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u34 Z1833 34),(R Z5564 u103 103),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2713 113),Z6368,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3613,(R (R Z7638 u28 28) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4160 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1194,Z5256,Z1194,Z1194⟩,⟨Z2234,(R Z5710 u96 96),Z2234,Z2234⟩,⟨(R u113 Z2921 113),Z6801,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4516 u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1391,(R Z5358 u84 84),Z1391,Z1391⟩,⟨(R u45 Z2338 45),Z5809,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3158,Z7100,Z3158,Z3158⟩⟩,⟨⟨Z618,Z5069,Z618,Z618⟩,⟨(R u29 Z1554 29),(R Z5473 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2529 49),Z6066,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3433,(R (R Z7373 u40 40) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R Z985 u84 84),Z5156,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1920 u103 103),(R (R Z5600 u96 96) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2764,Z6422,Z2764,Z2764⟩,⟨Z3675,(R (R (R Z7697 u28 28) u40 40) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4250,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1219,Z5276,Z1219,Z1219⟩,⟨Z2253,(R (R Z5728 u96 96) u103 103),Z2253,Z2253⟩,⟨Z2989,(R (R (R Z6831 u28 28) u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z471 12),Z4553,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z5383 u84 84),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u45 Z2385 45),(R Z5837 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3261 u128 128),Z7159,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z722,Z5092,Z722,Z722⟩,⟨(R u64 Z1615 64),Z5499,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u49 Z2588 49),Z6156,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3489,(R Z7516 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1076 93),Z5177,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2001 u40 40),(R Z5627 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2784,(R Z6482 u88 88),Z2784,Z2784⟩,⟨Z3735,(R (R Z7769 u40 40) u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3813,Z7819,(R u65 Z31 65)⟩,⟨Z1128,Z5212,Z1128,Z1128⟩,⟨Z2165,(R Z5659 u96 96),Z2165,Z2165⟩,⟨Z2828,(R (R Z6611 u40 40) u104 104),Z2828,Z2828⟩⟩,⟨⟨(R Z268 u8 8),Z4334,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1333 u28 28),Z5305,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2302 45),(R Z5762 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3041,Z6926,Z3041,Z3041⟩⟩,⟨⟨(R u12 Z516 12),Z4660,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1490 93),Z5422,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),Z5875,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R (R Z7257 u40 40) u104 104),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5119 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1811,(R Z5540 u96 96),Z1811,Z1811⟩,⟨Z2651,Z6265,Z2651,Z2651⟩,⟨Z3563,(R Z7585 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1158,Z5234,Z1158,Z1158⟩,⟨Z2212,(R Z5685 u103 103),Z2212,Z2212⟩,⟨(R u64 Z2855 64),Z6743,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z315,Z4418,Z315,Z315⟩,⟨Z1358,(R Z5330 u84 84),Z1358,Z1358⟩,⟨(R u109 Z2325 109),(R Z5792 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R (R Z7013 u40 40) u104 104),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R Z560 u76 76),Z4716,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1506 29),(R (R Z5456 u96 96) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2516 113),Z6006,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,(R Z7340 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z941,(R Z5141 u96 96),Z941,Z941⟩,⟨Z1854,Z5571,Z1854,Z1854⟩,⟨Z2731,Z6378,Z2731,Z2731⟩,⟨Z3620,(R (R (R Z7652 u40 40) u88 88) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4176,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1198 u88 88),(R (R Z5260 u96 96) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2238,(R Z5715 u96 96),Z2238,Z2238⟩,⟨(R u113 Z2934 113),Z6809,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4526 u96 96),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1395,(R (R Z5367 u84 84) u96 96),Z1395,Z1395⟩,⟨(R u109 Z2358 109),Z5816,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3205 u128 128),(R Z7121 u28 28),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5074 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),Z5477,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2549 113),Z6082,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3452,(R Z7489 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z992,Z5160,Z992,Z992⟩,⟨(R Z1948 u40 40),(R Z5604 u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2772,Z6438,Z2772,Z2772⟩,⟨Z3684,(R (R (R Z7705 u28 28) u40 40) u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4258 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1254,Z5281,Z1254,Z1254⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z5733 u96 96),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R Z2993 u124 124),(R Z6836 u28 28),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z478,Z4588,Z478,Z478⟩,⟨(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R Z5391 u84 84) u103 103),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u45 Z2395 45),Z5843,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3267 64),Z7182,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z746 u16 16),Z5096,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5510 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6186 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3498,(R (R Z7539 u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z1091,Z5183,Z1091,Z1091⟩,⟨(R u45 Z2096 45),Z5633,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2795,(R (R (R Z6503 u28 28) u40 40) u104 104),Z2795,Z2795⟩,⟨Z3741,(R (R Z7773 u40 40) u104 104),Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32442 ok32442)
