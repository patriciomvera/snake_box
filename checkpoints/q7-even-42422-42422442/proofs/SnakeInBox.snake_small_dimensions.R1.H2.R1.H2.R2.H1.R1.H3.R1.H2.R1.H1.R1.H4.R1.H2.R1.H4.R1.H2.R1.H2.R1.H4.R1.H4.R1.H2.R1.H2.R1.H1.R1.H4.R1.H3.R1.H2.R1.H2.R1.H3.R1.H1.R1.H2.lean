import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s31488 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 57349) (lf 57349)) (node (lf 972878684850667668) (lf 6198790635077291409424) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 532543) (lf 698134917183275016) (lf 532543) (lf 532543)) (node (lf 1585337444088873040) (lf 11006902308) (lf 1585337444088873040) (lf 1585337444088873040))) (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 3154436103) (lf 810733705034432536) (lf 3154436103) (lf 3154436103)) (node (lf 118761216049288) (lf 738675561106538518) (lf 118761216049288) (lf 118761216049288)) (node (lf 197919140266024) (lf 891802893152731172) (lf 197919140266024) (lf 197919140266024))) (node (node (lf 7526974222789667537028) (lf 783712101566103580) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 810743600907665436) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 972878680487821339) (lf 1728595) (lf 1728595)) (lf 16577880279)) (node (node (lf 83418980732527781374738436) (lf 864785697394393132) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424645268) (lf 918833291304992808) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 9529851918) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440925))) (node (node (node (lf 1335431) (lf 3277145) (lf 1335431) (lf 1335431)) (node (lf 121506572181645) (lf 6198817656675055681552) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601592) (lf 698139315498287116) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925349) (lf 16509747248) (lf 1925349) (lf 1925349))) (node (node (lf 11342520455) (lf 783715955024183312) (lf 11342520455) (lf 11342520455)) (node (lf 57727649128487) (lf 7527028270378879615000) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124497688531386380) (lf 12349300792) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906726093) (lf 891820483057057840) (lf 15906726093) (lf 15906726093))) (node (node (lf 96217938911371) (lf 1008892084880957468) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957880799342247591950) (lf 7896125283639350624284) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 46734814781461) (lf 1071971070926241872) (lf 46734814781461) (lf 46734814781461)) (lf 8658002029)) (node (node (lf 7822122132367603810436) (lf 954858784151855150) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543145) (lf 7895990184446622285868) (lf 4362543145) (lf 4362543145)) (node (lf 15101272277) (lf 90169885884436) (lf 15101272277) (lf 15101272277)) (lf 3162407))) (node (node (node (lf 2483200005) (lf 3195235) (lf 2483200005) (lf 2483200005)) (node (lf 999903581552459926) (lf 6420241635954756255760) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1728707) (lf 1107970729880502284) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 13288603718) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 1008885487811190800) (lf 13624254603) (lf 13624254603)) (node (lf 101716168319113) (lf 8264925054926368129048) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436432455) (lf 90170355744804) (lf 5436432455) (lf 5436432455)) (lf 15973843152)) (node (node (lf 44531361882121) (lf 864777994370547742) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941189365777) (lf 8264916051025648255006) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704738771093) (lf 90169080578056) (lf 134704738771093) (lf 134704738771093)) (lf 3260675)) (node (node (lf 118207768879239) (lf 117659824472131) (lf 118207768879239) (lf 118207768879239)) (node (lf 499739) (lf 864790096179101742) (lf 499739) (lf 499739)) (node (lf 1728715) (lf 101165136543766) (lf 1728715) (lf 1728715)) (lf 3211569))) (node (node (node (lf 1543577607) (lf 3178869) (lf 1543577607) (lf 1543577607)) (node (lf 99517413531813) (lf 963869285968166928) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575395639430) (lf 1071941932995690510) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 747687701318516772) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720907) (lf 918817891968114712) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417261) (lf 6420178592157042720796) (lf 1417261) (lf 1417261)) (node (lf 12322920488879004368910) (lf 1062940781927301158) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 2007157)) (node (node (lf 114358941221000) (lf 107214464679976) (lf 114358941221000) (lf 114358941221000)) (node (lf 16308920467) (lf 7822338308443889827870) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151174) (lf 639588116121894924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244301)) (node (node (lf 31337759285257) (lf 1008911880586788928) (lf 31337759285257) (lf 31337759285257)) (node (lf 855787295240175770) (lf 963875885453852736) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6376054815) (lf 828744798566744086) (lf 6376054815) (lf 6376054815)) (lf 3522881)))) (node (node (node (node (lf 286727) (lf 3244369) (lf 286727) (lf 286727)) (node (lf 1269787) (lf 7526956208386795044880) (lf 1269787) (lf 1269787)) (node (lf 516127) (lf 738675560167014408) (lf 516127) (lf 516127)) (node (lf 123709958095064) (lf 11140923430) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 22541129293831) (lf 107215269134371) (lf 22541129293831) (lf 22541129293831)) (node (lf 783718705347707014) (lf 6198817661073102192664) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 614411) (lf 85222217875478) (lf 614411) (lf 614411)) (node (lf 16040960235) (lf 828753594659766310) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980976582788) (lf 107214464581660) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1062944631225090188) (lf 7895990175650529263644) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7718232147) (lf 107762542248004) (lf 7718232147) (lf 7718232147)) (lf 16577880279)) (node (node (lf 117108257235091) (lf 918841537910636588) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825524759) (lf 7527136365566029725736) (lf 3825524759) (lf 3825524759)) (node (lf 53332287348761) (lf 118756785979406) (lf 53332287348761) (lf 53332287348761)) (lf 3359007))) (node (node (node (lf 1597579) (lf 3473755) (lf 1597579) (lf 1597579)) (node (lf 990895282651873420) (lf 7084261372214724771856) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115624304824) (lf 738675560435449868) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 114361557975096) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325701) (lf 107214464483344) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339370061861) (lf 6420241640352802766872) (lf 31339370061861) (lf 31339370061861)) (node (lf 130306155323589) (lf 13288824902) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 972885278631592004) (lf 15906480301) (lf 15906480301))) (node (node (lf 783705509597364358) (lf 878294296917508126) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 96218744414351) (lf 6346436652957855711262) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610133) (lf 129752774836328) (lf 64327403610133) (lf 64327403610133)) (lf 208914994790460)) (node (node (lf 7822230220957885309060) (lf 1008913530592428078) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288703145) (lf 954862088592457772) (lf 106115288703145) (lf 106115288703145)) (node (lf 1843417) (lf 108861583835156) (lf 1843417) (lf 1843417)) (lf 3375405))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (node (lf 319523) (lf 7822194185559232315408) (lf 319523) (lf 319523)) (node (lf 11953940561512599404548) (lf 738675560569667598) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564517) (lf 13959692368) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 878287699444989976) (lf 1155085) (lf 1155085)) (node (lf 828755251310133384) (lf 963869286505037848) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449747527) (lf 90170356203556) (lf 7449747527) (lf 7449747527)) (lf 1949904)) (node (node (lf 10035389073414974177288) (lf 954849988058832926) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737416605737) (lf 7822203200455068467230) (lf 35737416605737) (lf 35737416605737)) (node (lf 8117540287063797563540) (lf 114358336749576) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3350935)) (node (node (lf 7895918115861830975622) (lf 123157382692931) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417835) (lf 1008905284255219758) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 129752439291926) (lf 15101305045) (lf 15101305045)) (lf 3359031))) (node (node (node (lf 2617368583) (lf 3309941) (lf 2617368583) (lf 2617368583)) (node (lf 125905424130181) (lf 7896071233846752313360) (lf 125905424130181) (lf 125905424130181)) (node (lf 14564335815) (lf 9932333076) (lf 14564335815) (lf 14564335815)) (node (lf 7986798663) (lf 8781397866791225835556) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093899) (lf 963877532842246168) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926403964965) (lf 7822131141761518780444) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223377) (lf 107762541953072) (lf 6510223377) (lf 6510223377)) (lf 16443662549)) (node (node (lf 10134659219) (lf 918841537642201128) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 8265105202209998159902) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038389123694614) (lf 114358605185036) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3408145)) (node (node (lf 10330428896601853558792) (lf 954875284275494988) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 532541) (lf 1008918478797406284) (lf 532541) (lf 532541)) (node (lf 15101321375) (lf 1098960780235505686) (lf 15101321375) (lf 15101321375)) (lf 3293509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1286299) (lf 6198808649475800924176) (lf 1286299) (lf 1286299)) (node (lf 1581247) (lf 882790748243132424) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 13153894448) (lf 843877) (lf 843877))) (node (node (lf 9740061028098481635332) (lf 734173610343907344) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1035923583015338118) (lf 7084261376612771282968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 936833944711200790) (lf 1679437) (lf 1679437)) (node (lf 1071986469458493610) (lf 1062940778772693030) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 2080514063) (lf 918820090991370268) (lf 2080514063) (lf 2080514063)) (node (lf 1433647) (lf 954862087518715932) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 936857584546742342) (lf 14295916691) (lf 14295916691)) (lf 16577667257)) (node (node (lf 99516339658901) (lf 98967723819043) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228177943) (lf 7896125290236420390952) (lf 4228177943) (lf 4228177943)) (node (lf 1549291054346960920) (lf 9530507278) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3490079))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 10551816850382935736334) (lf 8264852992934283558928) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1597507) (lf 882790748511567884) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 12349079608) (lf 1925283) (lf 1925283))) (node (node (lf 10268844169) (lf 918823943845543952) (lf 10268844169) (lf 10268844169)) (node (lf 57728185999397) (lf 7822194189957278826520) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886822541) (lf 1269864) (lf 130305886822541) (lf 130305886822541)) (lf 7449927727)) (node (node (lf 1187857) (lf 783715955963707422) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 7895963155152276619294) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308436063486623764) (lf 1108016360619688046) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 15973728446)) (node (node (lf 5838675991) (lf 112162266964044) (lf 5838675991) (lf 5838675991)) (node (lf 12416622761) (lf 7822284272944942678060) (lf 12416622761) (lf 12416622761)) (node (lf 1558297153620230170) (lf 129752305074196) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3522861))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (node (lf 1368227) (lf 7084333429808762830864) (lf 1368227) (lf 1368227)) (node (lf 15369609413) (lf 85221681004558) (lf 15369609413) (lf 15369609413)) (node (lf 15906676901) (lf 16509747304) (lf 15906676901) (lf 15906676901))) (node (node (lf 42332338626565) (lf 783715955561054232) (lf 42332338626565) (lf 42332338626565)) (node (lf 3154485291) (lf 7896071238244798824472) (lf 3154485291) (lf 3154485291)) (node (lf 5033746447) (lf 1107975678689460260) (lf 5033746447) (lf 5033746447)) (lf 7852679219)) (node (node (lf 114908697059469) (lf 1008895937332641822) (lf 114908697059469) (lf 114908697059469)) (node (lf 11215841098488869093392) (lf 918833290633904158) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002018649834291348) (lf 9127854088) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3547567)) (node (node (lf 963857191810515078) (lf 918841539252813888) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548459) (lf 8265006131814288850990) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 10067378198) (lf 14832803997) (lf 14832803997)) (lf 3391803))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 125906229436549) (lf 8265060158517142978576) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027366537) (lf 85222083657748) (lf 14027366537) (lf 14027366537)) (node (lf 16040911015) (lf 972867685371478052) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293082253) (lf 711654507528044572) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416805) (lf 8264898035527627112476) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712333) (lf 10402725936) (lf 1712333) (lf 1712333)) (lf 16443547829)) (node (node (lf 14161207443) (lf 1008898686447255592) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 7527046293573482151976) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164759) (lf 7674674273965792755724) (lf 135804116164759) (lf 135804116164759)) (lf 3178773)) (node (node (lf 10330573028832560971784) (lf 1008918473160097859) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559221) (lf 7896125303430559924288) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 972859991474765846) (lf 1843297) (lf 1843297)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 1286173) (lf 7084252365015470014480) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1071941932593037320) (lf 1581121) (lf 1581121)) (node (lf 942147) (lf 852016) (lf 942147) (lf 942147))) (node (node (lf 92918464454791) (lf 878294295977984016) (lf 92918464454791) (lf 92918464454791)) (node (lf 22542605918217) (lf 8264852997332330070040) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 82471962238998) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693645) (lf 891803994274971686) (lf 7315693645) (lf 7315693645))) (node (node (lf 87420906365067) (lf 963859940924637212) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060943) (lf 7822284264148849655836) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 1071965573368102982) (lf 1744981) (lf 1744981)) (lf 135256306548920)) (node (node (lf 99516339626117) (lf 864786790463569966) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512784544570687510) (lf 8265105207707556298792) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 119311441764505) (lf 78072305287182) (lf 119311441764505) (lf 119311441764505)) (lf 3227941))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 86441664369572064459407374) (lf 7084306408210998558736) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 680003) (lf 85221547245580) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 134153572876356) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 963849490866135056) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999369) (lf 7084333434206809341976) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707800064226900869260) (lf 16510050422) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040911023)) (node (node (lf 26939175854089) (lf 98966650249246) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071961176664260750) (lf 7084324430306089467934) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319301) (lf 81372987424776) (lf 134704470319301) (lf 134704470319301)) (lf 3162371)) (node (node (lf 87421443301523) (lf 116560313475156) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416524441) (lf 7896125292435443646508) (lf 12416524441) (lf 12416524441)) (node (lf 1810587) (lf 738671705970737172) (lf 1810587) (lf 1810587)) (lf 3457327))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (node (lf 10773348923201055662114) (lf 8264925050528321617936) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8412670172895966150788) (lf 972855590743400462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820014244) (lf 135255903092846) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 42333143932933) (lf 107214464548888) (lf 42333143932933) (lf 42333143932933)) (node (lf 15772000427) (lf 8265060162915189489688) (lf 15772000427) (lf 15772000427)) (node (lf 12322920488879407054918) (lf 936839992360697894) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16443662515)) (node (node (lf 936828446616682632) (lf 878296496611885096) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 417811) (lf 7527136360068471586846) (lf 417811) (lf 417811)) (node (lf 65426915254343) (lf 74773770403848) (lf 65426915254343) (lf 65426915254343)) (lf 3293449)) (node (node (lf 48929945346069) (lf 963875879145439267) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564827) (lf 8265096203806836424750) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 738672809240461334) (lf 6510338135) (lf 6510338135)) (lf 3375425))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 5829873772398985314328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 972891882010476680) (lf 85222084116500) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 197919140266084) (lf 1107975676205858852) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 112710479093893) (lf 878294296783290396) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307651596) (lf 7527046286976412385308) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1843409) (lf 135250333057072) (lf 1843409) (lf 1843409)) (lf 7986896983)) (node (node (lf 46731190542357) (lf 878297596391964716) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 7822203205952626606120) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 675618012652552206) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3408153)) (node (node (lf 101715094462601) (lf 1008922877850550356) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058205) (lf 8265105220901695832128) (lf 12685058205) (lf 12685058205)) (node (lf 12987084341976450662480) (lf 108862657576996) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3457357))))) (node (node (node (node (node (lf 286725) (lf 3457359) (lf 286725) (lf 286725)) (node (lf 7969822186296669536392) (lf 6420151563962208682000) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592303) (lf 698136016694919176) (lf 4362592303) (lf 4362592303)) (node (lf 123710025179345) (lf 11140464678) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 7084252369413516525592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 747680004065943574) (lf 1663051) (lf 1663051)) (node (lf 197919140249640) (lf 972867686445547556) (lf 197919140249640) (lf 197919140249640))) (node (node (lf 7527046280383705464964) (lf 878297595318222876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812884109) (lf 7084333436405832597532) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839167571) (lf 1071957876786708536) (lf 5839167571) (lf 5839167571)) (lf 2023655)) (node (node (lf 10182981044251920580612) (lf 864785690951942188) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3825623079) (lf 954862088324022312) (lf 3825623079) (lf 3825623079)) (node (lf 1777753) (lf 101164599672846) (lf 1777753) (lf 1777753)) (lf 3473693))) (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 846763051944411276) (lf 6346391609265000529936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664705601584) (lf 698140415009931276) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1990885) (lf 1048624) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432581) (lf 878297594512916496) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174537) (lf 7822176175558769311768) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124496039062568972) (lf 13153894427) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906726061) (lf 107759119401008) (lf 15906726061) (lf 15906726061))) (node (node (lf 96217938911367) (lf 1008913529384468508) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943850287122169870) (lf 8265060165114212745244) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135158293) (lf 118757658525784) (lf 64327135158293) (lf 64327135158293)) (lf 208915800162412)) (node (node (lf 7822230220957885309074) (lf 963865983540813870) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543129) (lf 8264925065921484406828) (lf 4362543129) (lf 4362543129)) (node (lf 1777877) (lf 9932505108) (lf 1777877) (lf 1777877)) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 999903581552459918) (lf 810742500590714896) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1613893) (lf 698139315632504846) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 118761215164496) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 1008913528579162128) (lf 11476787339) (lf 11476787339)) (node (lf 828755251310133384) (lf 864790094702706712) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449747531) (lf 882795697320525860) (lf 7449747531) (lf 7449747531)) (lf 1949932)) (node (node (lf 44533509398541) (lf 878307491057238046) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416622121) (lf 810743601041883166) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206597) (lf 91268592222216) (lf 134705007206597) (lf 134705007206597)) (lf 3285391)) (node (node (lf 118208171532435) (lf 117660831875158) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 918833291707645998) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 108861718052886) (lf 1728667) (lf 1728667)) (lf 3244337))) (node (node (node (lf 2617319431) (lf 3195253) (lf 2617319431) (lf 2617319431)) (node (lf 95119098552453) (lf 1008905282241953808) (lf 95119098552453) (lf 95119098552453)) (node (lf 14027382981) (lf 1098963530759962638) (lf 14027382981) (lf 14027382981)) (node (lf 7047274535) (lf 6789149506826970382372) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743115) (lf 918841536568459288) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055131685) (lf 810734804814512156) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1071947981182058534) (lf 1712209) (lf 1712209)) (lf 7852679253)) (node (node (lf 1204243) (lf 864783498371137576) (lf 1204243) (lf 1204243)) (node (lf 1089970077883973778) (lf 7896125284738862252062) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 103366625961301253300994070) (lf 82472767504396) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3293453)) (node (node (lf 48929945329673) (lf 1008911876090257472) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548349) (lf 1008911881727639616) (lf 1548349) (lf 1548349)) (node (lf 778271) (lf 972859988790083606) (lf 778271) (lf 778271)) (lf 3547567)))) (node (node (node (node (lf 548871) (lf 3375445) (lf 548871) (lf 548871)) (node (lf 237595) (lf 7895891089861657165840) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 747682759421771784) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 135251071254566) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 22541666230281) (lf 878285499884830736) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035923583082487970) (lf 6346391613663047041048) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 15772262603) (lf 882790749182656534) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 882796790993518630) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 864780749122306076) (lf 1171471) (lf 1171471)) (node (lf 1062952877763674252) (lf 8264925057125391384604) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839151123) (lf 1062957274601717828) (lf 5839151123) (lf 5839151123)) (lf 16577781975)) (node (node (lf 99516339626131) (lf 1008900885470511148) (lf 99516339626131) (lf 99516339626131)) (node (lf 7986421799) (lf 7822284270745919422504) (lf 7986421799) (lf 7986421799)) (node (lf 53332287332377) (lf 9530310670) (lf 53332287332377) (lf 53332287332377)) (lf 3408159))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 8117414155484147122316) (lf 7526983229984559317008) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953567420) (lf 747682759690207244) (lf 12953567420) (lf 12953567420)) (node (lf 1892547) (lf 118759604551736) (lf 1892547) (lf 1892547))) (node (node (lf 10268778629) (lf 864780748316999696) (lf 10268778629) (lf 10268778629)) (node (lf 26940786647049) (lf 810742501127585816) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724033677) (lf 13959913552) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 972886379753832518) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 783713206245908618) (lf 774708756708950046) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 131403384971407) (lf 6420223629252828135454) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 130852286480488) (lf 64327135043605) (lf 64327135043605)) (lf 16510730462)) (node (node (lf 1237015) (lf 105565197197376) (lf 1237015) (lf 1237015)) (node (lf 106115288703129) (lf 963869287847215148) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272217) (lf 114359142055956) (lf 15101272217) (lf 15101272217)) (lf 3391789))) (node (node (node (lf 11074084997) (lf 3260777) (lf 11074084997) (lf 11074084997)) (node (lf 352291) (lf 7895981161854204739600) (lf 352291) (lf 352291)) (node (lf 11953940565910645915652) (lf 747675606019432462) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 135254426697816) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740152582155) (lf 711652308504789016) (lf 24740152582155) (lf 24740152582155)) (node (lf 101166412513416) (lf 1008905282778824728) (lf 101166412513416) (lf 101166412513416)) (node (lf 5436399631) (lf 1062939682415673380) (lf 5436399631) (lf 5436399631)) (lf 1933520)) (node (node (lf 10035389090457605750796) (lf 954870333990141982) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 26941055115281) (lf 7895990176750040891422) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002018649834406036) (lf 118756383326216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3449251)) (node (node (lf 963857191877664914) (lf 123158390014048) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11584834534455200006170) (lf 7527136368864564609070) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101305037) (lf 130851950936086) (lf 15101305037) (lf 15101305037)) (lf 3424567))) (node (node (node (lf 4764852231) (lf 3162487) (lf 4764852231) (lf 4764852231)) (node (lf 99517413499013) (lf 8265006115321614434320) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027382921) (lf 10403086356) (lf 14027382921) (lf 14027382921)) (node (lf 6912794663) (lf 828752495148138532) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720901) (lf 1008889885857701912) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926403964941) (lf 7895918118056491204636) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395921) (lf 108862053597232) (lf 53331750395921) (lf 53331750395921)) (lf 16443662517)) (node (node (lf 12013707411) (lf 954855485616971816) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 6420241649148895789096) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 135249326424076) (lf 135804250415303) (lf 135804250415303)) (lf 3457297)) (node (node (lf 10330573011789929414664) (lf 963882476215304227) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094009373) (lf 1008922876843917396) (lf 4094009373) (lf 4094009373)) (node (lf 1827031) (lf 82471962411030) (lf 1827031) (lf 1827031)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 1302683) (lf 6346382602065745772560) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 891797947497889800) (lf 12819226783) (lf 12819226783)) (node (lf 827459) (lf 13288128560) (lf 827459) (lf 827459))) (node (node (lf 9740061028098951421958) (lf 711647910458277904) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1384489) (lf 7526983234382605828120) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 85222218334230) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 828753597881057318) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 918841536836894748) (lf 3154255887) (lf 3154255887)) (node (lf 26941189349415) (lf 963869286773473308) (lf 26941189349415) (lf 26941189349415)) (node (lf 16309215443) (lf 972886381565771846) (lf 16309215443) (lf 16309215443)) (lf 16443449529)) (node (node (lf 117108525703317) (lf 98967724777518) (lf 117108525703317) (lf 117108525703317)) (node (lf 7986274327) (lf 8265060171711282511912) (lf 7986274327) (lf 7986274327)) (node (lf 123709622509781) (lf 747675606690611214) (lf 123709622509781) (lf 123709622509781)) (lf 3522847))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 10551960965571011592206) (lf 6346436645261274316816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 891797947766325260) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 114362363281476) (lf 1990851) (lf 1990851))) (node (node (lf 11342585993) (lf 918813493921603600) (lf 11342585993) (lf 11342585993)) (node (lf 57727112224777) (lf 7895981166252251250712) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629901) (lf 15838961772) (lf 130306960629901) (lf 130306960629901)) (lf 1958123)) (node (node (lf 9346855575561) (lf 783713201077731358) (lf 9346855575561) (lf 9346855575561)) (node (lf 855780147877691534) (lf 8264898036627138740254) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308434414017740820) (lf 76974940848136) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 135255903944894)) (node (node (lf 2080563219) (lf 112162266251331) (lf 2080563219) (lf 2080563219)) (node (lf 12416622745) (lf 7896071249239915102252) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 134150351650836) (lf 1827037) (lf 1827037)) (lf 3359023))) (node (node (node (lf 13221601413) (lf 3195245) (lf 13221601413) (lf 13221601413)) (node (lf 1400995) (lf 7527055287578597376016) (lf 1400995) (lf 1400995)) (node (lf 15369674949) (lf 882790748645785614) (lf 15369674949) (lf 15369674949)) (node (lf 16443547845) (lf 1048680) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957921293) (lf 878297595049787416) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154468875) (lf 8265006119719660945432) (lf 3154468875) (lf 3154468875)) (node (lf 7449698319) (lf 91269867372582) (lf 7449698319) (lf 7449698319)) (lf 13651122103080490516530)) (node (node (lf 114908697059465) (lf 1008893184392585246) (lf 114908697059465) (lf 114908697059465)) (node (lf 11215908654132681342992) (lf 954862087652933662) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761367) (lf 738665108900970504) (lf 1761367) (lf 1761367)) (lf 3178761)) (node (node (lf 1253401) (lf 954868679756480547) (lf 1253401) (lf 1253401)) (node (lf 1548443) (lf 7896125293534955274286) (lf 1548443) (lf 1548443)) (node (lf 14832738461) (lf 6125057705276382412822) (lf 14832738461) (lf 14832738461)) (lf 3473723))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 7896161305839299887120) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564237449) (lf 882790749048438804) (lf 14564237449) (lf 14564237449)) (node (lf 16577781959) (lf 90166933192740) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479126669) (lf 878288799225069596) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416781) (lf 6420241642551826022428) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027432081) (lf 129752774836272) (lf 14027432081) (lf 14027432081)) (lf 16443416757)) (node (node (lf 7748434236364146507923) (lf 1008898681950724136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 8264916056523206393896) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976533143) (lf 81373390077966) (lf 122609976533143) (lf 122609976533143)) (lf 3195157)) (node (node (lf 84122774184073) (lf 1008918479804039244) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 8265060184905422045248) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018385) (lf 91270471270436) (lf 53332690018385) (lf 53332690018385)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 1279038238836817932) (lf 7526974222785304559632) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 70922862534705) (lf 1098963530357309448) (lf 70922862534705) (lf 70922862534705)) (node (lf 548899) (lf 15838576688) (lf 548899) (lf 548899))) (node (node (lf 9731907719) (lf 774708755769425936) (lf 9731907719) (lf 9731907719)) (node (lf 57727112241189) (lf 6346436649659320827928) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 11007123492) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693613) (lf 891813885987192880) (lf 7315693613) (lf 7315693613))) (node (node (lf 96216999387275) (lf 963856087936163868) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049777679) (lf 7896071240443822080028) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972369477) (lf 1098987171132375110) (lf 48933972369477) (lf 48933972369477)) (lf 135256306548920)) (node (node (lf 117108525670533) (lf 878307492130979886) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512781245633052694) (lf 810743601981407276) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1777879) (lf 82473304375316) (lf 1777879) (lf 1777879)) (lf 3260709))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 105014031999119) (lf 7527028265980833103888) (lf 105014031999119) (lf 105014031999119)) (node (lf 1614019) (lf 1062934733606715404) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 135253084520516) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033271307) (lf 963849490866397200) (lf 5033271307) (lf 5033271307)) (node (lf 101716168335525) (lf 7527055291976643887128) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898132620) (lf 1048603) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1958063)) (node (node (lf 44531361898505) (lf 107214464598046) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071961176664227982) (lf 7527046288075924013086) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510599237781) (lf 82472499068936) (lf 121510599237781) (lf 121510599237781)) (lf 3187075)) (node (node (lf 118207768879251) (lf 116560312827971) (lf 118207768879251) (lf 118207768879251)) (node (lf 864792845361676440) (lf 8265060173910305767468) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827027) (lf 7969930269934786052116) (lf 1827027) (lf 1827027)) (lf 3506479))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 864790094165835792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 972862741193359374) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 15972958318) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 864780748853870616) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452171) (lf 7896161310237346398232) (lf 11745452171) (lf 11745452171)) (node (lf 12322848423588385046542) (lf 972868784883023899) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16577880275)) (node (node (lf 936828446616682632) (lf 783718705078321192) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 942131) (lf 7822284265248361283614) (lf 942131) (lf 942131)) (node (lf 48934106488855) (lf 1062924286098276360) (lf 48934106488855) (lf 48934106488855)) (lf 3326217)) (node (node (lf 31337759301641) (lf 963875879145463872) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 8265105211006091182126) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 747680004737122326) (lf 794719) (lf 794719)) (lf 3408193))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 6198808653873847435288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114362498449544) (lf 1071941933398343700) (lf 114362498449544) (lf 114362498449544)) (node (lf 1621353597059760168) (lf 90168543805476) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 112711552835717) (lf 774708756574732316) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 7822194192156302082076) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101206673) (lf 882806692436803640) (lf 15101206673) (lf 15101206673)) (lf 7986798679)) (node (node (lf 46730922074117) (lf 98967590559788) (lf 46730922074117) (lf 46730922074117)) (node (lf 9002857885867424759956) (lf 7895990182247599030312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 7969669057857863204878) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3424537)) (node (node (lf 119309428007063) (lf 1008923970718318659) (lf 119309428007063) (lf 119309428007063)) (node (lf 12684992669) (lf 7896161338824648720460) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457315920) (lf 114360215797796) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490125))))) (node (node (node (node (node (lf 548869) (lf 3490127) (lf 548869) (lf 548869)) (node (lf 972878684850667656) (lf 810731505474273296) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592287) (lf 698139315229851656) (lf 4362592287) (lf 4362592287)) (node (lf 123709890961617) (lf 101166210285606) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 96218610196615) (lf 7526974227183351070744) (lf 96218610196615) (lf 96218610196615)) (node (lf 630859) (lf 747682760361295894) (lf 630859) (lf 630859)) (node (lf 1925227) (lf 1071946878650482724) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980976582794) (lf 98966986522652) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 846771849111306380) (lf 7527055294175667142684) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7718215763) (lf 891820488761327684) (lf 7718215763) (lf 7718215763)) (lf 2023639)) (node (node (lf 86321931657363) (lf 878307491996762156) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825623063) (lf 963869287578779688) (lf 3825623063) (lf 3825623063)) (node (lf 53332287348821) (lf 107761669537806) (lf 53332287348821) (lf 53332287348821)) (lf 3490077))) (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 990878240020267148) (lf 6420178585559972954128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705568816) (lf 9395462156) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1876163) (lf 107764488110136) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454789) (lf 98966986424336) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999399) (lf 7895963151853741735960) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713566560397) (lf 13154607172) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 108858631045168) (lf 15906676941) (lf 15906676941))) (node (node (lf 6420178585566483398790) (lf 756694358199435294) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122137102) (lf 8265096193911231774748) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327403610181) (lf 1071975468972752984) (lf 64327403610181) (lf 64327403610181)) (lf 208915800162364)) (node (node (lf 7822230218758660702340) (lf 1008901984982138926) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825541145) (lf 864790096044884012) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 101165002326036) (lf 14564368537) (lf 14564368537)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 7084324422609508073488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940565911115702338) (lf 698140415144149006) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7315693605) (lf 13959495760) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 734172511369134104) (lf 13624270987) (lf 13624270987)) (node (lf 101166412513444) (lf 918833290231250968) (lf 101166412513444) (lf 101166412513444)) (node (lf 5436432399) (lf 891802896575283236) (lf 5436432399) (lf 5436432399)) (lf 15973843152)) (node (node (lf 44533509398537) (lf 918821190502998046) (lf 44533509398537) (lf 44533509398537)) (node (lf 26941189333009) (lf 7084333437505344225310) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704470204565) (lf 9127198728) (lf 134704470204565) (lf 134704470204565)) (lf 3293443)) (node (node (lf 118208171532423) (lf 123157382692899) (lf 118208171532423) (lf 118208171532423)) (node (lf 516139) (lf 954862088726675502) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 114359276273686) (lf 1663131) (lf 1663131)) (lf 3309873))) (node (node (node (lf 4764803079) (lf 3228021) (lf 4764803079) (lf 4764803079)) (node (lf 125905692598437) (lf 7527136352371890192400) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564253893) (lf 1107970730014720014) (lf 14564253893) (lf 14564253893)) (node (lf 7449927751) (lf 7305658340891777351716) (lf 7449927751) (lf 7449927751))) (node (node (lf 112709673787531) (lf 954846689523949592) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941055131661) (lf 7084261378811794538524) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223437) (lf 1098969578946330662) (lf 6510223437) (lf 6510223437)) (lf 7852564565)) (node (node (lf 1543675923) (lf 878307491728326696) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 8265060166213724373022) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 9395634188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162383)) (node (node (lf 48932092846101) (lf 1008913531800387648) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575917) (lf 954875283268862028) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 82470351798294) (lf 15101321431) (lf 15101321431)) (lf 3195205)))) (node (node (node (node (lf 548875) (lf 3391829) (lf 548875) (lf 548875)) (node (lf 253979) (lf 8264825971336519286800) (lf 253979) (lf 253979)) (node (lf 12953575599) (lf 85221278351368) (lf 12953575599) (lf 12953575599)) (node (lf 123709958062288) (lf 11141120038) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 79790579942186610048679940) (lf 702640711203520528) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 6420178589958019465240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 891797948437413910) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 972868784883105830) (lf 16040943819) (lf 16040943819))) (node (node (lf 25839664226315) (lf 864776894858919964) (lf 25839664226315) (lf 25839664226315)) (node (lf 8707709974640019669132) (lf 864790094971142172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 1071964473856475204) (lf 14430150867) (lf 14430150867)) (lf 16577896665)) (node (node (lf 117108525670547) (lf 1008900880973979692) (lf 117108525670547) (lf 117108525670547)) (node (lf 7986421783) (lf 7896071247040891846696) (lf 7986421783) (lf 7986421783)) (node (lf 1549291054346977364) (lf 129751902421006) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3440927))) (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (node (lf 1302559) (lf 7822131135164449013776) (lf 1302559) (lf 1302559)) (node (lf 12953567416) (lf 85221546786828) (lf 12953567416) (lf 12953567416)) (node (lf 1892515) (lf 12348883000) (lf 1892515) (lf 1892515))) (node (node (lf 11342520453) (lf 864770297789153296) (lf 11342520453) (lf 11342520453)) (node (lf 57727649128485) (lf 7084324427007554584600) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323533) (lf 14496235547) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1071965571556163654) (lf 1957999) (lf 1957999))) (node (node (lf 783713206245908614) (lf 774706001822973982) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 105015105872015) (lf 810740302506950686) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308436063486623812) (lf 135250333057128) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16510730430)) (node (node (lf 2080579607) (lf 105565196410944) (lf 2080579607) (lf 2080579607)) (node (lf 12953526453) (lf 1008905284121002028) (lf 12953526453) (lf 12953526453)) (node (lf 1777817) (lf 118757188632596) (lf 1777817) (lf 1777817)) (lf 3457325))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 8264916043329066860560) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 747682759824424974) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 14496563288) (lf 16443613413) (lf 16443613413))) (node (node (lf 42332338626571) (lf 878288798956634136) (lf 42332338626571) (lf 42332338626571)) (node (lf 101166412497032) (lf 7527136356769936703512) (lf 101166412497032) (lf 101166412497032)) (node (lf 7449747471) (lf 1071946881670430756) (lf 7449747471) (lf 7449747471)) (lf 7986913395)) (node (node (lf 10035389090457605750792) (lf 963857187447791646) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737416605713) (lf 8264925058224903012382) (lf 35737416605713) (lf 35737416605713)) (node (lf 9002984002601856041108) (lf 9127657480) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3482023)) (node (node (lf 963853893275631750) (lf 918839888039215168) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564861) (lf 7822284274044454305838) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 134150485868566) (lf 15101304989) (lf 15101304989)) (lf 3473719))) (node (node (node (lf 4764917767) (lf 3211639) (lf 4764917767) (lf 4764917767)) (node (lf 125906229502117) (lf 7822338300747308433424) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564253833) (lf 738675560972320788) (lf 14564253833) (lf 14564253833)) (node (lf 16577847527) (lf 882795691481890852) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743109) (lf 1008913529116033048) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538393350181) (lf 8264852999531353325596) (lf 33538393350181) (lf 33538393350181)) (node (lf 1513262256791060496) (lf 114359611818032) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 134706483601589)) (node (node (lf 14161191059) (lf 954870334661230632) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 810742502201327656) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 9396289548) (lf 119311441649815) (lf 119311441649815)) (lf 3490065)) (node (node (lf 10330573028832560988180) (lf 963882476215304259) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499757) (lf 1008923976355545174) (lf 499757) (lf 499757)) (node (lf 14967038111) (lf 828744803398647830) (lf 14967038111) (lf 14967038111)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 1269907) (lf 6420169578360718196752) (lf 1269907) (lf 1269907)) (node (lf 1564847) (lf 85221278810120) (lf 1564847) (lf 1564847)) (node (lf 843843) (lf 13959299120) (lf 843843) (lf 843843))) (node (node (lf 9740061028098951421956) (lf 878288798419763216) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 26940786663461) (lf 7822131139562495524888) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162629) (lf 1071941933532561430) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 8707691956389057855526) (lf 7315742797) (lf 7315742797))) (node (node (lf 3154370575) (lf 954848888547205148) (lf 3154370575) (lf 3154370575)) (node (lf 26941189316623) (lf 1008905283047260188) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 108862053875782) (lf 14430134419) (lf 14430134419)) (lf 16510779608)) (node (node (lf 99516071190661) (lf 107214464729134) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437260579666500304918) (lf 7896161319033439420456) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 14564384981) (lf 828740400520232974) (lf 14564384981) (lf 14564384981)) (lf 3178789))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 6420223621556246741008) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 936833944040112140) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 118760409858116) (lf 1990819) (lf 1990819))) (node (node (lf 11342651529) (lf 918841536031588368) (lf 11342651529) (lf 11342651529)) (node (lf 57728186064937) (lf 8264916047727113371672) (lf 57728186064937) (lf 57728186064937)) (node (lf 8707854109071898132676) (lf 15973179502) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040943791)) (node (node (lf 26939175854093) (lf 878297595452440606) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071961176664260774) (lf 6420241643651337650206) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530437) (lf 6789032397843495747592) (lf 119311307530437) (lf 119311307530437)) (lf 8657838145)) (node (node (lf 5838659603) (lf 112163273736268) (lf 5838659603) (lf 5838659603)) (node (lf 12953526441) (lf 8265006130714777223212) (lf 12953526441) (lf 12953526441)) (node (lf 1810643) (lf 135249863294996) (lf 1810643) (lf 1810643)) (lf 3408175))) (node (node (node (lf 11074183301) (lf 3244397) (lf 11074183301) (lf 11074183301)) (node (lf 1466531) (lf 7822203192758487072784) (lf 1466531) (lf 1466531)) (node (lf 14295801989) (lf 891797947900542990) (lf 14295801989) (lf 14295801989)) (node (lf 16443547813) (lf 134156257230956) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143965709) (lf 98966247333912) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745468587) (lf 7822338305145354944536) (lf 11745468587) (lf 11745468587)) (node (lf 7449862215) (lf 882796796832153638) (lf 7449862215) (lf 7449862215)) (lf 16577896691)) (node (node (lf 114908697043081) (lf 1008913529518686238) (lf 114908697043081) (lf 114908697043081)) (node (lf 11215908654132547092496) (lf 963869286907691038) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 48934106587207) (lf 747672308155727880) (lf 48934106587207) (lf 48934106587207)) (lf 3211529)) (node (node (lf 13745439023113) (lf 954868679756505152) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564851) (lf 8265060175009817395246) (lf 1564851) (lf 1564851)) (node (lf 1008927826794610844) (lf 738672805482364950) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3506491))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 8265096187314162008080) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14564335753) (lf 891797948303196180) (lf 14564335753) (lf 14564335753)) (node (lf 16577781927) (lf 1071946878650023972) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 756694358065217564) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403915789) (lf 810742501396021276) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206733) (lf 130852286480432) (lf 15101206733) (lf 15101206733)) (lf 1103514964915290292)) (node (node (lf 1220629) (lf 1008913530189774888) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 810743601712971816) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 82472901722126) (lf 135804116066455) (lf 135804116066455)) (lf 3277077)) (node (node (lf 101715094462613) (lf 963886874261880899) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559197) (lf 7896161332227578953792) (lf 12953559197) (lf 12953559197)) (node (lf 70925010329689) (lf 11006246948) (lf 70925010329689) (lf 70925010329689)) (lf 3375437)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 1279055281468424212) (lf 7895909104260166680592) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 11806208975238779568176) (lf 1107970729612066824) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 15972810800) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001325703) (lf 774698305241579536) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339370061863) (lf 810740302104297496) (lf 31339370061863) (lf 31339370061863)) (node (lf 12249124497688531386436) (lf 11141341222) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315497005) (lf 936849882931986480) (lf 7315497005) (lf 7315497005))) (node (node (lf 87420906365063) (lf 963877533110681628) (lf 87420906365063) (lf 87420906365063)) (node (lf 91276186993368266130636814) (lf 8265006121918684200988) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327403610195) (lf 108860241657883) (lf 64327403610195) (lf 64327403610195)) (lf 16510550200)) (node (node (lf 117110136348821) (lf 918829992434565166) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512784544570589206) (lf 7084333445201925619756) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 14564384921) (lf 6124994653782087483412) (lf 14564384921) (lf 14564384921)) (lf 3309861))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 855771350710796430) (lf 7895963147455695224848) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630403) (lf 1071941932861472780) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 13154385988) (lf 7047258181) (lf 7047258181))) (node (node (lf 80396297311661228071944203) (lf 963877532305375248) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 92919941079177) (lf 7822203197156533583896) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854107422429315212) (lf 1269888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040911023)) (node (node (lf 44533509398543) (lf 864777994168983582) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189365801) (lf 7822194193255813709854) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704738771141) (lf 675614714117668872) (lf 134704738771141) (lf 134704738771141)) (lf 3195139)) (node (node (lf 87421443301511) (lf 116561320247380) (lf 87421443301511) (lf 87421443301511)) (node (lf 499763) (lf 8265096202707324796972) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 91269531746326) (lf 1827019) (lf 1827019)) (lf 3522863))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 10773348921001831055364) (lf 918833289694380048) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12027736550504384708614) (lf 85221681463310) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 135256305746036) (lf 7449944167) (lf 7449944167))) (node (node (lf 80999653353768227677749252) (lf 864774695835664408) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15772016811) (lf 8265105198911463276568) (lf 15772016811) (lf 15772016811)) (node (lf 12322920488879407054862) (lf 972868789379727398) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16577880243)) (node (node (lf 114358941237388) (lf 878297596123529256) (lf 114358941237388) (lf 114358941237388)) (node (lf 12148170899) (lf 7896071241543333707806) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 7674674271766769500168) (lf 65426915254295) (lf 65426915254295)) (lf 3358987)) (node (node (lf 48929945346057) (lf 963877535526600768) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466523) (lf 918839889180065856) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 6789149499130388987926) (lf 6510338079) (lf 6510338079)) (lf 3440961))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 6346382606463792283672) (lf 1368103) (lf 1368103)) (node (lf 118760544960648) (lf 10066550806) (lf 118760544960648) (lf 118760544960648)) (node (lf 1621353597059760168) (lf 828752498369429540) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 112711552966797) (lf 878296495806578716) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 7895981168451274506268) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712273) (lf 891813891691561016) (lf 1712273) (lf 1712273)) (lf 1684411689229664342)) (node (node (lf 46731190509573) (lf 98967589773356) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002839869819446395028) (lf 8264925063722461151272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 90169483231246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375389)) (node (node (lf 828746454143238280) (lf 1008923977362178134) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864795044384964764) (lf 8265096220299510841420) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1585337444088922200) (lf 11006705700) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3539277))))) (node (node (node (node (node (lf 155655) (lf 3539279) (lf 155655) (lf 155655)) (node (lf 972878684850651272) (lf 7084234350616960499728) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516143) (lf 10402988040) (lf 516143) (lf 516143)) (node (lf 1013431976714764496) (lf 114360350015526) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13745036271623) (lf 3277185) (lf 13745036271623) (lf 13745036271623)) (node (lf 127005338443943) (lf 8264843990133075312664) (lf 127005338443943) (lf 127005338443943)) (node (lf 876619) (lf 82466593529878) (lf 876619) (lf 876619)) (node (lf 7449976939) (lf 9076870031144286797860) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980775231620) (lf 98966516031516) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763674276) (lf 7822203199355556839452) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5704933395) (lf 936856485035114564) (lf 5704933395) (lf 5704933395)) (lf 16577781975)) (node (node (lf 99516071190675) (lf 918828892922937388) (lf 99516071190675) (lf 99516071190675)) (node (lf 7986421811) (lf 1008905283852566568) (lf 7986421811) (lf 7986421811)) (node (lf 48934106603545) (lf 114358739402766) (lf 48934106603545) (lf 48934106603545)) (lf 3522845))) (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 990895282651873428) (lf 810734804009205776) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115624304824) (lf 10403020812) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876131) (lf 108863999754296) (lf 1876131) (lf 1876131))) (node (node (lf 9731907717) (lf 98965710725136) (lf 9731907717) (lf 9731907717)) (node (lf 57727112241161) (lf 8264898033328603856920) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510062301381) (lf 13288128539) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 7969885260326791331908) (lf 15906676909) (lf 15906676909))) (node (node (lf 711647915559436422) (lf 756691603313459230) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91277957943849737030778894) (lf 8265105201110486532124) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972254741) (lf 118755846455323) (lf 48933972254741) (lf 48933972254741)) (lf 208915800096828)) (node (node (lf 7822230220957683957892) (lf 1008901980485607470) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953443865) (lf 918833291573428268) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368537) (lf 107762072190996) (lf 14564368537) (lf 14564368537)) (lf 3326247))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 303139) (lf 7527046280379342618640) (lf 303139) (lf 303139)) (node (lf 11953868503918561476612) (lf 10403037198) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852564549) (lf 135253889826896) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 702645109250031640) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92919873962120) (lf 954862087250280472) (lf 92919873962120) (lf 92919873962120)) (node (lf 6376005703) (lf 972867689868099620) (lf 6376005703) (lf 6376005703)) (lf 15973843152)) (node (node (lf 10035244958226898321416) (lf 918841536971112478) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 35737416622097) (lf 7527055295275178770462) (lf 35737416622097) (lf 35737416622097)) (node (lf 9003002018649834406084) (lf 101164197019656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3318163)) (node (node (lf 711652314142883974) (lf 123157383241824) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 516123) (lf 963869287981432878) (lf 516123) (lf 516123)) (node (lf 999920077649821850) (lf 118757322850326) (lf 999920077649821850) (lf 999920077649821850)) (lf 3326257))) (node (node (node (lf 1543626759) (lf 3277173) (lf 1543626759) (lf 1543626759)) (node (lf 125906229469349) (lf 7822284257551779889168) (lf 125906229469349) (lf 125906229469349)) (node (lf 13356277897) (lf 698140415546802196) (lf 13356277897) (lf 13356277897)) (node (lf 7449927719) (lf 747687705076613156) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049483) (lf 963853888912908312) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926672416811) (lf 7526983236581629083676) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436448785) (lf 1107976778201088038) (lf 5436448785) (lf 5436448785)) (lf 1675403390463279188)) (node (node (lf 3422740499) (lf 918826693899681832) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740181) (lf 8265096195010743402526) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215052822) (lf 101164465455116) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3375377)) (node (node (lf 48932092846089) (lf 954875276826345539) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575901) (lf 963882482523619404) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 1062931982679670806) (lf 1843423) (lf 1843423)) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 221195) (lf 5829873768000938803216) (lf 221195) (lf 221195)) (node (lf 12953575583) (lf 828747552714588168) (lf 12953575583) (lf 12953575583)) (node (lf 123709823844560) (lf 12348489776) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 9740061023700435124228) (lf 878287698908119056) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1035920284480454790) (lf 810734804546076696) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1053954476615417994) (lf 936831191234076694) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 91266444820518) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603766799) (lf 878307490923020316) (lf 25840603766799) (lf 25840603766799)) (node (lf 1062952877763625100) (lf 918833290499686428) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309199059) (lf 107760730013723) (lf 16309199059) (lf 16309199059)) (lf 16577896633)) (node (node (lf 86321931657349) (lf 1008913530458210348) (lf 86321931657349) (lf 86321931657349)) (node (lf 3422871575) (lf 8265006128515753967656) (lf 3422871575) (lf 3422871575)) (node (lf 1549287205854937112) (lf 135249460641806) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3473695))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34636696838159) (lf 7895918111459421437968) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953551032) (lf 828747552983023628) (lf 12953551032) (lf 12953551032)) (node (lf 1925315) (lf 135252279214136) (lf 1925315) (lf 1925315))) (node (node (lf 92919001391241) (lf 878307490117713936) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833158153) (lf 7527046284777389129752) (lf 31338833158153) (lf 31338833158153)) (node (lf 121509793800333) (lf 14496784472) (lf 121509793800333) (lf 121509793800333)) (lf 7449960495)) (node (node (lf 783713206178758790) (lf 878296495940796446) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131404458746023) (lf 7084306415907579953182) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544182333624451366932) (lf 1071986464089030764) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16510599358)) (node (node (lf 47830836387863) (lf 107215270084672) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973658265) (lf 7527136367765052981292) (lf 101716973658265) (lf 101716973658265)) (node (lf 680011) (lf 9932963860) (lf 680011) (lf 680011)) (lf 3506477))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 1351843) (lf 810743600102359056) (lf 1351843) (lf 1351843)) (node (lf 14295867589) (lf 78068547018766) (lf 14295867589) (lf 14295867589)) (node (lf 15906676933) (lf 16375513192) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143932939) (lf 878296495538143256) (lf 42333143932939) (lf 42333143932939)) (node (lf 1400875) (lf 7822284261949826400280) (lf 1400875) (lf 1400875)) (node (lf 7449698375) (lf 1098968479434702884) (lf 7449698375) (lf 7449698375)) (lf 7852679251)) (node (node (lf 79724190736521) (lf 963877533244899358) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416572945) (lf 864790095105359902) (lf 35737416572945) (lf 35737416572945)) (node (lf 9003002017000365523092) (lf 135249057988616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3514795)) (node (node (lf 963857191877664902) (lf 918839882200670272) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1548467) (lf 7896071250339426730030) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 135249997512726) (lf 14832804045) (lf 14832804045)) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 125905692565637) (lf 7896125277042280857616) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564335813) (lf 747682760227078164) (lf 14564335813) (lf 14564335813)) (node (lf 16040911047) (lf 891802890870849572) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787525) (lf 734173611149213724) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055082509) (lf 810740302372732956) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206733) (lf 118757658394672) (lf 15101206733) (lf 15101206733)) (lf 16443547861)) (node (node (lf 12013723795) (lf 963877533915988008) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 7084324435803647606824) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 828739301008605196) (lf 135804250415255) (lf 135804250415255)) (lf 3522833)) (node (node (lf 10330573028832560988168) (lf 963882483530252364) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499741) (lf 7822338327135587500096) (lf 499741) (lf 499741)) (node (lf 1826975) (lf 7969930271034297679894) (lf 1826975) (lf 1826975)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 1269899) (lf 810733704497561616) (lf 1269899) (lf 1269899)) (node (lf 1564831) (lf 1062934733338279944) (lf 1564831) (lf 1564831)) (node (lf 876611) (lf 14496235568) (lf 876611) (lf 876611))) (node (node (lf 84122371432583) (lf 756694357259911184) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833174565) (lf 7895918115857467949080) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388872717) (lf 1098963531296833558) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 9002839861568947552294) (lf 7315742765) (lf 7315742765))) (node (node (lf 81604190059559036492267526) (lf 954870333855924252) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026184060967) (lf 7527136358968959959068) (lf 61026184060967) (lf 61026184060967)) (node (lf 8929188018558074372242) (lf 1062958374113345606) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16510779576)) (node (node (lf 117110136316053) (lf 864786796906020910) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544570687526) (lf 8265096200508301541416) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 14564384981) (lf 882783596853985294) (lf 14564384981) (lf 14564384981)) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 810740301567426576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 972862741059141644) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 129755526299716) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6198790635083801870468) (lf 954870333050617872) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128457) (lf 810743600639229976) (lf 57727649128457) (lf 57727649128457)) (node (lf 8117504253868195217548) (lf 16509747227) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1958119)) (node (node (lf 44531361898509) (lf 98966986539038) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071952929991475342) (lf 810742501530239006) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307530389) (lf 78074452492296) (lf 119311307530389) (lf 119311307530389)) (lf 211114890362944)) (node (node (lf 5838725143) (lf 116560312827939) (lf 5838725143) (lf 5838725143)) (node (lf 12953526425) (lf 7822338316140471222316) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 9933160468) (lf 1810635) (lf 1810635)) (lf 3440943))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 7895990169053459496976) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 936833944174329870) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 135255768875116) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217707533) (lf 98966986489880) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611234443) (lf 7896125281440327368728) (lf 11611234443) (lf 11611234443)) (node (lf 7449665551) (lf 891803996086911014) (lf 7449665551) (lf 7449665551)) (lf 16443662547)) (node (node (lf 79724123619464) (lf 774711505823563816) (lf 79724123619464) (lf 79724123619464)) (node (lf 1466419) (lf 1008905283181477918) (lf 1466419) (lf 1466419)) (node (lf 48934106587159) (lf 828737101985349640) (lf 48934106587159) (lf 48934106587159)) (lf 3227913)) (node (node (lf 31337759301653) (lf 954870336271843392) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564843) (lf 7896161322331974303790) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 7969732112650693017622) (lf 1826911) (lf 1826911)) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 8265105194513416765456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118761216065732) (lf 936833944576983060) (lf 118761216065732) (lf 118761216065732)) (node (lf 15503777959) (lf 1098968476816900132) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 756690503801831452) (lf 95118293049477) (lf 95118293049477)) (node (lf 90671650296583557193433100) (lf 7084324429206577840156) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027432081) (lf 134150821412912) (lf 14027432081) (lf 14027432081)) (lf 2023543)) (node (node (lf 15944596496403) (lf 783720904101576748) (lf 15944596496403) (lf 15944596496403)) (node (lf 6936804533563976614036) (lf 7084333443002902364200) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 6124994650483552600078) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293461)) (node (node (lf 119307280507029) (lf 1008922871206674499) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058221) (lf 8265096213702441074752) (lf 12685058221) (lf 12685058221)) (node (lf 70925010280529) (lf 101166076067876) (lf 70925010280529) (lf 70925010280529)) (lf 3391821)))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 1204359) (lf 1204359)) (node (lf 1279055281468424204) (lf 8264843985735028801552) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 96718788228421268288241712) (lf 698136016963354636) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892581) (lf 16375513136) (lf 1892581) (lf 1892581))) (node (node (lf 10268778631) (lf 878296495001272336) (lf 10268778631) (lf 10268778631)) (node (lf 26940786663433) (lf 7084306412609045069848) (lf 26940786663433) (lf 26940786663433)) (node (lf 12248998395249496195084) (lf 1269808) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13429720636300764741676) (lf 101162049536048) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 96217938927759) (lf 1008895937198424092) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 7822338307344378200092) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327135158341) (lf 114359612014672) (lf 64327135158341) (lf 64327135158341)) (lf 16376332472)) (node (node (lf 6641530511650192507012) (lf 918841538044854318) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 7527055302971760164908) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 675621311187435540) (lf 14564384921) (lf 14564384921)) (lf 3326245))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 999886538786652302) (lf 8264898028930557345808) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1663171) (lf 1098963530625744908) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 135253218738246) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 1008895936393117712) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335497) (lf 7895990173451506008088) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707854109071898083468) (lf 747687708499165220) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040960209)) (node (node (lf 26939175837705) (lf 864780749256523806) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416622125) (lf 7895981169550786134046) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307415701) (lf 7969669054559328321544) (lf 119311307415701) (lf 119311307415701)) (lf 3219847)) (node (node (lf 118208171548823) (lf 117659825102934) (lf 118208171548823) (lf 118208171548823)) (node (lf 499755) (lf 8265105209906579554348) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 10066722838) (lf 1826971) (lf 1826971)) (lf 3178801))) (node (node (node (lf 1006706695) (lf 3391859) (lf 1006706695) (lf 1006706695)) (node (lf 10773348923200854310916) (lf 954862086713409552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430036103) (lf 1062934733740933134) (lf 14430036103) (lf 14430036103)) (node (lf 7986815079) (lf 16375611508) (lf 7986815079) (lf 7986815079))) (node (node (lf 81000834017446539126980612) (lf 878307490654584856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 6346391615862070296604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322920488879407022094) (lf 91269867831334) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 1108019665060905138)) (node (node (lf 114358941237384) (lf 98967322124328) (lf 114358941237384) (lf 114358941237384)) (node (lf 16308936883) (lf 8265006123018195828766) (lf 16308936883) (lf 16308936883)) (node (lf 47834326425623) (lf 78074720927756) (lf 47834326425623) (lf 47834326425623)) (lf 3457291)) (node (node (lf 48932092846103) (lf 1008911876090232867) (lf 48932092846103) (lf 48932092846103)) (node (lf 1400987) (lf 954868686199095360) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 7969741119849947774998) (lf 778327) (lf 778327)) (lf 3506497))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 3154452519) (lf 6420169582758764707864) (lf 3154452519) (lf 3154452519)) (node (lf 118761216065672) (lf 10403102742) (lf 118761216065672) (lf 118761216065672)) (node (lf 1621353597059760168) (lf 8781478931584518651940) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 6346382602072256233604) (lf 783715955829489692) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304812884133) (lf 8264916049926136627228) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206673) (lf 936849887965347896) (lf 15101206673) (lf 15101206673)) (lf 2023667)) (node (node (lf 10182728842672787832836) (lf 107214464712748) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9002857884217955877012) (lf 864790095776448552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 91268994875406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3391773)) (node (node (lf 972861642219094152) (lf 5829855753602429288464) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564735) (lf 8265105231896812109908) (lf 1564735) (lf 1564735)) (node (lf 1585337444088922192) (lf 135250937036836) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p31488 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ae128828e812b21cc43540938126000404a4fdd886600e42254f4783ea3d1a7bec76d0f151f967be87e49fb700e42bf4fd9862a0a0a7ebc311025d3f56422867c9fa7105c7e8c5ef04811e9e33d87a69f9f20bc3d24fcd8cf220bc4264fcb9eda21127e4c317050515fe21986470a4a112a2bec57d0b7615fa7e3c50d0af53f1636a86530c6d213e293844a8cf71f5c427867a9f873eac032884d01221d6641787589f83011c0a78f9a9f7f005c00981c687031c140e5437d87020f3c1be4fbd8b9217943034f0981063c227ddc1bf0bda15ea7dcc1930ba2152a436c61d0dfa210443a886c9f6f0fa41f68ba4839f073c6d281e31c55073e0f081e71b59072e0e7801f03953ed6127805104e53ece20285dd1df53ec60b4819e9f5f13e42d4860c9f5b0094074883e8f5b21743d647b18fc61ec27d5c6610cfd3ea616883229f4f195c13d4fa5817e03fa121c3d3079a17a4121429188260a427d1c16903913e863fb887b10013e7e3eb884e84b7091c01e82f504b51e7e33f824705ea00f43cf4f9d817e04927cdc0bf02053b861098ee10b8d3e4e0c68f929f33094433a82909f2f103478e460f876a10b2306c60f0b6618323e5c8710f953e5621d865308b217442a28eb49f27174475a4f91860e0c3c16b8100845308441144f8f876a109a7c6c0bf02013e2e10b82110201143e28786de90c721d44314f89817e049a7c3c25305ae00ba7c2c40d084d219e21a806f08b91e6e3cd885b10cd3e0e12886710c6d3e063f087529eff023c3cbc7971efb21d43aa4f7b90921f0e43787c29ef319f41418f778fc221123dfc8730f7d3dd63f688730ea53dce00f8025024d203e438880e9ee3091c77f825e883f100c20f4f6f87ce1082224c43308913db643987ec9ed73dac7b68e09052a37f27b6c2ad054237ca7b5cdf51c320a6c7014f69848e096a7b3c4330c7a112236bc6d70b8d3d9631e867e9ec70b5406181249ec33d840a181351b0d3d866af813d1ad13d7e0b481a09ebb06fc2f68244821317bc20b8730820b041400a81089eb713ac0a54efb9df617f27acc5cf089e12da7abc20d081206b411a4f55841a102c08a82369ea713c43654f5188221bfc3974f4988063d227a7c3ed0d3a1c9a7a2c3e90bb23c6e2ff8efb8846387641c883b0fbd090610982408ef7104439847778aca08763a5878c8353082c2fe85290439068e0d18017035110be127804b0caa0dbc1608278885b10bc1e6842c8e7f1d5439ec0110e7e1cf23a3c68d091d021e040808688c31bfc39785bb0dbd0226438877a810f10f42ba867308c1002e20a8732800f019409f80071c25002631f825a800f04fc0308dbf000e04fc031805f00ba36047018e1d06623c4a003c13f0282385421e813f0112021c031806500ba380c128867708d2118470c8e170aa6118c32e8e1100123bec00580071bea126c2928da31c36387c02a865106ea09e47a28f1a8a871d1c3bb45398a72150c2e3481f8cba1a02005c00b0002207a7a6c5cf09753d2e379871a9e930fa4211482190e621123a1c7431042163a7a3c16903993d1633b843d027e022402f805d1b020cc42308e1d1c3211a42ba80091bea0aec38e4f438876093c02c802e9e8314642c74f3f9e7219fa79ec2d506091dce43a87729e7731842e34f399e6e211a223c82f0fd1001e29380070002111a79bc8750f2d3cd602a83750349002632e863d0012000477d867f01ae1e7e427825b0e931d243cf40c7842e031a40fc63d0cfe3bdc22544478b1e111c40f887501aa1dcc0c04f3390b62082790cef518a11e2679087889e63136c797c74d0f1d3cb614886711e5719d43994f298cea0a3a793c25105213c960b481c69e470fec11347ff8ffe3c8644288309e3f066c0c6802e9e3b0b5419c4f1b9c263c4c70142278ba2089a78cc5cf0a913c5e21e84609e2b10f433b84609e0308447804f1384a219dc1484f118fce1d8643787609df7197477d4f0f8b5a3aba786c8850ffd1dd642d877490ab21bc42a4f0b90ea1f92784c677051d3c1e00580010c861a7c224885510de1f9a782c831102b221440a48038eda20ca3a6c74d10051eae43d87aa9e0721e4419481d907620723a5c74b10313c062e983f504513bfe3f4882f0f393bf61f98eea888f002c00084470b1e1f9443a881e9d7b174c75e4efb8016000431e84491df319fc77bc7e510ea211a77ac213042e049a779c2d506693bc63c288809ddf03243498eea9d870eac7614eed84a609541f04eeb85aa0c2a774ced308413b9e3a6876b02951dfe3ed876d90f61dfa3a7c74f0ed93b961308ee387ee0c12770c17104813b7e21f84410b8d3b7628185649db703ec135830c9db30d9476bc2d507ee0f8276ac20b04393b4e43c87da9da30fe40c88eb4907f08a411283f903491f8643987a0825b043c6c0412b8256007409647518ea21f823dec7510f791cee39d883f0c391ee642e87b88f6722143d94ecf82d200ba766c21304853b2e286854a90f321ec43c4ec98fb23b1e44287888f2320ec3c84ec581920c2a1d4c3a91d870fc42134ec187ee0c1a75fc61d108a21cc41f4ebd842203f41fd82288f0b1d3c3c24ebb8416034c10f8eb982961dfc43d87689d6f176c2ff42278422064c1134eb58422089a759c20b07ce0872758c20d0bba101411a4eaf816a081a212c4010849) (ReplayFast.packedGroup 6 0xbbc7b4506980860972833c65504f1419679c8610a0c741044234f7b86a23dec30850618b6615ea82fc3f71dd5417607a84b8a0b706ec0b950598a4e112a82bc0450c7e3be42255055855a4142829c663207541463258f691dfe112a827cf3f0011413632b8278a0970f5c18550498cae09da3a1c06d0ab61d0c3f8500b82ca02e401d900aa08f01cc0fc80b6a01710d4805806ca08b012c13950438c7e3cfa820cf3704b940fe0c8903d87f2174c75a503b808a18fc33e88471e163cdc2248f6909220b847e0502b8c7e19fa80fc04504b93aee3318eba897f198c1538282897312e42db84be9f933cb47d1c02503993cb6335806f0fc23f3c1414f158d521b12788c3311d0b19c47934e8382d2407c7d1485b8662216a740cef7110914ee4238f0b09ce3d9a29bc53b0a6d01b60368fc89ceb0ad4552438b871635f2738c5fd0fa220ca737c2dd0c6d0e2e815838a9cd316b405b4df98a8a11621c5cdf9071601d478a4e65881e10aa1c5c38b1af936e63798546871740ac1c5458d8c8602e401f82f301be3c44224438b9bf60e2c73280771cd10e2e1c58e7108da3a021c5c38b1bf63a0403b84671cde160c6fe858d1b7139be2668e851e2e0a843378e74871721746fd8e6f00ee0e2a740cf2d1cdd39c67388e830d030a843404e6f9cde1a047404e87892a3d9a73fc76d1d6539ee1e882289cf318e433c4e7786e2151a736c7d50ef916463378f168717133478b86730cde3a1c1c58e7e8b1b198c3408e711cda3d941c9884b1cf23ccc3878e770a4a39ec2fb85910362163275dcebb110d36e63408e711b7239b2340c681110d36e63318f65201e21143f088871baa3d1c6dc50399e1640de4238610a06b105c819c5ef1d9939a62668f170cde39a2818c8451f5540be42686108d031f843404e85899a3c5c3378e84a05b18ec33f4885807e2212815c4cb1bf5191e323844aa05306c422e50258c7a20827fcc31505053f2e1fa8eb49cfb103c11e4e6b9f961842731c35d02e5217642e8e7d1cc60a847354fd98b9e20262a487e78b8212da341c8090fcd1a0642286118d0618443404fcd8bd208fa7e2c8450cf13ef624680c69e8b33142e34f2d9d0239941508e6e9def3bdc7b24ebb9eee3d92733cf650c7a010c4238f0b0895221e03483150cc60a0a442c4971ecd21ee38f86d50e3921ce070802e90df17a4766485f8b9a089242ec85d1ce60a74733485d854a0ad4730485b8ce20a323bac63d1f5500463ba8010908701fc812483f8e6a3d1241dc211107d20e61f58eba9043198c410482f8c723f32416c2511e5920ae02f8ff89053018c7ec47e388763f12004c247001108c61068230846f083411b4259848e096212fc24704bd0976123825c843f082c10f421b8416086a222c43308891136219844c8473083411c4235841a08d2119c20d0465117621a845c8507092414147938fc61e4a3c3c7e30f0d1dbe3f1876e8fa720ec3e94805907620e23fdc83b10091f5e41d87fa8f8f1f5c3e3475b8fae1d6a3a2c82f0e891fce41787f28ec720bc3b1474190ba1d023fcc85d0ff11dae42e876a8da721ec36947d190f61f423aec87b0eb91fde43d87f68fab22143ea40bd910a02f23e4c8850f91209642d8886901321bc404473990e61ce2369c85f0da51876421861c8b6320b42d84823905216c23eac8230b611f4e41585b08fa320942d843cb8faa0f2a3afc7d307951d763e883ca817b1d7405e47418ebe02f2008c74100211ce639c80108e8b1d1400847bf84221efa2c9c5931f790a4612882909f4f093c7d3425b8c8a096a7aec2131eb91d1e21f87469eab178c7aa4173842a05ca16fc25305bd0a36128828c85170944145448f887e123a111c21104450896108822484570844115427b849e09ea13cc24f04f109d6127827484ef093c13b428984a20a2222cc43b08b10d8e12a83628a2f110428b4273849e09ca11fc213047d09161098244847b084c11e502787de1c92789c0831e25409612881cb023e0a22811c59b08ed40860dc802ea03f0464017430f8c7a1fa47bc430986120f44187501d80ee3c5a80dc5b10796406c4154f798086213a410c2a11ef11fb633087ed10423eaa80dc83b0fa9406615f8075051f0944338828ea02f20cc2fd4fcd856a19f23f6c4350fda11742a981cc9ef3092418b8f788fd33f343f45015839a404e0128128a02318ec33c400b8bd6002a807c0431eca3bdc42748198b6220642b2500d816e0054094500b8e7a1fba804c2510cea0a2a7d6c5d31f593ca61288f28a00f20cc406c87b1019213e219863d109d40163bf841c9f9310d47e4500381023c52800c0831e29112e219844a9fff04cc0474ffd80fe3e627fdc03503c602427e4c55b08b921c61248fc8904f16c440cc81910e2209a7fcc6631fb13fde06085c69feb01f478b4ff38c7a3fc632e867c9fdf04fc0474fed8c763eaa33dc67b0eb53e7e7cf875a90eb3e0404645378a6e171a429c87510a51d9643987649fcb0bcc321849b1fc93fae3d083509fd3179c30547cf910a1f3c1e54fe7882210aa7ecc249053e3f62784c411075115461288f088a9b15342da85508f7f174411247a18f7e1e821b5c36b06ce0f827f2c6870d3d3f8e1b881a29fc318ac316802e9f9f0c4409444af9f9e1fca252c4af094a171a7efc6ff0c6d210643a88410c39)) (q (ReplayFast.packedGroup 6 0x3da47fc8794a173189413b90b91a513fe63f08ff905063f5c62f50b98526338421e8d1700de19ac21d8d0b007e0f7c104821107b218f485c84470fe6112c224888508ba124c28185df0fa2200426e810b062a0ccc48180db12f142e633590b8a373054c09251b38b8a08542dc821704a200bc21d843d0c4a12f48d98c3b1a16345c01f91b9199609dc14982bd182e34a409f91bd80ca19848ddc63d211146e621d8d0b007e0844177898911fa03548dbcd29113e10f468b82ad001225643ce80b30eb2305c8dac065011d46ce2dc85c5087612f421e91af05e219144c491b5186230cc02291b3187146d621d803d09363424178843d0876341432291b38cc246c6156904ea35f189421e843b042246bc179898911fa126c24c80d51a0e13f444f51af842a08446188c331852190c13b829305760af46178c01187200e403286610cfa211c4268f0b0eb2112c048851903a607840d08c20a33b30f4362919d235b30f461d863907a60f7c1858c2d042a0f6410b8c2b066a0c5c8d482f11852093c017843d186646ae0378820a353085410b897912ee00ba8cec215042e09448ce802ea34f0bc461451a584a2085410b91a505260adc600804b005e189413b51a5842e08547a18c310cba09448d0802f087a1894619827709ae0af433e8c1f1802213401c80650eb2023c8d1c1311de9468610b82151e8630c4018804b00aa30046108e670cfa14ac4268c3f0eb219548cf81e1185e0aec13a519f842e084c04983910262049c60f519d887a30cc26b8c1f233713f477a5199835e08ca13ac36f04e9465e14282871e2d465606d821e84d30b1c127802f04d218da8c9c6a10d4a18da86ac4e501b6087c86a911ea323193c3268546a31f1cd47748726a31b094c1288332a317174406285c6838b070c0e2802ea3130dd48b4518785b60ce28c2c43b087e12d28c1c5ed037e08fa8c0c74d103545fe2f681bf048145f68b788030bf945ee27485db22f345bc8bbc8030bfd1dbe3b7883ca2eb17042de857aa2e708dc8b8c7890bf945be1f580d3043d14c628185870a6145b60c8837ca2bf0f9419f915ea2d702bc0b051698caa09ea8b3c7050e39459620a833b8e0a17ac397433786760f5c19b516383261efa89ec3f92279438e8718f4ea2c30cf48afc2d105f1457610685e3090a1f5429084a2a2b7140c3ea51598d7645428abc1930a9145560e08204a2a71d442d85151882a1cc28a7c5cd1da145360798224a297195413b51498192088a8a3c1850a2a05ca8a2c3b7215d450e03d8288a283179c304513f81920bda89ec191044544ee32882768ef30c8c3bc84dca1e305d48785139881a3b0a89bc07f1e4944d68978322a2670eb421451318ca209d2897c7910f7544b613f831ca25713d42e58fe8a2531ecc1914f0181e63c02893c4e3223d449634e8728a24702bc890c3b90599447e24284a08e8b1d1430e511d8d4e1a8c31b511b8dc2409a880c3fb01e2088c0c2818f012e02bc7c3910081c703b407150eb8b5643aa88cc26106ed038e071802ea22f16f425d511589fe0582889ced30e4d444607a8160a21f065c2a5510d8f961e32885c6710515442635d8415066a01ec19c510387f6440a883c51102e5441614c8e8e90271e1c40951038b9a434a880c0f104460c2c182818f21f9437e2f190dea1ff0c1487ec65104f143ee1f786930e4d43e60c8837aa1ef09841bc50f587e61ef2879c50d0af143c6370837aa1df09fc1cb50ed81e2088a875c4ff0c1943a624284dca1cf01ec01750e5876e10b23e6c7b90f99438e44088050bf1438635480f50615437e08a82389e5f3cbc26e50dd86fe436e1ed8306a1b3067475a50d7875a10b23dec40d08551de63de880683d31de40f450d58ff21e0a869c0f104511de63b68778a1a3015413950cf8e9a136a835c5cd04513d6e06b810f068208dc7ad90698ed61e3a7bac0630cd602447ba845c9407192c835475f940604544ff4741809609da244c2a920d50e4602f813901190bb60f090690f2e024a171c247086a1d543a98f371eda3da422e82ed05c60e441c781b50ebe1cf424487409d9f01e476750cd828a024a865c66b05054326835813f1efd431e0b58362a18b09ec07e81a2a18701ec78845418a823cd2860c037027e3dfc85050bf8122001c04950bd8cc640aa85dc08f0eb221347d547e5806a3fec3f2884e8c8f14ac32350b9909a19f285bc063049200e439e848909ba42d63a6882290b701ec42d50b38cc619fa858c6631ec942be1fa8426a15b18fc01b9041a0821d52855c03520b1407e325901ea15301440ad50a782be041236cc6d906c5429602a865506ea09e22b9c5731e2d428e019909aa14318fc835509f8cae016422c474781821d1a84ed02f0125426e817808ea133198401b90978c7e4222347c68f05bd425601c8090a05f1d6481750938c7e197479f906aa12318fc7f8467b8cf63ffe019805f1ffd423e0b4836d0349423615d8550a11700cc32e8141211319ec04750878eb2213440f508583ce024a841c63d08961124281908189421fe4411507f85de0d42438c66710e141f61b68278a0f7199c41450798c961122839c667006604cc839507789161a42828c52720a141d63338063027641ce18d9071811e41be7c08282a0db19dc1464ef99df21122796c071029e02fc796506b807a) (ReplayFast.packedGroup 6 0x322a3abc217042a3d0c04787570f860d441798c310c86469461c492b862230f41798f7b1a55244e10b82151e86244c04987550eae3c2c3e1806506a20bcc6188c211866190c8558449186e11a48e3491380c2085c10a8f430426074c48981c70d0e308c64582f309363c1a489c06518f634640f0908d1a051f160188cf31852333409f83510f821f1442987591fca330c02b8c6d217e240e10a821303a6075418cc1c7190109a61348319193521562ee91728ccb3e7c04743198cca0c6415587a1855a305218cc7a104d232d4679825b0f321f0c18c8217042604bc62347a18cca03641348cb519e63004614864500620aac7b48f37108e3fc461c4665984e16e42e280d9009a12f41e983df061609a465a868719e6085c10986650f42191412d879910aa1f0c7f2869f238e0c648dc8c5286330c6409a83508f43013410b82131986126c5cf8b71063202940928c488ccb013414986651986126c5cf8317120632fa332c04d055a199424d8d088ccb191434380310d3e21643a4825e84d332d42dc85c5042e08547a184bd01b2015402583d307be0c2c33287a118623004610864304d230ac146865b18720adc8d04269853e09a23d0c21704260bcc3d0849b173e240c0978c0c920716fc1ec8f2b05191e861798c11027e1e8466a828d0cee341468480650c720adc8458a3309fa341a3d0c317053e2daa332c0550096085c10a8f4300620a4c33282f312063044639813f1226335418b866700c60d443d0828292270a4c10b82151e860aec67d8d0903c219744178f9f217d240e24d864311fb3f9442b84470891199614980550096085c10a8f4318623004610864304d230ac61c865d234109a610b8213062e199c03182830f463c2c8558c37025e307c26b84cd186611a461a40d987a60f7c18585c5042a16e410b826901b2093c12b8f43100e244c01784bd11fa199417991af235a30e2332c43d0b72171425e83df04220f6461d8d2f1a16345c332833519c20c5c4cf80db12051996332803f05260af460b8d29027e01948dd48fd99660f4c1ef830b0b72171410b821501b23d0c25e824f005e244c12b826907b246bc19a91b281b309a41e983df061608541ec821712563fe4679898718be0cd4128802f01b223f48ce8c3891fb10ec24d8ca481b333cc10888fd1876332c06a80d9236d317e6798215042e084c8d491a7236634bc6658317063200f46708c5f04a204940178131236d46ce8d48217042604bc10a8217181a0944017843b2385469e8d48217042630f418c812f183d33ce67991a718753fe6495826907a60f7c18585c5042a0f642dc8217097a10ec0178251066a262460691a919e63fe461d4cf385de0bcc6654c0d981a0c6418a8ce2981b17142df85b90b86313418b8f3a9313085c109812e925709a41e983df0616171410a83d90b72085c1098cf3185a33d4660898905ea12f421d802f04a20cd466991a9063604bc628426987a60f7c18585c5042a16e410b821304d233cc616891319820bd44c484bd087600bc128892b19a6303414991c104b633ac3ca866b00de1f841418311025e04546284c0d84a2334c4ab829b19e1262666082f5042a085c4c38499093633b4674843b005e09446698471181a0b1c14c8956922730b467983d307be0c2c2e28215042216e410b824f1e86201c01784bd19d20a4c21e849b0c8600fc67589891226034c45a844901661fac606875b23693fe66158c1f18520c5417891a8900f085410b8806925f30ac1508c3884d33fe41e983df061646cc10a821704d20bc41798c29049e3d0c017843d0c4a30cc13b8293125e30d42658c1f1dea41c6059847a925f0bcc21e8c33042e08541788c291e8630c42dc85c5097a30ac1ef83d9125e0ccc60f83150d3a267a497c06f0cd6054c600803911f7085c109812f1dea0c44098907087533e0404742699ff20f4c1ef830b2366171410a85b9042e09a425e88fb130e471c1d4815305264714403c277049e189401743a987a60f7c18591b31ff209a42dc85c5097a23ec4c391c709c6042c356821507b2085c109862d2396093c0178625125e256413d85e3090a0ea426e8985100e10143c98236a397085410b91cb005e0b1c4ac51cb858e255a8e4c4050841261e10a8217130e262401751c7a38e126424a8c30a38f30d424d8d068c5b054c31648fb87be08541ec821704260ccc8d491c3005e24ac47d8986a387084c4c4892f11f70454629849b183d18b610a8211042e23ec017898911fa2564059862d113d23ee10888fb130e471c4ab426987a60f7c18591b30b8a085410885b9042e10ec7a1802f11f6470c25d8987237e255c13491c78166226c316c4e701aa30d2134c9570c6218b431a8215042e09a28e2d1c5052a0aac60551c5997e0a7c60451c388e20b1c4ab91bfa37e0ab41508cbea37f332414a8cde82a7054c77a4ff987a60f7c18591b3042a085c61d8ce11ff200bc1278ccb05de0a544ab91bf1a16093c61d83d307be0c2c2e285b92386261c25d8471058d470e10888fb0c6218b431a8215042e035444d80b304d1470623382c6a37f0f4c1ef830b19c2093c665829518760bbc4ab821111f617142dc8443097a261c06a889b217302cc1634ff987a60f7c18591b319c230ec3568217042610ec21e8d0b1a2e00fc335806f2172332c177864b052a))) (q (q (ReplayFast.packedGroup 6 0x85410b8c8119223d0c4428c8a8f3300cc85f8fff011e074c03180610f3e32141a98c4486a300cc15b82ef214243043cc879d00be01843e1875906a242fc18881d30f3e262462248538f8a0adc61b885310ae30a401b88590eb2213415b861090b3467c04781d300c2216242bc2b710a610f410a8217049e19447a1802f186200c402a8c2110ae467c04681d310b31e7c61148578eaa1d64785884d0c8e3fcc7b28c3f187a197c3318689188230ac36a8f8290a7085410b8c3310a619840328f43186200e48dd47c5828a04fc61a4665980e327c3e28665027e309a332c0bb0d7e327c15b85c50b7e16e42e1866510a6215c7a290931a31215e01982b700ca1fa404790871999214e6148c330fd3019484c466581761afc64f82b7042a085c7a187e9186230f461980391fe6019433247e9842e08547a182b710a6343468c86610fd1214e10b82151e860adc32e8ca50fd300cc7b2884d0eb21f1e047806519511f1602d8469195d15ae2b58f1686330ab4850405b993e085410b805b063230046088f4318120ab48508f37108e085c10a8f4318120ab43084319993e0adc18c8c310c2204fc01982b7108e213479b8759214242fc0478cc303ce01940318cfb1a0a423466a4319993e0adc10a82171e860c64614863f006e418c30843198f8a085c10a8f43056e40bc0198215042642fc0e981dd06311f1615b90652141016e02d8c9e8cff019422e405b8cfe0adc817867f056e1f1481c82b7007218f42218f79089615fc28c8ca110ae04fc85f808f03a6016c031821119ca3f8c637405b90ae04fc0478065217e07740e98215042e09443f482bb10a631d402d87c690a70844109885290af08446108c3f06e2068c0e981f50122018461147e98422084c09f90bf011e074c0ee80650fd2214e89b81a306e2325a3f4c55118e919fe3e2863d1802303c01f867f05260ab41508c0918161fa47bc857f180a429460d47e99e52307432f87e88cff19fc32d865d0cbe198c60c8c1d18163ca479390c305760c446018c09026a0bbc7bd467f807e18f410a82110cfe403c4238c051e163cdc225857f1406146460d8c0906e201540d347c58c7a085410882b510a619fc8078847109a3c2c79b87590f8a3004602803f1406112c2bf8c090a32306c02a8375034d214e15a90370cc6198415a8215042e3c2c79b8f790c2221343ac87c51802304c6058c051406094460480550f8f10f401747c58072079c85f919e8f830a6c66047a3887610f423e47a1842a08442dc85c3034239dc0cf479f842a084c2b681c88ec718f431f8ce900b233023abc26b060919ee10a82171fc10e461c88cea8b1b33ac2648cec872333b42658c5081bb163412d40bb8176327a06ccf710891033e0a18497148d02ee05d8cb2811b01840ea808c817703641e983df061617142dc85c3019e037417980bb0722013402484bd0a92029c3ab892b0cf6341c8e38143148d19ee2358d090cf634123abc2f309362edc5238757026a050c621815318ed1d5e2938cae8cf7191415686610f3d0e460678c0681770f4c1ef830b01b202ec0678c0701ba013465285b90b8a013425e804905e6126c1c8847518ee050c0538a46872311d41c884bb814a291c0a18caa8723012c024839104222be45b891bf10b612ec5578179174e1bcc5db44bb81463d84523439187a60f741bf8ba681bb00c4600804d009601246188cf31852308461c82ad00121e742238e87109e30d423a8c36819f309c05d80d900620f4c1ef830b027e033c1c8806501ba05dc62e89890662337c14f866b11f505de0328639056e42ea06ec065086a04fc1798031017212ec33d8d0900b2015c6648c79048e0aac12d87950f321e7439c87610eb203740bb808c8cf704fc13444bb8c720adc330867a872300c41c8813f05e6345415b84bb0f461f041a88311131231544438e8519ad12ee31c85c5042a16fc2dc85c3042e3c2c79b825b1e8a3d0c682844d893611221c8c13f0b8a16e423184bd0722466c1798c53093613f45234391827e09a468482b7205e3ffa067c13f05e6021406c803107a60f7c18585c50b7212ec2268499238e347c02c82b71bf6091c85087950f321e743e1875906a20c444c4815b18ae017c0678390889b17142dc84bb027e0bcc04283d307be0c2c226458d8f3a1d6485f444d82c2291a067c0310422291c509889d0932471c06780570e7205dc63b4353842e084c198812e84d3126c2c640bb8eae02ec15b8cb081771d5c06c87c50176110c3d0892a81771f1460082f307a60f7c18580d907b209a419c8cb50062171410482110b72085c10984bd1822190c7f2849b10ae216457c8b3b0ec6111c3e3844d024e042c188813101be0d4c05d840507ce178c11b878b0eda1f442908ed48f8b0364053821704260f7c1ec8269024e0ce23abc3df07b209a419c831101b20f4c185821704261d5c48980310f8a214c600804d009630c46798c290c860d447b48b9f9e6e1f02429c2f306a21f044298f371fca096c495c92b00b20134604492b9822012c66147c58b8a16e461e8c1905e6013425e8d0d09362dc40528a468eaf09a418880d900621d5c67987c50c8a3da43cc87c306a20f7c1ec91a306711d5e1ef83d904d20cd419c80d907a60c2c10b82130eae244e09881268eaf0154188803112261d5c49549879f7e) (ReplayFast.packedGroup 6 0x16fc2dc860a89273e7c4174183862e3fac43840118022060a244c4930fa90f76382857682a707742ad8f74819f016c64f8c27026a04fc6238071180d016e067805b014e327c613813502a5033e02d80a708e2033c05980ad193e0f7c10a83d3042e0f74017824f060a267c44d43dd814e016c23880cf016a02cc1498c9f07be0f4c108888b111e309c244830507ba036c44f448987a60f64160842719420e8c45743dd99362844652415382a6311a067c0a700b6327c1ef83d3019e093c1288305237e255c1ee82ef02a6094461583d9231a307c18a895a87bb084447a824f1852036c069896709e6225a067c05b019e01240188cb1014e327c1ee8c27194a31ac18c879d088e213c23a8cae87bb012c64d40cf9962327c10b8215005e033c150867b10d63272067c0a7019e13f444c40cf814e016c1098929042223e4278896902a603540888c1e814f033c68f862d014e19c4435805b0c5a094460180cf1a0e18f461a85c50b7212dc64f83df042a0f4c10b8293057e0af467f8305181637ec2448f37108e0f74017843d0eea34421eec3d304220f7402480a506ee12ec57a80d51485033e02d862d04a2300c64f8215042e309c0678293057a280c45a8d0919922e7e24b8a11807e0bbc325892b9ed23bfc22448b58b8a16fc2dc85c3116a221474087eb0cc21d2418c8f44916b3414661866101b3410c18c40cf925618b405386ad00b60944601827d019e34142658bb6819f085c10a862d04a2033c0178c9f014e216c61381430b8a16e402d8c03096e125c0ae88b4819f24ac64f80cf0c5a17142dc805b04a2300c25b80a710b6309c0a183df07a6012c18280d9110a1fac3a483191892132c662492b993e033c31685c50b72016c1288c03096e309c0a183df042a0f4c10b843d005e012c18280d9110a1fac3a4831919350366025821118022842067c62d00b6094460180a710b6327c6138215042e342424b803f019e10f4017804b19920bbc32580d8819f317405dc4cb1a29029e02d862d04a2300c0538293057a02ec6148c39187a30c4022863f20c63fca05dcc9f00b618b41288c03014e0a4c15e892b173e02ec60c8c168177171464f805b0c5a16e41288c03096e029c1e983df057a0c14149892b173e02ec0678c20973f094410a8217140710f4056802e925730d46838d211a3e37ec501865d0c7a3cfa053ccab00b618b41288215042e029c025802f087a3012053cc9f00b618b460d85c50b72094460184b701760f7c1e983051842012461b906d062230740a180a71a12330c600892b173e0c6260ecc1d186130de2e285b9096e033a600cd09055a330a067cc0116e2029e05380ce96e32dc46824c21842a085c01786250c5e1aaa60dc2e1100e306c60548078096201a60dcc1b0aa2305a60ecc29187230f461082ad0cba399c293846d186d306e22d8c0118330bbc2648ccc981730d41778dfa980b32ac65484c9196928ee64d82a91941267e4cf8c268c5b18b402d8a3b08ce32a251dcc9f00b632ac60583d307be0c1431685c50b7212dc6028a3b184d305e2e285bf0b72170c61982ef1e89305662e831519bd304e65f83151891303e65f91bf110e3322601c215042e10ec026802e8c5b18b4655892f8996311a316c62d07a60f7c60583051956016c64f85c50b7224bc60784b7147746fc0a182111806284605680a7142228ec06d8a32980746fc0a18215042e300a607d1bf0286085410b804d180700bc64d82ef180602cc44d499f85de326a497cc2b185230e414a866b00de085c10990bd108a1f847eb82828c5b0f4c6058cab193e16fc1ec85b9087618b46188c2b185224bc037866b008a30e47b28847108a3c2c79b87e11ece0024141833f09ca10ac30589e48c5b267c1e983df18160c142e285b9087612dc00d8cab00b6327c10b8213237e049c3168c0f05de330a607c497016625a24cfc3df181617142dc843b096e32ac64f83d90666303c4cf91bf1826337c66a86611d01304e335831518a631741508e80933f267c24b8c118996314a607c4cb183d302e6558217042a3d0c2e285b9096e016c64f8c27042e0854127804b005e3d0c6528143092e22d40598969181332741508cb0980b10f46544c03842a085c4ab8959005d300661984c918792ede6868c5310b633525b8c4c91a192be60478f8110e124ae83f8cc290eb018c43a887080b7016c6584913806e00cc61448598556280a42bc0552311214e2a9867e8f8b22f42c288b68ccb036c520456b80be11a462d43518fc220aa02dcc9f180e0adc02d80bb042e084c33287c510a600cc1a8856b10ae198403287e91bf613242658ccd189223ec0978331197d215e15b85c50b7e16e42e18f452182424c031805f1a32335c7888c548f3334143f48cc28ad7085410b8f4308f50d4660380bb193e016c3328853042a085c1a8856b198e3d0c240456b856e4304849806300be349466e835318b50d4605d8c9f00b6301c33288530f8a0d4464d86650176327c603805b10a61e643e28351087a0adc10a8217049e3d0c01780550ad63434639881f0066211c4268f0b0eb242fc04681d30f3e215a2b5c43d00660adc2b58847109a3c2c3ac8859110a42fc04681d30f3e32422b5cff31eca196c32f856b1a611e663e282b7205e1e6242cc215042e093c7a1802f00aa31dc4428c7290af)) (q (ReplayFast.packedGroup 6 0x14c01781b500ba425a438c0a71966084410b8065011e1d543ac8f37109a28ec57c87751a1a21c4258800905c2041a57cc661014e014c7b28d0c9477029c65984d709923fcc3f48a0300a601443cc4a03913e084410b87e30202041c0a88913860237ea44fc4ad0962341a43ac251014e32cc10a8211042e00c401c803710e206d426b87e300f600bc21d87990602041c25684c91a0d06d62e282110b7e16e42e182171e8a06d468248718422085c68681b519991f8e108821718a606d4624439380620e4a0c1c1511de9054e08b83df07b20cd40a98ceb19ea135c0c18c50872700e401b8ce9198206d62588301020d060e109858d02a204aa0a9c153022e32d403180a71966084410b88711042060c3d2863d05c21d640478031020e12b42588b711a0d054e08b80a71966084410b8cd719c61fa465f830100a2041c25684c919b1045e053805b019e017408b87e300f601e41c9887502a630ac66b8c8519c600cc33084c9011e33643a987591eda2134036835108de33720a9c0a700b61f8c03d8393022e21d403c8153006630b46198c23122630f48d583890c7630bc3878c3e82a7198c02d807900ba033c053808f0ea61d643f0884d097e06d418b8ceb1912054c2c68cef08de3d9467441b580b601740538663019e023c3a98f6d0eaa0f7c1ec807b066a01e408580850412084c68c8c95140610d422e85df0abe06d4095816109c611bc85b8d0c90eb016c02e80cf19e230e466f8d2b00662be21c9ccb30d12016c3f1807900f6017406786bf072628ec44f8311014e033c02d805d022e1f8c03d807910ea302461c8c2b1226198425f86d50fc230fc422902c9813016c02e80cf014e00cc04787530fc2016c3f1807b00ba32c425f8c9c9477016c08b80210046021465986370c9e11ea1c9c66d014e244c019909b19be324c1c98d2c9227308c61583931881227e3f18cb30d7e0214109889e90eb34548518c328fc7045c3f18d1518aa029c6198fff0eb2213405386108fc71f8c65988750066307c26b84cb187a1afc61a487580b6017406780a7213520a633588288fc7317460c8cb286371afc659411780b60214053808300fa045c163831b02b612ea18dc05b0106045c03e805d014e32cc35f831b19be32fc66990c118550c6e02d805d063633d46958ccd218230f218dc91300b6017406783a90cce21c4141831b18a1045e02d807d010601740538cb3022e1afc23187e319ea334c628907318591f8e05387e318c23174626902518a51f8e51d87530eb21f844268351105641ec695435199be338c7f98cd4822f021402d808307b201f41ef8333019e056c3f1807d0102020c02e80a7022e30e46498c5d19be30546044117814e0174041808100fa045c1098c17181a289422f8a5706a231346228c61183e06bc019887486a328ec266875306a2338a08bcc57192230d466c8a3b006602e418a8116982f008465986890ca2008c337863700fa0204041805d014e305c6268c45183e198c019808f0eb221341c9867d18ca18ec36a8c62982f020c0538a3b0ea61f844438c9c94773ffc61347e380b601f404180810042029c6598cd318a233c46168c8919da198c01990751ffe33d43aa87590d1219bc785884d110a0e4c6748cf90fc640b467b462d99b20c5462b40a799660a4c053862d14760a7402d80830526029c51d829d00b618b403d8c17056e317468a8c1989ae132c69586bf1a3d305e053862d052628ec14e805b00f633ac62884d7099633d456dc6bf19d928ee51d8cf10566330251dc2b705563322053c0a7180d20be1d981ca853b014414e467b8c9e10ec66382510b8a08542df85b90b86085c02b8765005e3d1403f8661190207742ad806d0fe23ccc7a08459095211fa303c1f3016d0a76328830104ed029e14e8c9d00ea029c1498c9f00b6181c51d429d814e328414e8c9e814f0a4c0538adb105e02ac33d886a900f12b47c547c1829e016a3d0c211042e016c7c586a901fd029e05387a100ea01cc6428c890542324a3d0c0a7042a084c0e38c7e8c0f0c0440343918b52181a053c0a70177004c023805a814f305c60c8c170f420a4c05b80a7029e1f040d58293042a16fc2e1821704a23ca4017843d0b020e2c1c882ad0175306603a87c1a37e33c43e08cd2982f0a4c32882770602305a3d0c7a102aa305e02d8adb80ea20ba3d0c47103560a4c2df85b90b8602dc23a846b00ba01c403a85790f42152460b8c190ca209dc1808c1b1a1231e468a8adb1a45306e1248663054231446168cef19d6402c6384c198b8616e42a485bf035615e460c8c1b183a2b6c663829b1a45307668a829b1989306e661829b1a11306663c829b18d9305e2e185b90a9216fc0d5857919ba335c66a8c6f15b7156c29381d915b5302e0f18fc2981300cc7ff80b9022f045c3a94c0580a612ac7c54c0387be0f4c10882170202041402883068ecb085410b8251010600ba0d9c64b008a3dfc7b4411784921d943f08283022e18540d9873898030a643319096931301f44c446838d0611225dbc639054e19f2508d1bb1a0d280e68c8c9519c6054c692499f87de1c9a45acec90841227e0b0812a911f13f4095484f810641b205dcc5d0176347a417cc09193d18b63168cd3056e337a316c29f054e33c225dc0cf07a60f6425d8a3f197a10ac39a8a388977) (ReplayFast.packedGroup 6 0x1d4c3ac87e1109a12fc1a84183989a060c1a9c06310410bb60858ef5030604c40a8865d19b2018c5084209836a03b421e811701061d9402783930262327c09c82091dea310a104c353026210f43b28051010618f4053813903060bb432e8847109a399c79b87590a4e14f40488ef504110d4e21e876500a2013c04183530a7615ac676813918ad15ae09880a7196608442568469020a0b842b5805f02721f94677456b9892414462d453b98e204e46214393822e03b421e876500a2013c31e81b5014e32cc2c6839318ee3fcc35f8c7a8727029c076843d0eca045c02780510c7a163404181b5010a32cc10883930eaa3c2c79b87970a760d4c18d8dfb00120b84853453b81060f7c1ec853b06723c4a29dc10b05d90e4e21e8765009e014431e858d0106023c049805f03c608241a982ed9fe6060a104c05f0ad6315a0c1c5c50b7e16e42e18f3b030634820dac0ed022e029c10481b50026014c027805105da0e4c29d8353011a18f4308858d8026084c423884d1e6e1d64047809300c2074c29e8fbf18cd14f612e8902811b084c6618c730c7e343432e867d109a1d64049808d03a6261a29dc01300a60e4c02880a70a76330c629863f00be4104047453b80260e4c028804f09c610f404280a71966084429e8f670922057c08282e10b1a1d543ac8f37109a00247f98f6518da197c323853a8b1b023c02f8c468a7b084c3f5875b011e024c02f806103a63efc622453b999a334466786890daa19347c14393842604c40a2813b1f123142176c1b500260bb4098814502763c82176c117036a013c009820901da029c176808f0126018c03081d318de32143cf81e319b90bb608b81b500a2013c0298019041203b40538759109a0bb41c9806318010e4e3ac884d0eaa3c2c21e80a7196633541a88c6f0d1219bc3238f6519ca197c3268ce70daa18da176ccc3216232fa0dac20901da10f408b80a71966085410b8765036a1244258853b05da0e4c04787550ea63c2c3f087491ece330c66a824f105600bc03e87e28727085410b805d00c600bc1278cbe85db045c10481b50a7603b421e8765014e0e4c176453b9966084410b8131028a03fc2c68eff0e910e4e65984b10922029c3aa87591e1621347b390bd19a906d6076843d0eca082408b80a70422085c0838f8b05c204c40da80090f3a1d64176c08f00c632720dacf8b026232cc10b8211020e0c0421e8765014e330465f80630cc6023c3a987590fc2213441584bf1eca06d2104c0ed087a045c04280a71966084410b8031007200dc01a83930eca05140a984b1020e0b841808cbf0d023dec0dac7e3062226220a9ccc318e6194414e830104f60db416540ed822e02146598153041203b40188039006e00d40da82ed09c614ec2588ca48a77084410b81070602330c636864f08b214fc23f42ed810a029c6598211042e227c5018107060237ec6618c6d0c9e116423785450cf6333c6078f771fd903b60538cb30422085c07682ed0a7a04c4080880701fe1e5c17083010fd614ec6fd453d85da03b40538cb30a7a019404787551e161d8c3cbc4911ece227a3b1c0a700ca023c3aa8f371966084410b810705c20c0400486bf1bf514f60538cb30422085c68884ad100e05440838c5505c20c0402f8cc5011e1e5c00442ed81da029c0a282ed0eaa1f1a176c145014e32cc2e282110b7e16e42e182171e163cdc1768ca51ece124408382e1060200243b18f4485db05142718085014e32cc2e282110b7e16e42e182170c9e12c422c810708fe14f4170830100123d1466780650cc218ec84440ed9966029c0098053009e014407682ed092203bc3cc8f0b1ece341444f8cc3028a1fa2076c051009e004c05382e101da1e6479b800919351e663cc821504261d543f7808f012204e40e98ca90cc211742a98ef50392310c0ea8c448f33085c109806500c6017c66b8c5506620492176c051009e014c05382110426041409882ed0eaa023c049806500c2074c7df8c8c85db029c3cc8f0b014e18f43b18c75198a0bb43238f7919fa346c3898d128ec7029c8de4209814e32cc108821719d601941048393011e1d543ac8f0b1e6e21342c68749020e1d8c7d54749892212c47b38ce88b1b029c65982e10602002466043938422085c1c9420980ca32cc1088217026208240188039020212c467442098262029c6598211042e082408080ff092212c4170830119d23d9c66087eb0a771d2400442098262198406480a70412084402980510ec633a4660853b020a0b8400487950f3a3db4223845d089212142ef84e7210514ee0298ce90cc2029c65984ad19da14ec7b24153822e32cc0a9813110e233ac67a80650b1a00c443a458d99ea201c2c648758cc203240538cb304120844029805119d233042648ced095a041417080090f2a1e747b6844710e921c60988cb30b8a16fc2dc85c3027205144388a3b1e76348440380131de928ee33080a71966084451d889f1f160414018805300a20b84661863f209d28ee33080650192029c10480391fe6211c4228f0b1eda21d622e84d5099e420a438c0a71966084468c8d11095a201c60281050062014468282e1198a3fcc79c800882a7045c05382150426054c128887510e2346432e8a3b1fe621343ac808f0126017403081d3038e323251dc0a71966085410b8d050876)))) (q (q (q (ReplayFast.packedGroup 6 0x30dc3828c5d16ad0e5e5f18c41187e31145e489cb073216b438e86f70dfe1c145f68c51170e09fc1d0841d0fb21ecc3e4839705060f240db8c3716ad314605a86c3059a0b2c35982651f050e665e48be318822b2c635841d18a21f6437b87051d8e1ecc3e48bed0d0206c45ab8399079230da635cacb07462f8a616c5a31859319e2008ee898cb1d442104c63a04e05d4370854c98c31aec3624c5f8b4a455a62ec10f17da316e2f0823698af0fec07e830a98ab06b41184c47873e2f8c1f489c71396310462886ff0e06311c349911d23262eb45f487a701ae1f643ed8ec70f56314c8af8bc8986f30dc0844c538d7610543b1873116ae175c088823698a312fc6218bc91d8e0d1c626c7d90839311e5f18c41073e30fc20e87d91d8e1ecc3e48c430dee1c145f68c451792311c1dc8b8704fe0e5c14183c9036e0c7c5ab8c498d5a0422623cc451792310c37b8be3187e0e7c56581b107321b0c1e48c378d5a30da622c6bb0d85310e25f864717923d545ab4c41880610145e4876316ad30fe1a386c30d762f2261ec7ad22bd170e13085c306ed30ee3c9862c987310042104c3782260c8a61ac3f910e930ce0db85e1046930c62e084b4985f065c2a64c2d889e1532615c3db06192106371884098530e8c20e4c2781ae0be2611c7d70f5d308619187b30fb1307e60986c2983b1b843944c1b87f23ad260cc0b50785305e1fb826d182b0b541834c138d6a1ae431b4c1188163d6a607c2ab2191303602790c498131e7c8804bb78cc62eda603c211231530161f4918e98030fac86a40dd807a03725b8c2ad21812be6022905495b700547d647a18ba21e8233dc5d90cf506d604181b49477139488f4a118bc24662134c13504d1280e1fc90f8940300cc85f4989854a42c24c3c3f721ed24be15690928fd30acc3f4420f8086416205ec20f017924ae1f591948b8b169c2e2491387de087a481c04520f119be03790ca84eb195413a45738cde15ca47dc1f5226d227e1f69124910f0fec86948758ba24362438c2a1110d20ae1fa822686a719441a940a78ca6029a403c05920911fae02c8fa68fcb066c11547e387de1db443c8ed521e2409a3e3c1790f830fbc76a47a787ca0d3420e47a1833a1bcc2a545b986ba16e23cfc0f122791e6614386b91de51e5e07991628eef06b475847658bb217f23b1c6bb02111d6e3bb82348e9308dc834814c802302e401d80108d0317840d782348cf7161476e46478bde105c397462d890a16c22e2c5b30b761bcc88745c387b60f3c13083068b730cd419c80bf21cd16361fb90db06f115e61fb83b104c2436c87b456b8e0a1c6229ec5d3045114ee06a821e897f105435d872c8977178c397872b07fe1ab47978236895b1c0c7ef40a5882e17bc084872f0d6e3f7a04cc0f107f609841d88ee5059a0f6c04c80a506ee062c7c343c384c20b321d4c41704790e761e48401071610721cdc401067e0b4420e83cb07170e0c18e435380a20c0413d435185763ca218dc0390c7a3f0c330863d1f5600e442388451e163db422585870cfd0a0e1ce83c30735085e2f18f31046506d633b8f170bda054e1488240822f00dc31f8fc281db018c25f40bb9e6e407a053c0571bf1026e039816903e6073202dc7a7050500c60188c0701da016c03887c080b703b405d80a71966026c02d81b50176085410b80b3022e00bc21e831a822f0f64128918d12b632746238315193d03b665980bb0f4202ec0a980a7196616fc2e1807700ea028404f807100e615e41a880cf022e3e2c1a984b101da0e2a1a8c3d907be0ccc1098a351402288451e81af1912321418a8c4481db085c10880ff05c23e2c24880a701da0bb6325835082a70bb4236815286a7084410b830101fd03b60768d0486a3011449541538062054c60341838c9e014c25885a308b1054e1a880a7196611cc23a8353008e060c0a98d1519d6335c682814f1d7631521a9c0a700b6026c05084ba8307029c65983df07b2011c0a980b3029e026c1998183125e18b4676435199660bb403a847500b6011c0a987c1063732ac4978ca885db00c46034209908e3cdc0d941b582aa201a0d9c0450c963da20c1c215042e256c4ae802e82a7084410b80ff0d52040208bc131100e033a076cc111a0d02365028179142d00c66588117010a32cc108821701da10f40da808d006200e401b80350eca227c0a9810708c6244a046c1b501da045c65981830366023418d8cb3087a1d9402986bf1a0d023608b80ed036a060c0d9843d014e08243b28053009e0144674808d026204e477a8c528413045c07681b5030606cc0538215042e08247a184631bf634846768cd90c7e0d4a104ccd505da018c6748c530272023c6748c0d06a106ce659889f014e084410b801300ba020c03e81071f160ea4180813108c6330c856808e830706d40768117014e32cc1088217088608240c1801300ba01f41d484ad0d7e201c083813105c20c0404781b31982304c1a843a999da0ea466c4183841206d4659818306371afc66c80630a76029c331831b11f60ea662b8139075220aa29dcadb1965060e104863d088606d4076843d022e029c0c18cd319da018c29d804f18e21f942348cee8a7732cc25680a7042a084410b8807005e041c098824f05c206cc660418385da30340c1805f06a20e4e09c808e86a3) (ReplayFast.packedGroup 6 0x1a160958d8085bb092412c82dd072d106e13f8e0486e73bc481342dd98322e3c4f089e50b5a1c7c38e86f30de21bac3828703095a2fdc88e8bf905b21acc83b8503188a177c0848bf317a23204095828b16be09fc7aa8c4b1875092612c839705ba106c1b982488707457c164c7ad0f0509261f48c810492314c1c185ad0e3e1c743818685016a3abc10288571ffa0b22342c12b19920a2c6c98c4f1b320a946448b730f1e3b1c3c887b90fb20e6a1c1c12b1b05092664083e9183233342d6871d0e3e1bdc38287030dfe1b8437986f1051604ac6bf8d8b0492198c1528611191225cc4b8897517322e5c422878b070618dc28188790da61ca434286390e7533360958c811b05332e08583a8992f337489e43c9a1de0f2418e4c8589e23c521b9c4170bde0fa42d68caf02121c7c35986b7199a1b843788c8507ee0fe41b98c531962325c8b787871106227c39486931ea60b146654c9782121acc491891f0149321608486b70de21acc1098c9688370b7412c8cdf190204ac6c18d910836321266fc2dd18e1337676680bf18ed0c361fb86a704da0c3266cc5d50b8d335e0618c768faf0b443eb916e99ab062c0cc802e99871dfc2114c939d92108a621c3f914060644115837701f2452a5dec44f09712d06764823685bb096416e83968b8b1a7462142dd897e1c0c35d91510bae1d8c200800b082a1b2436184f10d26334c5a088771d8e324c1a68bbd0b5a171438f86f10d560b742508335016a465c23e909f05992d062eb840107d22d041a68bbd0b5a307438f4bbd99860e04386847508d211bc7078e1f1c3235146df8e131c2218ec15c803903b63f0a5a0cbbf17762d040db8485041a08d4394878b0dc21f4438f85030b462ef2669c4bf0e061aec3b1841505aa326c25091091f123b92416c82d00f640ca668cf490fb2333e7638f54999b430c416807f0489332e5ea8cc7172533261d08b7c998f09fc1d08e8899272efc6498b40998b114463645bf87b60f441ef85be99870e047078e171b7e077c660cadd036e2a6265fc3db07a20de2090c121005d32d60c3802e9967090477081cc8dbf0d7c36f4cb19316263c31b4caf86be1bac230400b8e0a002a652c35d005d157e1d0897489171bc438b43678b461c7a12cc39704b20d9c2af848a9863173c2278c310a8d122e2458bb517a20d046524cab84fe364a245cbd1176a0b441a086ad0226309c5af82130d6e1acc3d78bf309e2122c61fc6a50d95309e7aa840b2269122e5da8bd106820b442f784170c8e122c58e916f080e1f5e894877c8f5f0d0416883ed0d3a035c61387af0fae30fa63fc31d071e08c22afc6bb18fe31145da8bf301ae157c5fe4ca990fe1fe461f455f8d261aec271912722a204243fa87f90bae17ac5af8111090a3b1c78684db17f208342af823298ff13c43644367872e09641b38c7e90eb0fe443a8adb18ed24be2e9822a89170fe42e98eed1dbe18dc1af86db07c2122c2e3436786ce314c4974ca5821232121b3c367194313c45fec6bb0d911a2e0cb8c4686cf1aec20a9151097e16ec2d9836707620fa464f8415073e1c3c38187110802128434586ab0c9e464470f8e17083a38443ed85250eda2ff264fc34f069a2dca250c33509420ce2245c48b091a0b7a649c1b7046932467228dfb0536381a645c19106fd16fe7768e6f07c10d9e2df85b307f23ad41148367009e0f8416d810298ff0e5c6228c9298a70d1c1a68ba2925f0ecc64544a180f621aa1a8c2291d6a013c7cd425984b20d443548bf309ce12143498c7f02122d7c6298c9b17a23d543c587f7094212145af81110bc6139c7aa878f0e9a13746c08345171e09846be892f1b1531fe3548bf309ce121435686bb17a2044c63f8b5f1eaa178c7974c7f8d6e1aec34980310d4e1a8c1fb8c9686a309641a88bd1022631fc0958d81068a0ec45c74c7f86a231fa2afc55f104509666488258993b3d8c7ce8ee4992b05046b24c91992a1a4c1d883b30212314c6488c9b882a3c72629c12b082a0b5462991091f11325e2f784171d9a31dc7768029018618dc1af83e0992b1aec649c3b1076632466378c8a991b10ec21e8476991731c46424bfd964a14ec5fe4c2b98560dfa644cb7d1eaa2cca642c12b1b0232060898111169931fe1fb85ef082e31ee7668c77018602fc1854c79916a3d5a63bc2411d9a01e4094435187ee105435d82d51de64424183836506a23b5c2df873284b30ec46228c6f1c460ec46228c6f1c360ec46228c6f0e42096263acec9083931ce029845898e317bc20b864704823b3438280792029096662283b105c21b0c8858e191c06387c31c866306de19e47b58df5108e3cdc12c4c6f869e0d1c5be4c6d8902407423b4c6b9ab63a4462ec0750511314e16a83f700623b6418244b5889e12d2628c1110bc608da623c44f0b4a1532620c5ef082e1cca61bc19d04550e5e62383968f530d1c7a443998226139c0a6439797c60fa44e389cb072e1a4c6208bc9068e100c1cc8bad05a230dc3d48877184e2fa435086a5095a307438b439997c62f241a389c713961a8c3538399095a16b438e4c418d26271c4e58c4118a612fc3c586ff0e061fdc88e9193175a2fa4621c0d7187f139c88f439797c60fa46208c3f188a2f241cb8bad05a230dc3d48c271ea62fa2613c69d184d30de76387b31886)) (q (ReplayFast.packedGroup 6 0x4cc6c04c53802a314a82cc4111f89415600a8013024d34267a28d08a0a3012c05b436386c60f82827c16f209b1b741b1504987720812821c28918ba01fc0fe5041841608345764ed38ba6063c820441f9da6107a333c3fb0ccd1f962e883fb01ee1f92820c0f9044940e61f28baca06f0fa439347018e02144c2bb47078e021c1c88e4e6587ea399262bc6a918ad40ce30f86511dad325e64b8c50a04b0994184502184ca0b1280fc3b905950496013802102494076012801f02513f1e3828fc6a0170fcc80550158d260c22806c04f033d402e2088f8ea00b359c71481431c1d3ffe2938af89ff315342ea436186c20f827f9c025002e040260ec69318393e9e76a902702ea3e9a7f8c01308b102a613180a905993fae127825105893f9624284e709b93f8e09482449fc3011c0804fdf87e63e3a7e3c5971f8d3f5e2078fc587e610aa7e1c1af03d93e2e1628f8b05953ef60888a109f5b3b246194fa78dc23a427cec6930d853b7676e87808d1f10043d3432b86561a3a7c5c04b22d107c604281f09f031b8438b4f7f8dd2143a192c6930d950c8619283c506413de67b08308977b13c45de4f759e2a17047ac47198dc21c627b8c6ef0e3d3d963ed8c389ddf0fbc3b688791ddd3d8e024819e986710246194eef92263bbc3934f6180b241327adc3a117c53d1600b801f016d36563778636827704ec6a24c6f9ade31bc6ca4f4386720cd403d8f889e83007400981029e7f00a400d80fe897b173c25e85c10a9d3cee2d684809e73072c6e04ce999d22b4c1d28b8e9e570e946e042db85b603a47de4f21836206b45b44231a0d208c278cc5950a1a3c562278f189e230d2c5c74287850e0cda783c5ad08fd3bfe28685950b9e113c2a34ef5851e01fc1994ee788123142147c339051e0cca6a0cd4d1a860a6c6a04ee5882e3372629c01302511a3e061868e817b02f41d68c529dc30f942114edd811207b276cc6f30ba23b62629c42d01790be662982f917a134b62f085871a593b660ce8e909daf0b1416680751e4d0be61a3834117690b2616482f89d9701e40e34e918b2e3b2a742c071016d16be2ef8f0d102a13742d785649cef10447614e739da6108a737ced3204d1cfe39f809087171e2c3c7875d0f720e2a158c2b11d1d10a620884289ccf1adc3964ce58d663392730c3850f9d0a8e1518d471c0a0a9c7164e1f840e07f42cf81d09c0f139c0a54d598efe10823adc5030bc21d6a0a5c1130295354e6a98e73220a35626a9cd53054e0acc7304dfb88121d226fcc3e71aab05e476a4685821e1a12637c1331aad0d966378b8f068a2f4217dc3f706ca0bea6a9cd53053635526f4c459213e014c1824d0787ee09ac6834de7803600b40d04d938b7a039c0634d5b87de14ea698c5ad040d34be28987010dd61b7a696c5030eb502f609880bc9a57167c2be4d0b8192342a694cde90e42379a17dc2fb07c1349612080791d99348e1fb819901ee088a690c0b71a3e01241114d1f808e02da68dcf631f3a0c2a68cc3db0609204e0bc88129a2f3efc03980b69a2b14a400842a39a2a0a941518d4c9a2b382415c8d429027204c29841e987de07a476a4d1380e24032688c59f19d934360ba82029a171e144894d0980e60732683c0470609341688590090e59109e20784269a0701d44354cff859a0b1467ec0751f3133ee03a8e8499f314a439241f18b0607c267bc4131dad305e3538c1699eb03dc1824cf38b0e3b7261bc5d1186d33c624c872699df1cec7e24ceda0123c4c144807f0af933ae20083a3084133a61d183a1154d1e6e3cd86e6905b17bc20b882c99cf0fa43924ce58d4241da671c6f3032e0df2670c2610611337e2d6871e99a71bc4133837c999b0984664c6a90611029608486b3014932760888396992f3df429d4c898222357a640c3e70a7531fe20b85ef192d313e038807903fd312e3758a029887070422f857c93c31f647638c5093bf101462849878fb6108a4b9c255194924be16a84150d7612fc25086751de521d620090048f933bc448947458b66445a357c20d1d8e1ecc63f87ce8d3706f4810466781fa24ba2dcccc31da9130e20b810b2065106e378837c87931b844c3425784ae44fc11543979dce1e3a1b9c1b9220d0d6e764823486471f243d9827f07420f2216ec26105890a062cc850d1f7109662058236849308541ae8ed6828f0fbc1b98ed482471bc438d41218246048205ec249072e09640a382dd176a02f419186bb16be102456981ad02220a04118878b0eda1fdc8b785c5163a2fcc1fc85d309e208a47c4807d00f2370c6e284c91b950c8e5af8bd1021e04ac14040bd8ec62ed45e887af17e6105c2f7821313be278c05e887516390bde6ca91431d110b766698ad317a231c45af810f05020b741308c9d058a01d416642dd97a22e3c8a183a508350a065698b5f035a35d40e587050b361c720a3c24905ba09641cb8bb513c227940a38bd1082a1aec3b18b5f0222178c20482370f161db43fb916f0b8a2c745f983f90322174c11580f90502310c1ed85b8850313c405a8c61059612c4240847b0b3a465a0a3c9e313be1ebc5f980bd207e2c7205ec113080e0b441a083ed0416034c41c916f0efa1e0c3d987cf0ed61eb418e832306b20d6c0a382f905ee199c14086af09861a6c01b80bd0e891b4e087840b18b5) (ReplayFast.packedGroup 6 0x1f1c2d688e289db473465e84e309da461482e91d3106621e44cf843b0eda244c06486930972475e2d189e8a3a7160c8ea5185a39a138c2d091d113d141764fc89f30b9e4612276ccbd239a160c27183ef0432189421e802d003610ec28c85c91066474c2d691d5034227cc46188ed026235540bc87871106267c349905d09da011423d80b304ee36828eac5db0bf9474e2d491cca3a3172c8c248c3918602f44e551cf87de1db443c8cf11225318e3b6887918c61f028e6c4e3191932f624b84950f9117263b688790f8214ac8134547887611042e485470a9218163708175028d151e21d84410a8d180e65e86030c0a3b7a8c2c43f0876461425b8693239703243e4c7c9133d149e2928527028d471e21d8e3ca38b13c4646473b8c7a1cea187c65f061d470e0aa8d1e97072e0c5778179153940a67b69028a0fb0fd43de506f9c2e352c09c8d8890c3190c430455d9b8e37142fb8dd08ab315646e1855d1c7d15662ad85591b9d36ce8378da70a4a36ca837c5290a4e38e27eec4cb1b1d3e7e2a981311f913ba61f78ee9133d39e61538663028a3e7a341c6831e16211c73c460780e6181a77bc29f027e018c837919c9d7f3bdc2bf48658d2a3afa430c03f0899206627e80b68ec3077c3a1473b908e21144268f0b1eda1d6433080391fba470c33f84490a06177c242881881bf019401a81e10121005e00b80130399015602a907c801b2184432873b0ec2003406f51c380c2076c84a51c186ea0d4a847c055211d46fe31e8fdc9f3f19f47cf919ca37b05a40fb81cca377198c0318845109a3db43ac845d036242528dcc66320591a0e3208525092a1112276c4950c861a0c2764f6985e23da28dbc06905420c5402d51b5875a3e128d9c3f5044546be33882c68fcf173c3f3854e80b7198c02d4df39a820acc1538df2a35b05e476e8d54a35710142ee8f1aa353044427490a6a34f1f6c3ef876d10f220148d2c1a9204d468e20b8ec2a3431044397519f81e612e27f7c033053e3fba8cec063053e023a413c8270ad1219e335886691fb126c01f88fca337105c12051998b0a1d922a3c5c90a8d17062e085b70a8d465613f8e0ca323200c2fd5007a00e17ea8c7c1ad081243128c6c3b719bd462e3e08f7d0469462620a872c9d77168c23b4c5f8772337a16ec3b105b9316e2e88c5e822f0acc08b4adb85423aea2b9c21115b5109e2048c5a86e70fd4213418983120dca1efc0810ae50f4e1ef80310d260f4c18542e380de0b8a1cdc7bb07351fb603787eca0af198c82b4fc980f23f22741c0791d052c7e5908585163d455e1f3915686c308541b0517387da1c928b8c3eb043d45a67a78af699c70ecc67151579ab2087a8a8cf7d1d65416e0c3905aa297194c22c4ef19de23d3a89fc4050d013b161a18f488fc71f8c48983db1d893dbe2028f6e9a9335245125137821e096269bd0c90bfd34ce2c28b5a98e717743be876d1d8e20cc11b813d0bfd04ce0998d331a6e04fc6af46ed896231ca09dc13b0dda34dc0a28d86a26b1bc413686588a9717042db854aa24f0fac76a51258322081a012c025002e040a0b6c16d0341441e1279106a23f030c1f04c3787f230da88bcd451c320a9c701450f86be143a66accd51d69443e1f3821ea20f094c1834f779eee03b282dc51520b535766ae8acf0b122fd26aec58b0b0a2b42615c059185534d669a8d5702863572882c957069a258a4ffc9ff0b1628b285fc3f90332014c1114c95a17e3252880c5ad0766081a87cc3e9239143de2008efaa1e343c451141538cea3ff40a942c3849e0b0a878ca0f125628aa877c0d515bd439e86e88ab132e0d044c050dda1ba228419f889aa1bb0d341a3897681df03bc01750db8c4e18c435547418ca21d0282dc35d20b5436620284229a9330cc52b46ed827604e409e8d488a1f1bb42874cb5809e32d2161c2510585354e1a18d52a1ab0fdc86e4c738c9e31ca869c39f084134ce09c81351a65432e0db90c4a1931e2411a413b9b0204ec70a50c58bba45c411a50c181ae034c57350ab880a2d02615c3f700a6015c6154b6ba1562daa85fd0bf1ad204fc6a450bf828605146994c959c2a32546a250bb8c9e1aaa51cc341179d28ce5198a38a16f3b1c7ab508b87f20844652ceed194a0f825b7c5dd0bfd2dae59c8b45068228a251ccb6b211628e45b74b6b973a2ddc1a58a5094672dac5194e7387d239cc67350ada16e42b41a3834f165542de5128a2906862882856cb45068a2cba29ec0f30a7942ae8558b35068e288a855c33f069a2892853c5dd080a428e2ff8789046d4286150866ea1330e84595509788162152746ce8d0712378a51cc33d068228e2520ca4116560cfc5944a4186860d2459a4a358bba10148b94a33946629041a48a3496d70d341a3834f16d5424e2ec85609f4700747d14a33867e0d0c519508b868a0cf452250878ba2221a841cf7d186541fe00f8013034d36563748d948eff24ac3bf8ee0a0f709fc6ed431f867a0c7a122c2131e42091218fc2d1063d41e640391311f6a12e280ac3ef0eda21e448987270192405283bcfb521a2088a83ac3f51fcd413e2e882289eb7194413d4f21a09e0f82660cf21198133d67ad8b8699a70ec4669426384c633d2839c0f7031e088a836c41706760732834d01d2099419613f83210f9a0a0a099cd651a8a))) (q (q (ReplayFast.packedGroup 6 0x250c0938111088207246ba81af13b921960168023005217bc3b1841720da3f8a28fc0290a3d1f760898fe48c6722bc21683ad1151146e3c485fa887718cc21d851a8c6718cc3e2c4e30f031aa4365451b8c661e0421f890f1212104428d91328f031f1428d84e90f0222a23e2c4e9115d10ee21d87c508221f7443284e9111521962748ec311511f762d0841120ba23623e2c8df09d21684457443b8f8a10ec3ee84e910ca22ba3eec86509d23c2445447c5930a435c4bf443b8876259486b896088770fac271843d08760e943e281010bee11dc2cd85a313ba275c0d891ac8f8b0e941f5862b09c610ec20890d7020217dc19d8c6d1386168c0d891ad13791e0620891328c6718cc20884e520ba26d2319c4e513a118be7aa8485022a1394797455f8de6169c617451f8bde1f120f8c8c3131e1e044f283e912aa157c1e088ed03e202243ee862f083907c628f843d087613f423d81f108ed157e4c787810abe2792317c9750c5e18ac312863306920d0c658892f1351263e43288c28b030cec20b8441887a00b401184410bd61c140e3858092ab100c20289a90ec625524b7c33f12d30b4408a8c26887f10fc21d85d309ee03cc25b493b81e630da491c5ad19791e0686b89ca8dc71aec19c451f8a3e248c2e888c3087a10ec27e847b0f021b8a491c1751275147e49183c10a3e168c4b447ad8bc608342818c3b227d1b8e0ba89f913960fe44b689f312ea021431786250036306c11185b3019203c40a7898f04ee1aac37183ed12de1b8444f887710fe1eb43fc916122ba26a4293895492df25d4011837d06fe0eb41ea83db13ca0a3c1a489a904fe31aa4b6c5d301e608aa4b4c3c102ea10ec28f854d0de6272a49dcc1b1395226620b917e9113174c8a6486589fa1e021e0c5ad07811f163b18767882e31da372c3e919d51b8e34e898e8d33176c27290e28d2b0ec4130837c8a3f27e40bc88ec8a0b232448e81af11e5126e6a882991c190f767f28f0d0ef90f0665e849b1a6e18ac21e8023087611042828477238a138c87283c113a226bc6dc848507660f742ed89d70e3a277443585030dee16142fd8831102a1f5433d8cdb0712340228dc3f507e22422277c69d1801126e69b84ef09361cd4282c5a1118513be65e89611a6e272c39a84ef07d210f421d85a108ee22a4271834f0f5246ac4ca8763127513be24d8d3713961f7c402849b07ba13bc2ec89c289df47342ff449b87ba040469b843b0936248c48e85d909de1f6c3ef8879100a339c2fe86e10b0a30bc48b44ef8936040465e88f907d20e8461c449b87660f7401680230322080424d81d0893b175c2ee85d913f9126e1ee83b308821e8424e849b0dc2280c2778085003645b43128cbd04ee1e7c0c8866707aa0fe489e8eb5019216cc766810b0a36176c282451b87d220dc41e876b0ea230e41d08969113213ac0a44505887617f42ff8db30f8a13ac4f444ef8322440224ecd370862230a24dc3dd07d2339c4408883100a1d4461c83a1197a25bc8cc896c886302c489243c1a0e234dc4f28d69121e174c4e888af09d617444eb843b0bb612141e0851b044210c42fd8dad1c6a32b42778830886334dc21889e4878334dc4f28d69121e17444eb83c1086316141ee89dc878335a448785d10ba6274469b89e50bb612144eb88890bf620c441987f7101a21e428f843109361ca41e087d507ba140c4ee4431887a10c421d8ea9093a14b475386610d321a542828cee8a3f34dc4f28d69121e176c2fd88330fee20c42e989d1090a17444eb8889087a10c421d86e50dc6147c754849d1d4e198443286788a3f147c65687d48a3710ec612843d0a36021423e451b9ad2243c2e989d1090a34dc4f285db09d617444eb8dbb02921d9c3b4876b0faa1fdc41b849f0a3617ea6ddc5b30216044c088899b0a4e250a6b4c43d087611f423b91c5010a138c27e89d1115e03546ad87830ed60524089811113361d8c4a14d3789f21832631c6f50e3d18262e686088c8b19147b448b785e206ca301c5b31d6917260d681b1129d0f762f583dc8b4310f421d85ad016211f22a3c5dd081234da293c4131d9914862648e5889f73bc449544ed849609343ae447987e246d2080c4ed238e17242a3810113f2149c461852109f627e410c843d005a006c21d8479016223b40d081791b7514862a385c9020213b410c84fb0a4236ac2d68de68a4327e40bc85ad11d913ee2e4810118c513be29087d4820313b408086031c910406080843d087613ec23b410189de151c8e384ed0432006c01481011c9a149c4f488b701aa13e46b44547a3ae16842a351d78b92230c8e9c5a320e310f421d84fd08ed0f7621e844107b917262768eb720e2172421d88330eda21e4489899f01921a4c8e8c4f1097141c68e3907110661db443c89130936267a838c4ed1d6d27f621e844107ba253a2e4c4ed0b9217fc2eb90708b93471c21d88330b9227f44f45071887a110430085ff0b0617641ee89ee997b10f421d80b508f9318e27e88c293fb168c6314781887a10ec83844ef89de4742276c3ef239a13b465e85830b3616a42d685a313fa23b44fc85031aaa05e43c0880f0a5d32f68e68583197a473c8e94cbda39a160c65e91d39066475265ec4e308761db448980c910f2267c34984b9239a32f48eb5185882e41761f8842a997b) (ReplayFast.packedGroup 6 0x178c45a4d7d8e22191a6b4c4b50b46113c2e04d618b1617f26a8c4171dd9350e3ef88051269335646b8cd5137110ae208842a9a6f177489b48199f5e271a25ac4f1096910ae69b842b085a439434983b50d9600640108818885710ac6a1842c9a9b09fc6ee4d4387e20ed44af8251049e0a62199c11f066534de0188eed1a6e350612782511ed534de1f8891712bd34b627b8160922f0ed47f5463192f618c43138019005618d437a81a5137222244d884590d561a7448b8db0853337cc6a08e09053237f2681c3b91fd534061dc82c3815e0b0a677d0151ec933ae1a78feb12bd336e27c86c899ab05e44824cbd841a178c2429080996b0bbc4bd4cb18bd63f1a652c8d7074626aa64ec01900560954127837906ee1bcc0d04c99822604444984c93a1ba0c544cb412d868204b2646c6bb066931d66be82f51b191096855842498e71aec3994a2b89ca28aa635cedd0f8122d645a823498270af4681401d803a004c609477f88060cfc3bf4c37880a0d1c649913687bb0f7429d4c2f98a213a464e4c27835e16248624c258826047c11e47678bde1d9a60fc7350d3a280a35ec7030d7a46224f4c48509ce1dac3fc874d0292127c26d80850886116c23e45ab8b5627a2609c5e90d36047411f4c098f1224d200dc11900352e5628a81c30af52a9638587090c6d2a8e2c4876494070fa4889842293fb0ecc10049f98bce46824f9cec71d6127be2f5872a90df17a4437801b048127a62e6914093cb06bc69640ab8156027c01749dd817e013c00d49d7857242124e8cecd13970f3411449c38d121aaa1c9c05f072514e636b85390de926f62d4871480231f040088912936b140c2ec8562935f177486485fa935305447cd401b80363b3a4cdc01b19a925ce00d8972932b006c652498f8036422a4c3c01b1969261600d8d948d37006c34d470780361c1a090c01b024116fe00d85be814b006c05244ad803612b204cc01b013125fe00d911c92f3006c60949758036307a0e2c01b0389259600d919292c3006c78f40e38036038a4aec01b1811256600d8e8292ab006c7c3494f80363e0a31bc01b0c6d00be00d802e855f18fc157803720c642ca4a5c5eb0e0a1caa006c00d0dcd251e0a2909c8b2701240398169039a164c0d2465f8cbe403a4a1c66120551fa60a287e885e3190c02282f1236124d62748eb6925f10141f3821f0eda31cc4c3421b82f2086a077c3db07a20dda072c01b01ca03ba439c01b01d621ca494cdc11a8e07546d24923924624a45cb8589172924a62c585871731248e5518aa70b0a2a9248ecd5d17ee2fe42c38ad2922f38dc2958e54921f445c4878d4d053e3822487c2b70542350a484c191223123f62d98ed091f30d3477048f391864752476ce7f106523a608f84131e39238e2648e4691bf103477948bd81e20c1242ec4fd0d91126e0d685468563022c1a587488553126c700429790ba0a5c15482ad052a3a4a14bc8bd052e0ac21d5c3ab22d92366208872c919b39042648e5a9193190c47e48bd9d120a6c74f41f18b5634da00dc01b1f5e07c2451c0af203d225663a913e90cb168c38a42ed85e20bb2293c11f0a4d1dde3b691708b93100c211458187d60bcc10f4505872e08da147c3d5051d127608f9034887f0fa477d443d87ce46b21e0c1ad021e35d20e4c735235104061f391aa805b0fa48d5402988224512011c401107d006e1e08101003600b401180290b0221940e48127087e127421e8895119a141449a81130b430d1c6c04505897e1c441d185c91b8110f643280290046049c2c0802d039206dc21e8dc31aea135c08881151b961aec451449d820221940148023024e160401681c911d222f44a781110b9235d221fc01b0b0204044328c8d093a10fc2788776887f23344a785890e6a3932080c5a1005a008c2eb85a10b02474c2ed801b087e10f401680230392040448e8917119223cc2828503041a101446c86811b861e2c469c4c10fa1040600d8735020110fe2d0843e919f1fe441b443f8b0210fa2ebc5ef20da466a21fc43f0422006c01680230bae3b7c0e685d1119e466c2ed8947129e252c24287350a0623342c485c9193239c2467c5dd0eed175e2f785d7087e006c3bb8947129e233427285890e6a17ec461c83d0ea21b923bbc01b118613943bb8735214e17fc08581151066234c43c86bb19363d3c467477789ca006c39a85ff10623b1c3bb48d98b12146c89f48c3880a27bc4718589035e1cd486248a98e6a339a445c4150dc51ffe3ff85f88c57387421046258bb6110627285fe851b13f4058815e80370a3427e801a8877105c19d401b888210ec31586250046006c44583ad076a21ac13c8c9112c1222e21684418882250c20b85ef04820a3401680230b4241b2220cc8d045a11044ee85830bb610ec2fd87a3906218ce7638c328a3f146c7aa44418b3e1102146c62b004600a4319888b0a3e049c3d188a91252230c1468935115f0d140898caa9153008c01481270222008c46184111f8a3f9c6c083f5115e3cfc45448c38d7612fc7948336915f0d2c1a28978915322a44ac47a38a3e176c0148023024e222c3198943087625943d1899b0d7618ac011886b066d1e8e08883451eaa102c7638749106202143d185830bf522a647c895d01a6044c1a08d60911718cc307802d004600a449188df10ca)) (q (ReplayFast.packedGroup 6 0x1be1568319001219146b582e11cae12c47e0405f83aa01bc6ff8e51055a36d4020805f07262dc433587550eb235ac72b8f37109a193c258800905c2270c8488e588cd739440378dff055a36d402086450f3a1d641c9464b80263c9a037cdb500de00d40ea406f80de07566a784671c7e132c2388e4680df39446da8139012207840ea8e2f1b9e01bc70588710f4a1d648ce406f8576423403f886b1c7e19c40374091856e0244178ce3f08c60b8e4a38e46812304e40bb84d709960242037c4d71cb100f67108037806e353c01e8e3f00de119c71d406f85c601bc72342e385c6363c01b8d4f052a2e7c72890531ad50b8e56d8e5080df00dc6a7803d08d638fa01bce5100de38ec325803700c6198c17888211cf2024672b8e590d7e391a037c037007a38fc728863f08c639e4723403d80de394431f82e31a9e00dc73c803d0122391a171ce510cd6272c72380d91ca202466b5863f0cd601bc14a8cb7154a353c01b8af90fc220a40768d8f0622054405f812900f2373c81482e301212be631f8fd4954b18fc14a9031139b1f8479688711b1d272e33582950996363c728863f1f5603644228f2d1ad5271e32e8251028a1324844867d1c7e01844268dcf0eb227740498db503c6400c2b68e4a937f19843ba900f108a36d47b6860700da373a4dcc1e303ba36d44ee8dce936b13d430649b1847e08f42d989ca86df0dbc83349ab8a7e1bb206cc2ad01b1085610a80e307a512e67b084b8933b0f9c77d499b8dc221dc67349938de6337a4c5c3e7130247240ef81e522a23ac24c0c3e70fb21f6c763876d1d62076476a497b89ee467a191c407064520e62748838896b173c25a49778b0a26d249bc21319ed242e0318fee920b177460846078092181a47fc5ed1729236e20a8c72915707d484745bf87ae16fa171c29505c50e2e203838a8d5f101c35743bd9a4a32ca1cdc7df07350e761de839c86470d0c19148a187f2266a01ec03d181d1c8e2f58aa50e5d199e4188ec71f7918ae0c986668abf101447c437988220cea00dcfd1003640d218ac341072d0c0e67188070abd0bbe31585fc84ab333c41840fd81ea332200cc0190b3203f41f9910704a6093c182825501e2435c4c982510e46103c0928e0d062a364212ac25507e643941d68c9c84ab094c12783f3060a032488386930f92241207ec01904a6093c07e91071d820fec16140fd8b32006407e8255079a0ffc129824f060a0324349830304a6093c45e87c905dd09563498253049e095445e82ef0f92032418283f70585095634986a904aa1c8c1fd837884ab09541298031133a22841f083fb11fd0de620182ef0d263ba41cf83790585228645080d50f910c0e45588a107d20d3c393830312b522ae1a38343112e0fa439383039fd6220c1cf8c6481fb1a4c2cc8019126e032418180fd0f92242c07883c08e471a4c0188eec878322ac46d8997004200ac6a881c7024a0f0449f40fd8606032434987c901fa242c4e680f10e4622aa49bc01904a6093c49b47239952095412787230dc2322c4d540fd819203f43e4890a926f3b8c4d548bd87f622f200cc42b130200644ab83430b3225da00cc42b0032260246bc1b71ba1234646b88d0926306dc2c2875a826f1db4419893482030f9c20285dd0202108c09b8b408b33094412985988b730f9c2dc414b89d2052a48fc44f18d920e61a0811310712466882834f0696260246bc1ad1261229635f8336872f34dc087839685870b0c4d54599882a323225ec3ef0e6a0e8421042c385863ebc17789c70e6a0f9c20c8401097a0e7c65283a112be22947398423140616e437087db0fbe05d43b68879100a244c2cc88d7137d12f6200873507ce36b461c8ee922ae1b843ed869301921db47598175123226c422784bc92330f9c12784fb19de25ea46bc5d90bfe33c462389b08b333e9c2d985cf0b3226c449b849916dd16660df85990406153423390f29033019c68a42c392320bbc40c89b90586335446b8eb30eda1f6c37242c387ce100448f8eb30b721db43ed82c30841247e20083e7123e10842ed91a6923f247c49b840107ce09441cf83a112be229421187df100a39cc8cc8529137e167c0df8e8c914b33ac68088a4923f0f9c20285dd234e108421182c3873e33ac45282c30742257a48cc735103123be27c86ca86f30fdc1bc48c586fe1c4c1bb48b18e221c341be437984aa093c1bc860506ed0bce77482f322ad226e2f3915885df0bbc1f48faf123e1cd448f88c5004200ac44d88ef082e191c836833b12320e8c0d885891bda1c446f8489b918a101431ac3a31b19189e6a1842285df340c6a088f481ff093c7b5402787d2319c39240199a06006401382ef0c623fac07f83b1049e38047118cb51ad90bbe17783b11fd50bbe6ca8faf05de189c2e886311c463fac1cf8635113622fc2008c050d261a746b488b08c6b0d344c58d43187118c6128824f2171189e711897b069a18c445242ef8c4e18d437a85190032093c0138af91b76040c1774dbb8a320a4c2278251049e38047068e5320ae38f257cc251049e0b1c57c815501e6436c3654af98c4e18d437a8519049e0bbe3df85451c0235b47298e231c7a0bbc57c4db98bba3d5a6d8c33f083936b673784209aa3084c6a84d5987ce35646fc433384a2094c20983329b2b0f944bd4d8d835a) (q (ReplayFast.packedGroup 6 0x353c2388e4708e6392c02b8e3f0cc2002403684cb1b9e363c303814f00dd00f601a8dff0082353c2388e4708e6392c02b8e3f0cc2002402f88451eda01b42658dcf1b1e00f4705825113ba01be71080d91ad5017e14980351bfe18fc02b8fab1c7d00d60208d4f001200d472e8545014e215c1ba90a51d7a02d40d1403580ae38fc33080411a9e11cc72580351b9e01b43f9884d202100d60208d4f08e2391c02b8e3f00e600d470582bd10d619c429040358082353c004816903e6017c72e863b00e6015c71f87ed05260a9401a8e2e80bf151479a40578082119c6a740419ca2002402f8e0b00de38fc3308057014e3974041846f1c9601046ff82b3022e3fb40f381dd108a38bc6e78f6d00fe214c7a340418012015c041846f1c96017c705806f1c7e198432b804100aa427c03f8e2f0a321d846e7408380ae017c705806f010a0024723847f010614fc84f8dfe80af017c705806f1c7e015c72380831bfe010403d8fdc8107017c705806f1c7e1fa47104057801211bc25584a91c9635ac72b80571bfe0acc06e81d303ba05dc6e74057894e12ac2378451089e017c70580850012015c0208055003e01fc102883b0341017e0048663054e020c02f87550ea63cdc7b68091089e03b42378463095612a47258e3f1ad6395c036825b1b9e22ac6ff40ed8122113c02f87530fc203b41888083010a002402b81d51bfe0db43f58e211d7a444443881a720fe404c6c741d580be1d6442682a72179024602f8759109a0a9c00480a72372397202fc09100bd05de0b48057089e12ac253883b1ebd024604182a70012195c1b68e21121635ac048844f0956303472381d321990246127800901060db41a98e570c7238848db8d8f13ba373c5db88451eda0a9c331909f0a7e392c4dc806d05e1020e7108e2f0572021400480831ad6024470582cb0cc60abc4858dff0eb2429413b4091806601bc71f806516e237fc020807b00fe363c6e781db0121020e00481d502ee01be041806e83ab02147178e0b05960abc6ff824f214a397431d8389236e373c4ee8d8e82ef38fc71782b902ee010403d807f1b1e373c09c81db052207dc72541779c7e38bc12881d51cb20ae404282cd10b6363c09c84cb0522391c2378e4a8083388415b806f1c7e019433082510012195c02a8e2f008235ac019813f02ee023c72b8759109a40b472e80a70d52215a020ce3f0cc202140208dcf03b607dc725847f09561d8428c909e83ef0adc330800908de26ac7238e5709264332020c2b70012015c0b489dd005e363c09c82911c9614fc0fb8041213d0a4671f8661010a00242c181e708fe024c2558759014e09de426902d1cb9075615b8661001209dc72581e7103e21144268f6d0eb201b426b8a011b9e07546c740558576015213bc46f11c501be0378e2083ab27746b5406f88c6391c03784651c9619dc15b894704a2002402b81e703ba38bc6e7816911f600bc1488f270242461a037c06f01bf0adc710406f88c6391c2328e4b0cee00240378e2f1c42251c0ee8dcf11f60f7c14890c31d9901be2318e4708ca392c0f389471c41017e01e8dfe808315cc7af40358cae0152004ce211ca2017c6c780091bfe00d40208e3f00de154c2388e4703aa037c705885b0a41037e15080de83c310bc71741d585260af470580df9cd6219a037c03508e6010471f8035001237fc32b805900be363c728806f213e075414982c1057a38bc70583890c22373c06f884483ab394471f8e4b0cc236d40ea8dcf0ab201b40ec87f3109a404472e842f1c5e080473a41d584f209dc72880711972075482383f7049e1c6c3758369190a1aa44bc8d1b025208ec88f41d59c9602c40ea8e2f056a26d449141d5816210bc4218e0b054226f4491406f9ca200d42388e47008238fc725866100be363c0048dff0cae016428c806f058210bc13b8e5d05c218ec33c8847108a21244318f6d0f861b9c03686d10d9e373c82381f90262210c70582a1196e3dec1aa831108060fa462e8e0b0626131c260901a80df14647288e4b0cc238bc15a87610c22373c422806f01bf02cc15e80b51f92382a037cf4b04f1010623380359b6a353c01a804100de38fc2318d4f1c16018c72882b701bd01be6a780411c16018c72882b71b6a00d403780df9c8e051484d406f9ca20adc0378db5006a39442378c0b1c9501be728805f1b1e00246ff8db5006a0104705806f1cb218e435f8e5680df198c0318059062e208477b86391ad6395c25883011351010672882b71b6a00d40378e570c72037c72c865d008238fc0bb80650cfa05144268e470eb211bc7fd8e4a8083394406f8e590cba01bc72b8639056e00246ff8db508c619f4723884d0eb2010206fc06f1cae394415b80091bfe017c6c78db510b60aec71781e105e20adc330849301bd01be0048dff00be363c7288db500de396442d82bb1c5e078435f82b705c501be72882b7205e394415b80091bfe36d40208e4708c611bc71f8e4b00ca3fea020c2b7028a13240498e3f03c24234717400980be363c7288db5008200dc31f82ad1c1601bc6a786451cae193c0ea88471e6e0c640048d6b05c2014c25889a91386391c4e38e5883ab00dc7058e51055a0752322c0371c16394415680410c8a3cdc42381d5a05619748618e5880df3944156806f1e6e211c23389431c7d) (ReplayFast.packedGroup 6 0x39600c80e48253006445041258032261a090c0191309045e00c869a8207006438340ff80320482052c019014903b600c84ac81c700644bf40df803225e206ec01912e9036600c81c4817700644b2409380322582048c01901c5023e00c895880f7006431b402f803200ba02cc05906dd01be1118225079a01962d9824080bf178c204841d1d923d5a015c29b1bc9008627f815e8033094407f801900de00840158d030bad006603d806f011e18c400c85cd09f23fa200cc9170032017c0488599024a01944cb8735134901966c08065022a2242032c10f00c902462cc90e680bf006448b8253004200ac12783fb00be0194183859907fe3fac34981c7024a0f041cf809101260d1c64c88d11ae9024e60288be81230494010802b038e36fc6c0811511a1006604882e10032388a048c9170b3204941288e231c1a324c6c8408f885601bc7f583b10585020e059816080ff4054419407b9a0601be2158963011e01bc44b80831c4501be047842b12c601fc129824f0666256c201807b11ea22f44ab806f1dc21f6c43c8f4f12ce14f41fc895e80f710ac4b1807f0666256c201808f0856258c03f824f1f5e01ec4b8895700de3b846fa80550fb60bd43bb408f8856258c39a8faf12e1020e1a6801880ff24947d7897100fe10ac4b1407f841a0944127840507d21cd403d895700fe37d47018a0308460ba43ec87db0eba3b1c1c78eb080ff0cfc2cc895a80f70fa412782e10032280c21186930fb6441c80a83fb11e901be4ab896312320cfc44b833312b501b613f81ad1aed019649f873512a1018e1fc853c80c3036c1c1892a805b1cd4016405f84220fec776405b8bba30da02bc5e909ea0e4202ac735140501461328c14807b077c0ed8d4a8073442c804872a806f1b2434486ca806b09ac4b940098596012c162400382ca019c39c40019c42000c705805f0002353c0048e3b007200d442687590726363c03d803d1c8e11ec24081450cee00da01ec0031c16017c0008d4f001238ec01c8035109a1d641c98d8f00f639444238f0b1ece124479b8251197200f443088b71ad637fc05f81511f120144094841302423e34081832907f60f840b7816b0087180c120403d89c6000c705805f0002353c0048e3b007200d442687590726363c03d8e51108e3c2c7b391bf108a3db4128863d196e395c27e86bf1cb2197401e8e3f08d2392c7ed820f1cba36d43268043027e35ac7c489dd0369010e01a88471e16002471d8e510c7a083c6da805f0002353c01c884d0eb20e4c6c78f370006382c128809313ae26e47178d6b00aa21646ff403d8072019433f808f09aa133c281813f210100de04780611e2e15b46e7403580be18447284003801238ec02f8e510c7a42cc0008d4f001238ec01c8e510c7a39e472380031c7e11a472580371bfe093c031805f108a21343f0875910e242544858d8f137235aa001c0011a9e018c7288663001238ec01c805f196e116c18d847d0006211442691bb0e761f847b687591b9e38bc438867f011e07ec7cf8d8e8007394402f803c8003017c72880091c7638840018e0b006e37fc0008e4708d638fc01a8fed1312078472e40358002391c2358e3f1ca2000c70586631c42017c0048e3b108a010c4e6803f1ad500060008e571c42000c70580371bfe012c1278e510cc6017c0048e3b1d02015c56d8d6b1c7e363c0a780bf06a60c0403b8fc11f4a12cc45040019ca2000c70586631c42017c0048e3b0c7a19f48db8847108a363c785807110c235ac796814f017e38fc2358e471d0e00047e7805a8007388402f8e51001238ec03a80030cb6198471f846b1c8e00d472b849505da37fc15e886a806b394400186611c7e11ac723846d1c96197472c805f001238ec3448611108e3c2c79b88851ad600d46ff8045120606cc2bf849105c2397432686aa806b0af414e40038006017c0048e3b1ca218f433e8ef90922010c72384951d02395c6b5803508da38fc2658d8f20763f041808dfe806b002471d805f1ca2000c31e867d0086391c4238f0b1e6e392c75f8e5d006a09746ff4043801238ec728863d108e3c2c2258519108a3db402f847508d6392c71f8ebf041e01b472e8db51b9e07cc05d81691e6a37fa001c05f1ca2002471d803f008a35ac6ff82bd053a395c00184951c8e11d423581551c9626fc71f400380be002471d8e510c7a00fc6b580451bfe0af414e8e570cfa211c78580431b6a429472e80030866111429288411c961a1c23684751cb238fc723885b1fb9017e037805f1a9d01be06f8e5080bf394403f805f1cae01bc7058075010639641498e511972194402587411c4209e443582b50cee38bc71f82fb09ae31741968d8e80df01bc72840839c42394415b82a1056a353c70590191c5d017e1498e51001238ec71082b705420ab415a8d4f1c1637fc717805f1ad609a44648d8f10b6396202fc42f1cba01d472880091c76406472c865d010638fc235846d00be391a041ce510cba002471d84c91c8e11d48e18e4b03a607e429287431b9d01fe6ff82ad1c4101be1508e2080bf1a0c72540579ca2198c0048e3b0c7a3eac4228e81139a35aa020c1130cdd00f600490b11c7500d60048e3b0892083c24a84971b6a395c8e08d6a8013394402b8e3f006a37fc00487f3109a18fc3308678801300f401a8dff0082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xabe4f682af11750c66180873504b60c644a687630212268c356824e871f176c73843198e0a0e3c62086ad09d20c644188f0d07050e3e12d87350676252c20a86ad1266093e1a3824e870710d421b85db09b10d5638285eb11b6191c49943198e6a1802189c1bf0b3e06444fe42f19e9e0cfc20f42e38f263d5a15ac5150386062c73142a78d6e252a0c4cfaf12420624153873512190a9e032837912350626032891b03120de448641899f5e24840c488f104b717741aa418980ca246c21a8fd30c8e15bc2ba8eaa80cb01940c488f11f5e24842ec84351fa6191c0d58087194e0ab20c4c20d036e01947d789210bb20ab2032c25b070601941538029056a17640c488ad11661cd42728433086e17e4871883305c622720c4c5d9086610dc17889cf09d60c4c10681890bf2438c419898305c71fdc1fd9149093d06264a081890dee042435682e2862717640fc901685e3176421c84350e6a0c6c1788831102a424c1c68562856b3ebc18c42a5886610dc1529036854f00a40c88faf1392064c0c889b302ea10cc21c8435086e17641c782a713aa1cd418942a78bb210cc21c84350a5e202c40688151066424c37b81890bf213ac45341898e6a191c4a040658706096c032882b1e46089c8b183cf079a03ac070806f01923ebc2198439086e06244f88953131a08342f0869d0faa1fd42514189819210e421b85d9054e08341aa87d50fea0e42037c1890726045c11e406584b60e0c15a8065030a063c0ba8433087210dc037852f1016204440a87f9078e032407883c1128a0ca449643c181e203840648faf0726045c73e82a707220f044f843c783223ebc4e48191030a063c21a8977035624e41e2c393136101be4a48393206901967d7806f13e2254c1e280eb01c20f0403289e2878b3ebc89e89c887833ebc2198437019203ac07080f1022e2634612869d134e128c611915e80df0f042ec8439086a0a9c89e822307f60f1440b8563035601bc49c43c590f226cc4d6897d0e6a3d3a153c0c901d6038407882a7022e3f4a153c433086e250449689450e6a0a9a1e0c433087210d421b8fcb236616cc06480eb01c203c4032892d128a1a7425187f5102a424c37b91a080cb045c03243bf89ca17ea15ac5e105690e46219843713060ca44e7438384b63ebc2e983831e0203cc76888891da606140f089c9072224e20f0c229079a0e4c11e89d1037a078408b4393823a046401743918bb20e3e1aa89ac8707096c1c185d9071e0e4c1c843558e6a0d521c9c20d086e10e43e888330bf6138c0fb4391871e18ac41583830bb20e4c1ba8941125a0fa41c8437583260dd21c9c19311260dd61138ed306e90e3e1c7903f114d0e3e1c7903f13750e4621c84370e6a0d3473883c71df50e3e1c185d90ba63af481f838f086610e44d68fcb02ea14bc2749006871f10e421b8735063639c441e897d078e1d4447c42b5887210d415a4389869a10144f08ee087073ebc81f89c886eb458c1e780e90312045c01783cd0b4e313c11e436d882603fc11e43699da2272212dc25b118e3ebc47585d9087210d421b83690dee424c40b87d1041a232c1b687351cca23721b6c74b106a3ebc2fe88ea86d3154c1b681ab0396105c1b4436d9f5e23ac2ec8439086a0dd42b181b706d90dd621c8437102e1f44106836d9fa6232a1b4cfaf11d6176421c8435086e158c156881b041a1d3446585ef18823b34356810b09c10d5621c8437041a39c2199c7ff09b1096e0d8825a85e30fa421c843705de0f1c738425b84b61764219843505e20ab2194c69d09450c6e39a85fc84b7096c7d7892113ee3ebc61a89c883c316f40f043198602230218bc3f913910c067d780bd13910bc66568ca708ca328a032c40f00ca3f2a12dc25b06023ebc490825b11e2191c37b82f11f5e24844838735230a2432180c3011f5e254c2ec83170e6a41d44a04317886610e421a8437062739c46878d2708ca3472180c1090d5a191c37b8439086a10dc2ef856110361d3417dc4c309c10bd60438e4085e310e421a90931e0a1d92176c1ab1fa50a0e13f828285d71c4485742e985a21de2171c439086a10dc2ef84d923021582161c7d10f1630ca15cc40b04f109a621c8435086e04442f1826884ef09dc41142b79cda1f02156c439086a0ab215ac1b7186608742b142af8a7a0fe44e04279822a09e20a3c44f028e1b8461885c10d26472c7ac42ad83f2205c2b142a79e9e1a74152c87f0ff2128a14ec6e10e4e0a6e3498c3080af172c02b42918bd217343054279886a10dc2f18f31046d09de3a684d884b717841068439086e161c3e8825a84d7083421c84370b621e4c11a425b902e096a134d0cf1045097605983c284b710e421a81af0ac5094e2f690f284a30994166424f8226100c27485db1e3624d41df9129106108563709172841f0d141cc41fb84c233fa0fcc43708721f420fbc44f0b4a173c0c98c5b1012144407480ab0901051e2e78147204e05d44408d0b1011079e278848083c305a473d80c683b706140b441d5878a0bac1738cc3043d016e39a805a838f0fa420283a30d5e31320cfc02f033e0694073904e838b0fec11441b5988227bc0e541a78f3609720d0c14f1a3d006600c821482ef0064391401b8032006a0b7c01913b9007600c801c81570064055416b803221ba0b4c01910e5) (ReplayFast.packedGroup 6 0x3e21b84391f5e003c02c8953041a01944fd80c18bc20b0a032cfaf001e09dc02ccfaf001e248402c8065062e088a032c4171f5e003c490805913920fe40c58199045216cc76681890726230202ccfaf001e0304475800f1f5e01644fb80650b0e10ec4fd40c19f5e003c49080c104420da2060cfaf001e248407c89f10ba6030207cc00f1f5e248406480f9131a03c40c488c081f33ebc21984370d3a128c3fe87b1139246144f1915f01f1030660d89c880b33ebc0078921086610dc2e880590182254c7e589e30312230484382251112263406489f10d3a128c3fe87b1093a457c4d340f98ec6269a060c20d001e3ebc49085e3043a09a447580f922c603044604269801e3ebc21c820d0bc608744f882e30c59087602c800f1f5e24840c48889118106762798f748313003c18040f9841a3ebc4f884e704d103060648faf001e24842198439086e03cc078819d13e101667d7800f03122482007c06500b217d4060800f0b06087448d8585122a1cd448683b7231a1c7437780f9014a23c210ec00f00ca01642fb8705067617ac46d864707fe240413c88f081f310e421a86f7036e30cc10e856880b3003c07c84e512220304274888d01620a0402c891a8503003c03285830b0a24540c0c44f03cd016600780f9018213a444680b109ca244427180650b06079c382847f097e1c5438e8f130772016415488f681f3176c2ff88311e1a0e0c356800f01f2083408488f081f307e441940c1801e0194463858912360de4382890d0182191c47840e98dae01ea04ac0e901f200ba007c065001e02540c0825f84be162c2c4837913e9097e47283790b0a239a0c0c0950302237447283e90e6a161447387050876232c2ee838d000106062c5858913aa27d438280c10c8e2522060c735087210dc10685dd080a1f5413587d903be43e204ac583012a1cd42fb907511ba16244ed80c10bd625048ac82b9133102562198095014a114c71e4095986a02540cd820d0bba07e43c581811866239a0cdc8cb0b1225320c0c5891381025661a8cb10356176c49c826b07fe0cea037c5dd07d21cd420285ff084604f411b401b882e006a007c09500ca01bc61a819103360ca424881d3001e427c1d5837d13aa0e7c1f4873518721f7c4028624801f1864219800f000a184c6d38e390302150c43486e68337019404a806f227a032461a83f90652124421986e100a6328c0cd88a91cee27520cdc433087210dc43b887f0faa1fe42f9849e80df0ca4248843303361b84037802913aa1cd471e80a7078d01be2488433086e3c8c41591630192097c140887f0ff2128c24f869d09d601ba140c8a9113e260a12fc439086e08342ee88230fa61fe444088a90721066e19484910b0610e421b819b1e4620ac0c9916305021534064825f13b60e442ec87f50faa114c10680a51281097e39a82a50d3a25f20cdc491086610d401489d50e6a38f4720909f18be119c4b58551055102560328519012a097c0cd405380a63e5212fc439086e17ac44c80290e0a250410685dd0fa21e2c46d817f9eaa266204ac0650b0a0ca4248858308661cd404a819113821c1471e80a70e29025603283290e6a0fa42c285190922074c219800f000a10e412f887710fa203c1e08533012a05fa1e3c3df0ca60f1c22c86d500a6088c11283cd0b661cba1efc4331c79025630c84330c2a184c3b88773012a211c37e86790002393c36a8e3d078f194c22c90bf0de90f0621c8435086e1b842948db318d236a43ea85f308c636aa12fc5190922001430a86131e9e1c9437085291b66427c6d0825f1e6e211c33c8dae86530ca41e087350b0610e421b83c713ce0f7c4fa85d9083e21dc65d87d4883f1cd41f48433206e1c9434986e109e238f4360871508a2103e35980ec87bf1cd41f48583087210dc44c8949041a17743e887d50fb621dc38290f90e4a0e7c38c43c78b0a0f1c4f6903f13810f1e19483c10e6a226438280010bb60fa41c68945207e24e21c6c439086e083420287d504d61f641c684208783066c1bc89cf207e26b20cdc02903350ca6415832903ee273a194c22707c6064c2c18439086e1cd4194820d0bba101413587d503561f6486982008653176c39a81930a32160c1e383c1089e0ca21e0c13122c63c8c22783c0878f10cc21c8437194615343ea899a878310cc4a290351f36014c71e433389fa0582037cf23044e458c44e806f12590ca64f389451166089c8b1806f879e0f3407580e100dd07de27881f683c3222407985d31da606140f04253929a16144a4419b93b616144ea40c18bda30d428685d10422066c7488eb50a92089437783cd08aa14e412080c101b1066e2f6850d031a066c1948c0701b200bc22f8252865317b428685d1042208fc4e88ff701b10abe1fd90ec84b7230c2fe419d8faa26343fa8328831306744e44065831201947d7825b055e27ec1bc89e2855f0abc83a89da863310e421b820d0bba39c2157c439086a10dc2f5870506f245644a5864713321ab44a085db022a083485a84e084b73ebc18c825b13f610ec13bc953041a17ac7d78435086e45644a589a70d5a178c08a81f91002138212dc439086a10dc39a825b055e0ccc4a68fd30c8e042404386ad0bb6139468e8276866710d421b894b0d5a176c2728332855f096c157843b1126251419d83cd0a79)) (q (ReplayFast.packedGroup 6 0x28e215ccb1b00b62c22096c06d025a0ade05e8bec825b04b4156c40d0d7646247f3842d07a2442419a83b51e5104b683a812b20b201b4156905900da3f9c1f88bab025a2c2406984e90222357c6c384f102090ab65758b4b10722cfa152cc091a6d0a6e1a28caa8503348c89e80bf022d09e60fd871c84e30fdc378826d0d4e0c2486a91350d96013c2558f9080db3ebc036417f81761b2a0b3c1151ae901b653b81670e6a29a40369059149501b653b81670e6a29a40368a1d09de29bc0bf80a50d4a29843b18a57105a029420883f123460eb43788f8f141628f41d2827f1d2a1c8474b417f94ee059c39a8a6900da28742778a6f145e328452b840b02fd07e605d86c282ff28bc20881f9147a3e3c1f88a6080db10441fa80291cca3e3c5058a2f147a05fc52b812b022a072c682806c83f33d5408a82d1067a1e3c3dc912c82cf3ebc0b385db14ed059e0b38faf14ed059e13c8a6902ce28bc2f7841703f20a0452b827114960fec14d8a6f088220cc43c90370d2631ea14dc28114ae09c45258ebd03f10a060b38763145d09c61348a6f04f229a41f481f908060cfc02a8e731e363bec34986e109c6160c138427982ce28bc73281f884e330c4539858b14c240fc505422581be0ce20fcc167145e08941388a6903f209e414084e514dd0a060fc827114d21f1413cc403143a0fbc2ff8f1b068620cc51e901504c2298213bc6a91ea509c60fc81671fae28ba112c76314ad07e65258167145e0424323866d143a13ec53783eb0d761acc52b81f914d2100c19f8f491ce6015478d8efb234e1b8434984e30b0630c453941f9880e0b4450e84fb14de0fac50e80ed03f217fc2fe84e30b0633120fcc20b106220cc3e7876d10f20d5c3e0902714c205d437083ad07e20dea0bfc47914c1059e0fc8a770bce059c0bf8a69082227e4175860882cf28741f781671136295c205822514d209c43c58ec70eda21e43ec8913133e108c0648693068628f46708a6084e3226c7aa8a5684bf0b5420a86bb097e3bcc7a186dd0cea038c77541f983f2295c0b382d5082a1aec25f910919363bcc08586751e2e43d453488cd214d059e2f1825f14ee059c5348a4b1136094c52b42699e9e3c0c220425f84be295c0b38a69080a292c35d83e504d2280c8d5869304d7138c360426984be295c0b38a69080a292c35d83e5069228f41348f9d0e4d09a643b88811d8e201411b85ff021613342658337232e3ab212fc16714d2094c5254167a0ea059a0eac4e30dc20a6a0b3ca1d1496089453485e3000a10141f5820d1172094c52b889b14ee097c7708e7314063bec2dc87d90fb607544c08ec70eda1d7411b82351226059c40c425f880a094c52b83eb041a066c7638237046a042c44582cf0f9e0e141794253867e3342112ca6107e207e43de8a5683f308b418881a9822a04ac6c8419b8efa21dc2c0899e8313063478a417f880a0fa4530914f0c6a282a060c67304490166138841a801f1df44188877122633c42ff4005800a3f4c0c48646801b153422980a4800b00140078059041610e421b81a9129a17648a9800500b200340d482530336003c060894107ce05fc61c83a11272249c67186f304c21a2c49684fb128906a60d48005001e03044a083e702fe0d54201842108460e8c1d0833f068e232c49c8927125a224c0ecc261224506a60078059041610e421b87510bb616c20c4c17f086a0bd2060d0e5001a001402c80c106f2066a060c17f001e016410585db03f220cc220817f001e0fbc02c820b086e10e42ed87d311021c9c349800d04be16c43c38913019203040ba8583204e1b842a581f9106617fc2718f4d230a26ca006c059001e10e421b817f04160e3a002c17f00b20c6402c85dd02fe003c1058439086e00141f785b10fa607e43c98787110220cc10f90270e4e17fc0648cf103521a4c27189e70e8a45640c4400580b217740bf800f041610e421b87d31102003488d8004801b01642ee8268800b003c1f7800f041610dc21c80590bba1f4c440817f21f6003c02c85dd086e10e410585b10f0e087c06485830a9605fc0fc88330bfe138c3e988810a323d344cf800f00b2177421b8439041616c43c3821f02fe07e441985ff093200144e78409001e01642ee84370872082c2d887871daa160c13581ab03b223841db8200800b05fc007820b086e10e402c85dd0fa6220481381f9106617fc2d88787043e12643a887930c36186400286150c26185c037800d04ed097e12f805884ef05fc86c426982ea030210ec6f31dfd00362c0800c82ff01642ed821d04d2003c1058439086e16c43c9827706f20cec4a0841502fd09de007820b086e10e42d8879304ee30cc4a090e5001e016410588cb033606c41564277929a276c7ab90e511cd09a6007820b086a10dc08486ad03f2200417d42259e2e021c03e83a8843b1cd402c41899eaa268207cc3b313250306007820b087210dc15b406587ce06dc2f088b480b33ebc03284170bde1cbc39886f70e0a1ab402c89fa80cb3ebc4a98faf00ca278c202800f041610e421b85e30fa209ac3c58f55134e10547d7833b036e27ea032c00f04163ebc21c843706f227ec03280c112a501967d7837913f6042432386ad0dee0166007820b087210d421b85df104601643a681ab1996138202cc00f041610e421a8437104d) (ReplayFast.packedGroup 6 0x50e7aa8a5080a7014c040c59f0e0a0fec62181a50e3a06ec0fa814280a70204029419f8de206362cd871480a7014c2f5870511b610ec0958d910ebe06344ff858b022a29520c6c59b1c99014e1fd80530ba21f94658808103261194073822a810332c42cb87050bd614342bb80810ba23b643f283fb092a06340cf449587f63ad21b7c5dd2145050e194822280a7014c2cf870507f6310c0d281bb0652088c0dd889907f6063c2328955088a050c09541a58b3e1c142f5848d0af6145424a40538b3610ec75e87050bd60fec09481a506de088c75a85b50aee020419484a900a61c52254c705000213a424084a905263d12254ce431c6636ac32f8e4486df17ac38281291e4a117c039847e834b17ac382812900023af41fd88db111e39344f7872f0e2a1c747298d911f7e1afc1eb8f951c460c1c71e813911560dbc160830f1a7104a62bd81290349129e34680c5091d128e20b86a30d4e05da24fc955061512663728e1d0881125e2728546838b139450441298afa123422f81290389125619481c4891b16d4830430d84da32fc1864093891a024a249cf6108f90c261eb830c84df09bc18444738b6e031a131c2d507f6098a237c0e708c901be43b888111063b1c402875100dd11960e084648653039c19441a587f616d428a81c51d6a03dc0d2446d80a2037a234c3d71a4a25520e1c5ed08263b3412081c301fd119e2ce8c4282870b542f584150d76236c384870b028511960dd802e88b306ec0c2820081571674055444b92aa0f82055c02f01564552222c0e7018e16dc0e2412981ce04a221cca4f068628da21bc59f0836460c0df8d2b11fe3eec03e85b5005e02fc0e2443587f6242200fc01f00260692219c0ed0d6e23621f8c0ed23110f062c58efa865303dc0174007800e0f020c4c51103110b0e36d81710a2d0726142809d203d02a61dc80a8819b1a4c2c640059f5e03341f8800500da0b0c1948433069a2cfc0e48bbe88671aec5d98b5d097e1c0c37f86c31dce02ec3c58bf10fee171212fc2d5082a097c1f0432985ea0b0e002806d058610cc1f8800500da0ca41a38bdb03922d2a194c3f1000a0ca40368bf9179e2d741a285dd1a6e2e347638831077213a42fd85830e3a21ec3818cff01c60994207c40f0d8510be07186c287e30014194806d07e21d8c161842f08672e841a38bb2885f10bc1a3834f16122f6c5bd8735126a20cc80a8261178d10be5e78345171a02941dc882d204110ae2ed83ef18920f721f8c76307e1107e20982d507f6106c021836d01fe045c6c98ecc808706e40c2804287e30ca4002806d0586107c1a3834f17420fc45bd441f80da00141618329179e2ecc1a28b8d07e30fec2f78fd31dca088c41681f503e60b2a002cfaf0009050e0718f431dd500160a1800500da10041f8441b87f641ca1f8c73507d2189a1b9c3b706e5001619490e500090f7e1fa83c7876e3e121c7c6bb082a0b547a1905e800b0014650838e872f24d43c48ee6871f2fe4002806d17e21d8c5ae82f51766035c2048c2e86c717fc7818f4e800b033400242818b4a051a068c76d0fc503368728328800b01b45e780050d0a2d72002c005065201b45fc8bcf019a2ecc41c8b1b207e2f82066cbcf022613a42ed8109014a20b43568ebd163603341d98be0819b40845c6827f06421ed43dd876d100a1d3c3e085fb029a05d42c18085040d030e7be916e800b0ca487281d300da2fe44ec8bcf17e213ac0028b5d041a177469b840b021e0e5c3c78ec70f261d2400380d1019a1d3441885fb090a3f9431684db0d6219fc3f787f1071e3ccc283858e800b2fe40368bcf0f5e2ecc06180051635030e27580d502260ce2002c21307f6191c20b85ef206a3f4c63b86ff03720a040618362800700140014011800a00421e0c0050e7d0eae00287388723001430e438f800a1cf21c6c00510d90e0e7a8817e86fb16a438f437b8e2210b21b4c409035a0d560bc918a86733ae44894335835a35d2194cfaf02590c7623b867318d90c6622785a303cd0c5e2008f1a85b703fc16d4301868e100c1688c210f4d0ade12481cc825b04b43b18fd3082e17bc7d18c76853b038c60a4143856e01b2096c06d056e04b4036829d0392050a15cc3a318f1050e036812d02860a7415c8bb305eb105435d8ef3097e19d437f80e318890bce85b88308573177456884e9022210240d682b1135e2f845c685831aba1bcc1d8871e853b2d7454b85db09d21cd446185fe83ab0a74392414385e601b40ea814323520a945e741438bba1cd45e78d371d8e20c40a183ef16362f8475e8c3517e2357417141438e6a2f3c69b8ec71062050c2ee82f506020ae475e8bf109d60e5c2fd80c91aba17440e243019a6e1e2c3b6853b1aaa3b545f08bf117ea05d417dc6f318590bd639a8bcf1a6e3b1c418878b0eda1e3c08785dd068a2e3417a82b91d7a2fc427585fb0b0635742e881c5019227a217ac21f0a762f840648ccd17e1075603682f5235217745d98bcf07da241469b810f08162fc43c58ec710aa21e441885831aba1c9439381d50bfd0bd60a1820d0e6a2ecc5e783ed05860b4469b810f08161e3c3dc831d039606b413f838b1b822e341d88be085e701b45ae8b4b05d71cd46a187a885c713ac2fd414395a22afc02dc3e900b504064978101026a050c85342c3869a))) (q (q (ReplayFast.packedGroup 6 0x1cd4739448b89ca122a0a1c2a7028510ce3148432886b0ebc21a451187723c3a25ec0530009068603881a0819f04c4067439b87ca0e6a0f9c1f30b250dbe1f791a6831b100425e404d8a221cd41b7818d09c613a428d8521009a294a290c511031a13a42718f551d8e1f64239804d0a4103361d88261019914860298a468a370634274843b031a138c515804d8b3617ac382872b0e2a1c7415386b30976050c1dd804d0166117c240909f06e114561f382ee8a2306342cd84e50e0a252c15387150d6612ec5ee45078a0e252a286c4e517b90dbe272818d86de1cd40c6843b15722d144a5833b054e1acc1ff81ad028626bc2c58bcc831b0dbc39a818c8793176c2fd418d88760f242f58705129606342ee8f55011a3b1c41885fb0b160a9c359814317dd141e15386b3028506364a58705054e1acc0c684bb169d0f2656685eb15221c14046436f86de0f242ee85ff107a1d44419887907d21c9487c86e1073e13fe382871687930dbc21d83c909fe2a4a1e4c36f08760f2424c8a8c87930dbc21d83c909ff230c75b43c988060fa426c8a8b0676176c22083d51e3620cc1a1887915121c9454783b10791136620184d886df10ec1b78ab909362d1226fc5dd0bfe20c47638f5709bd13d67ab8acc86df10ec2ed85ff10623b1c1b785eb1eae2d641b18b3912961adc35987050e5e2d3c1eb8d2f01c601ec1368ec086df2a44205836e89bf2b341b18aac89b724ac5d244d9867e307a24cc5db09310406349810088e7100c19f8ee085e31a4c15ac4fd0d9506661f482f081b317b415a819901d603841c980d9047d06662f682b503320f1406c839308e506661fc81990445131e5ce84c7179513562728a64898f176c1b144739d9a0f5c23989d0897734bc378807a88fb04fc6a343d98fd611f21e9c3e905dd00c601883d907a512b62498f90895320cc068c87901a103be025804901de341a068d0fb01a1112e826844a894b1e6416a82bb050a3cf460a832906c2038a24fc5cf08ae1522245c5db21d105de2088176861f20b41874445881226ba028c2d5050a01441948361129d033e01880cf07b31a4c601437fa1860b2a1b8c2c7235e3c9a187c265058d014e1bc8052809b11dc23f804d2295079616a83f321fe3bf20e7c1cf1a72351c0f28d4a86171e2c763876d10f220c48d243099e263e642be42d78bba146c69b419f90f6318a0b6c30b0ca20c12063c02f0652031a040c2d70889014e0408053061e0fdc697819f0bd60a9c382833b05b2137c3548ebd07aa0f5c1ec814304da1bc42458309095a05b2187c08100a6088639a8a5a833f17ac8ac843b0e0a1cd45328a5114521394046412989e2131a074c3b9204102061b885eb22b210ec04084f109d2131a040c2a712961acc0a1833b07b20f5c1e685eb22b210ec095837109861c142f884e9010217546c386bf0b360c2c18387150e8e19540744081854e252c19d83d907ae0f34382843b0bd64564094819f010104a635981430e0a17ac03d85130256130c22280011b0e123c35f8de90b8e166c1858d8b1b0a1354110830f1ae50206153894b0d66050c19d83d7079a17ac21d870501021a9c2cd8129060e1c547df826520cd0dc639a805284f30ec413c416da26a0dfc1d9816d0949050e0908494811b121408a84ba80a7014c254837109b228640e184a9011a13640298a1907ee299424f8a290bba110441888331d8e3bbc0a144d989b20dc410e808c89b312a424f916509ad127e2f6808d00a6456424f4371811a34bc26c8c1701be32146978c1701be0b541fb8de90d86166c71e81031c9a394c38a80010e3a0c3c1b88db689b312a426c84da89bf0a9c16c807a89b312a426c44db94a210ec0d48a2886df04541b744d98876135e09584c31b21135609584c31b11133e08a8854898f04ac6c384c38222044c5a244b389c6429a256c3f71db512a62cd84a889571bc438f44a98e0a1c5438e86e1073e009a16cc2d919c9128e1fb85c2893f17b41fb9035082e128c80e8c531f1a349424f44958b2e1c1438a4137826e443a080c6e10af10236080808d14b5118e2ed848509ca136a046c46300a6040421d8a27142e176c046844103862972046c83d0ea20232231c1010876289c0298a1707ce297c2ed91a708c6023641888331d8e1db40468eb088c7176c220838d84ee2972080c10109d2014c58685db0bfe20cc3b6838d0386356c5ee438d820213a42ed85ff10623b1c5ef838d1dce2d3a1c6c10100a613a42ed85ff106220cc3b68f0d161a0e343e38ac288ab0d1c2e4410189d204020e1ceff0c0a3c62080c053038611540808935106620f43b688790ea232047598b51020205d478c8b530b361ea46738b430a5214ac7218e350bd61c1420a873308a2118c38080de88ab46a457141c3895224d44188f0d0bb6014c0e1838d895640d20e1c93510661db47598175107a1d4443c88311e1a0f9c2ed859b0f52339c81b86e10c820e3477f854d092a11540e1438d895a154c38290351882000408586ad0d9a137426f84870cd20e32256c9b71aaa2352254c053126a20f43a888311e1a176c3d48b01082612a47ae84ab821606fc3828c411a561ab422d84de89531b94540408d8356285c1f38eb3239205d4046839f03ae0804502408d8b2e167c046449597863204580408d811a297a0d2c3af1831) (ReplayFast.packedGroup 6 0x46f4679856504e61c4438681071b6e142470082971cbe35b401d8649034d12668c78b58888b046c0268be70b12463c5a8442982f22f920ebcbf103ae2d8a10ac87904290efe026811b17cd0ea676483e5080636c208dc11b0e6a023a1c0c5af1061086e2ac892a811f086c15b821b011e013408486b30d5a1d8c2f784171fa63e8c00b848f0702092481a8d25077a0b7c08585d1131e35745f085d90a5612621c0c21b02121acc02686470182023c7e98fa3091e06ac07686f70bde084c2f885f5070217642c483bf106220542b285010b8e175427e84531d750e0658d84ef1765023e04782b685930fbc34e82d105910bce32381090dfe399406086b70ec6105c1f984291fbe038c38882f30752005c68484ac85e7314c68984ac811f3994026864702121acc2f784170be240d47e9842d094e005c04783bd0e1e1754076871105c7114c2a6421b809a111410d80050b12176417184bf09aa1bdc2fd88311d8e20541c081b11b8e19ec2d18a671f7a2d6a171c04d088a086c00281cb03620b8c51484eb1b8a223c2618d7485c7111410d804d000a06c426a85688437111410d83f5009a001428f907d0b121764208812b036214841d68f8f0396341429982e308223e3c2c485d9106220d478680890b1e0bca299ca250a662882290c1b10ad9147e222821b20fa1114290821b07ea013400285890bb216340e5851f025616242ec88311e1a289c5a1858f8fba044c3568d7b11b21c44214458d8a420134002856d89ca15a62c485d90bf626bc418840b1d8e3ef46a44521809a06c4002451f8b1e17ea10dd0d720b2041402680050b1206c40e58dc71ac60dec290851f0a7e283c515821a86f70dec25f451f8256059c2904445809a15a42b6851f039641d40d885890bb2111424284e50bf620c427e8c8f1bde1f542d1850316b5147e2bb907516ba36e43c98b5d0bba08342f8851f0c5a160c48e85010f4115b6026856920ea15b483a81b1088a2d3a2b7c12110c915b65ae81cb0add15a62b490d7009a072c2c681b10ad916365ae856f835a15b627e84e51b8915a6026856917c215dc2c485d90ad915a6026856f039615dc27285890bb217ec4188ec70b1a2d0c571821b836216242ec85fb106620343b68831082215a410d8fdf165a2d4c682827f0b46377a2c6c5d91ead15be2b785778d7621722b7cb550ac22f1a28fc5db16ba2f3c272851e8adb0efc4188ec7169e1a042058bc08a8713f40af4533874a353204dc3fb01e2026a26fc0890b25126641883be888b1624272844486cf1bcc1b3438f89b22cfa124c3fb01e20922138c6b700f5046e24c811a84db029437886a7226a30ac13682710036435200cc019071d083e2f7841719ae40d208dc11b041e135e09882b78ec631c2107c2b70236083c09885c90b1213ac2ec85fb10623b1c7de856e856f046c098820f0b9204c42c484eb0bb217ec419876d10623b1c15b8d5b15ca08441fd825f0262135a15bcc2714220ffc08584c305aa1b8a107c131009a00142c484eb0bb217ec4188ec720b2104426f83f51f1e083c25f8f8507021c4415b420f8b1213ac2ec85fb106e1dac29985cb0b1a022c10745338b1213ac2ec86670bf5137e09881051f7a150a179c59316550ade0d88df08237046c02682f3056e0bcc08d804d09be17642c485fd106621e429944df96ba2ecc2ee8f4f216e21da179d0d702360134179907509be0ade2b685d90b1217f44188f0d206a042c15b456d8bce2eca299cf4f231e2ce226fc53302360bcc83a85d90b12139426f856e8a67046c1799075009a2d745d984db8bba09a2179c11b009a0bcc26d9035021617bc3bd86ad0a65136e2b685d90b1217f4419876d10f2136c8b4456d8ada2c6a179c11b009a17b42ec85890bfa20cc43c82f3231e15da2f6c5db0c4a20c41798ec71b722baa24dc8311e1a0ade624848a84933f4c81a8017011e088a08dc5ed21ae013408d80050b12463c51484170bde3f4c6928fa3056e31da08dc5f5009a126a00cc41504920b541fb888b2212046c00c80910eae265224dc1cb093606c46e845ed809a41642f6449b89ca126a2f6ca5b17c217b42c4918f169e17e635d88e88bdb2f842f685f5814a17ce35382b48bdb2d3c2e08bc084ab177412a84408913045484b421b8416140c10d817909110bbe2c482ee8137348c44382230b66062c1c9809a8bcf176c134434f869e20fa2ebca45125628622c9c1b10b251226244852e8b970d8c59a45c9809a00122e1c5891f85126e24d8b5c813708fc04d81568adb13ec5d942f390660bcc2b645c18816309a026d165009916c63ec819b1dc10f062ed83c08b3b1b8445442b98bba0ae22ccc4050571165e200862683af0f9c2ee8405131617f417781d72189164e04583a503dd14ce2ed85330881020e27e8082850f1ae4143458f89d628aa2c6c363165115fe35c86c88afb02cc16545779e9e2b7a2bac3e9057115be8718b388adb1db42b4c92b166d003e1f7800e863f101c13f831e809b0de402642c99256036c16445618a8a15222acc4e5232115262ee862e888f0e941414391888e0e422a2c6ad10b9150e6b6853f81ae43ba29cc803088114ce418852b9e1a122a294c3530d8914967a78b348a43148406a80d715e514863328a1483af075c47644d589d21352063c955018d019620480648a37)) (q (ReplayFast.packedGroup 6 0x51e2718146830f1db443c8322801b0034029826100b206540c382b9025a29fa0c3c219025a2aec39a84fb030e2aa20cac1950099016620b85ef00b1098611f8052833306642c4858b17ad066655e8585157d03f613080fc801b014c39a800d030f026c136400d8bde105c0068059a06a3f4c6928119030e045c05283b300b1003611f800d009a176c20180a50572191c275838105be2a1453e850103310b7e1f484230fb616e40ba800d1df63c6c2c184e305be473c1b78ad485bf0294323804d0de218842f7841704263f4c2a58fa305be0b8c29b88b10ca21b2a171c6f109560dac171423f89ee30fc05241ff89ee1b2a0eac5a303a906562cf8194824b3b4489e80eb01c204920dfc1750a21065611f8195047e06fc05181fe869f0ec41338ed68647160481b430d9fa606e481a88990bde084c2e983750ece03142e38517049f188c0524053856e014c02a8a4f049e2e6c25e80a5105a03a42748401069e2dd2127c053056e0154527834d0876008e00284e9004501561d980a50de2337a029c2b70806015425e80530bb20c34127873507d20294416864701d21bdc0608439146e3c6c13f832309963a62127c1090d5a1cd4127430d856e0c3402a44df89524662186c5ef076602943788ee506190bae1a384e9107d015620182eb07d2137c521873509b20cfc2398a5d1ce601543ef86e10d26201421d80050bb6466477d8f1b14be160c2718c3089bf1cd415b83b308061064052843b0c8e001425585d90b0610fc26f8a3288ab350c22a460b8b36385a1e4c4e907910bbe2ec840107d21cd41d182ee8c0b13dc3c044b989ee03d435484b901f9180e20288948b6b084c20b81090c8e40d42da8fd28c0313dc079815c8beb102c86f45ed89ee03cc8b545d189fa3cea2e5c4fd1e0d172627b907882e70f3c0b945b586563c822d7c66d00f5164e00b8fb0847f460c82d8392824b045c2da85b3048208fc1ea811d072604940b9458f86920cfc5be458d81da1c5a2c3c4270adb44bc7d443c58b0e46b21d4c3a91ea906f60788393078a06f40634569874241922b2c0b10b5a44920c3c187032a00ba2acc1ab1a190936841892a8497092c12687ce8a67044c0888a8c8a571a747a78c3d10fd14862ef915a8a3f1aec25f8703094114261d08a9c8a030e8453d432386461f6425644f58d4e1b2a256c403068612b2263c7510c5912b61d0841c80c33ebc03044998a063ea42b2881d0f7510a608a839a87030cfc1a18a9a83cb3e5c7a1905503c9018603090d71595018603086bb159602f442e8a0c80c32b4c56c8ac1070201842148ab48137036404d442988762b2c05e8a0d077f0ae413640618d3a0184543843b0f5e283415c8aca87032b4c1f48ac115320e0455a8acb017a28345608f551d8e1f641df83b104b90efe5698403154e33a41a1841c87032a641068f5506f704543c8839a82cb072c46b401182ca0042176c1d7025a069c08d804d06f60bb408486470ec61ab437b8429057206c42c487350bb22f2c26a838114c90bb6026811b034e075c1bd85890bb204b41df81b1041a12643c5878d1d8e1d2c4188429186a0bb42fd84478a06234c4bb42ed8e6a2fba0ebd075025b04b40d3811b05da075c15b84ac85db1cd458b41d7834e1cd408d81a7025a0134263864705da10a437b876317963f4c22381d7002e3d7a275c3b109bf099c67f44478236069c096804d098e191c1768429014a1bdc08486b30ec617bc20b82130bea2f2c7e98fa305be123c0eb836b0a6e12aa0ebc0a519a6075c5c487b70f96111a263c12d095b01340e581a702360dec1df85d90b1206c424c878b088a1db439a87c717dd126689f84f4888b168c6e344298e6a2f721dfc73516b10dee39a8bf085e710243ad412da1ae04b20a9c4470f9a0c7a096c37b0236054c2f8804d025a17642c486470dee0424356876305e606c41df8a1b160a13a41c0c113070217ea1dfcbc314ba20e45d3437ba1ae17c40268153025a16240d881cb1b8e0dec08d81b1009a2d4452e84e90ad1054e1df9185077e3f4c7eb811b009a183c00b82730c1e17bc29384111a4a191c0a98f6b17010efe208905d009a046c1df85890bb206c45878b510812462c4d7842909c60ad436485a30d121adc2b78c6d08a603b21dfc41120ba2f9a0d3c3bf0bde105c2f8804d001a04b408d81a7036216245518831107a1d443728a65088a04243b184e9098e1cbc35681130dee16ba222c11b007617c4026800d025a16240d383bf154620d4044883d0ea21b94532859317121d8c41682dc877f17c4026800d025a096e0d881cb1ba1003601d811b009a069c006825b0573105c2f782491fa6349481a8fa3002e263c195810884b70ae42ec858904b6126215ccbf116c61004013c3e90571003600681a702362a8c41e8751004e2a8c41e875110661db441887b30076046c3728b170f8205d40ebc1090ec602942fa86ad1796334c5d7831f1711009e2c486e5093100360d3811b009a2c845f883e903ae0e8c20080271872356437087db17f61db476a817511e6160c00641a7a1ae00ea083c4df106900ee22282b7088a00ec08d804d1cca2f9c2ec858904b62f7201dc445023601341df85d90b122a8c418883d102a1d4401d86e517b900ee2f784170a4e468441690351fa6349437b8fd70c1e393408c81ab002e) (ReplayFast.packedGroup 6 0xb1207ec583058901fe1a1833f166203f459f402d90ee22047638785046a15643e040278bb610fa007c0270036093c39a80270036093c006801b1686177403f818d02ae2c040168bc30c66003a016c18d0c0a00b20c6c00d00362d0c8d48a4e80ff003400d8b43080a00b42ee8991004e074c25e815716020f9c0ca8bc3001e3b1c758823700fe14e4008407f803600b425e81571602146400d8027005a06545e1800d1686177405885d1213e01fc2204157805a003400d8b43004e03c44ae815702c2042c259402d803600b45e090e5004d00b600d8b9b001a2d0c013802d160246a427d8a4f178613dc0c68bc703860a045e2418d801a006c5a18b9b080a00b458085b11d8e3ac40d5818d19622f120c6c0270b3e003400d8b43173610140168b010b623b1c75881ab2352293c2ee851906de3b8487c8349073e2dd405788a3040641fc184402d803600345a185dd005a09a45e1402d803600345a1840507ca17741068027031a293c3cb85ed178a2dd41a48ee1005a146c7d983a10fb6147421284c50fa10636006801b23522d0a037c0b11a59006e01390e500350196260897680ab10240db89ae8037003401381ff00de098400d80550f3e03e404781d9031a2c1c5eb8b79074201920c6c4050bba0b7c5848b7b06de063202ac0f900aa070c25e401b87ee07fc1d9801b0f3e2c0c07c808f179a137c5e7401b84c212f40db80f900362f32130c1ff168a0fa407c808f16922d2c8cc8833107a21e43a888a9206e1b843498579213230e210ec3f709520c6a0ffc735168a03e40478bcd179e06dc20485030b0a17741068235135e1e2c3c687d10e9613042b1401b8b0a2d142ee8a51003609820cbc5a7032e0ecc75741c3880a0b7a037c00d004e03e40e181ff00de023c10e8bd7186606dc3c5854710f2138c1929036843b101410e82df8b0a432a10ec40507d217741068ba105be2c241b784fb1ede16c47708bd31d8e13dc75886cb070a1a4c10e87ce85bf0ecc0c88e31074214445bd421d85ca1f22037c1c303fe0ecc0478005043a161452a806f0b3a337a10ec405219507fe0ff80f9179907fe0478bcf0f4646620e1cb45038608740478b4b233220cc43c90370a4a1a4c0ff8b4683872d145b5808f000a070c10ec0f91691070e2ec83e90b0a43da047c3b3054e023c4a586b3097506662cf9166811f167c2b54067846e004603380111da901568d48a54804f003402a8b43156e1774013808f06f22f1c0d78107149e41d427b8b0107de36e4204878b23161db443c817502f2244c5e2817181920ae2083c589020d023e013841900aa2adc0478bc2804f01545e08735001a01545a18bc1080a009c55b4107820e3ef202ad0d7001a070c02a87351571015639a8b4502e217740d68db908121e2c3b680551606462c3e3817505f62f3202acb451b721e343a5878b081206b42ee820d02e230d45e68199135e01542238bce80ab34bc153894b00aa02ec359897b08a201ea0e1c00d03862ae4546821d03321bcc24a8165157d06662c18199058b1c14153894b0d6612ec38a421d951a1774202831b07a620c44198ec710f222a4370839f186613fc55f41c3801a070c2ee82df043a069a0e1c2c5034e2d1457082e30b12162c5a581c316910b8e20083a30bb61452162c1a7058a177410e82df880a15d210ec409231e309c2c5821c858b2d1417786e516961f7c4028ed90bb635845a4421d979e08745e642b9889e2ef460e87e6852f06dc2a342618466041e3c483c880ab13a4528401b89862942006c00d0036041c02a824fa1ca2f02102c80322dd05c655c811b1795041e00d85ef056e041c8c29075156e0a5c0964107856e006c0068bc1040a2ae2051c1070791006e00d824f1fa640d408c8117014617bc20b8d25113205c42e5401b849e098481a810b0bde006c83a877b20b21ab4151812d15022aac562869d01b6122c7d08a3a854717bc14bc4f70ef61adc1c14261801a006c130823f049d0986561811b17b9039627b80e4849f006c15b82970036003413082b71fae13a4089824f161a12f42ec81090d5a029441686a701d210ac5bf8bdd068a09fc19087bb100a1fec2fd84dd0b0a120c25a8bde849f17bc20b821308360fec0218ee508d2088c1f0824f218d098613082b700360a5e00690e514b5098615b801b001a098415b8373056e006c0068ba5061a1ebc5ee4261a1ca2e9441c8b0c839b0a5c82282a280130b140048f5a82e303042c88c408037015400682b7003610ec1df401ba1ae3f4c0d590350216105c2f78d25040a2ab421d80a502122b443788017039a1ab4323801b02e21bdc2758a9f063e1edc3dd874b0ff619ec2458acf159a173c22b854e840b10ec15c823f0259014e41883c8807702c42d68f07040a021c38e400d801a00ec02982611fa640d408c8117014620b4451890f16e9098601d800d156e098417640e581e6222400d804902c100ee0068053007620b439a80e484db0ff42da40e5a06a042c072826d09361892136c8a31c1a09fc5c040e59fa640d408c8117014606e420b85ef1a4a039469642499626161458841bd855e221c20d81850b6e06f20cac4f701ea45ac25c403b801a014c1308735009a00ec5628ac90bb2042405286ad09ca12141248195150109262018249206a2aac085833f05d106563bf85f31555)))) (q (q (q (ReplayFast.packedGroup 6 0x62c3498b1709ee318217dc00b0bba17f44198879004e0b9c1f6872710623b1c106847903162862173c00b0bba17f4419887907d60b7e3938693188908be11784d10ac5062e2028fb307a60b7c758400b8ec605ec2c1818b05ce2ba41d9858500162baa178c26915cd0b9e0c580270ec613ec1738a2d16c20ba627b8bfc85cf15dc2c2858302f60b9603683b30015062e0c585dd0b0605ec20a83b322ca12fc2558caf0e0603b42df8ce504d22c7a171c4fd010d062e0bd9139082a160c27d818b0766459465784bf09561c0c07685bf19ca0a0c5fd84050c6616c20c5c4fb02f644e420a858505c64594657818b17e10b8e2ee836f049e0fac10684050b623ac421082370216222c1678e6085bf0b9c730428397e216145f74027872e04c40134123869a100477040278506009c0bd83b30ec645ec2c1812315d10a0e3b180270b0605ec1d98b3d02471614002800b9a5e1c14091800a804f1d8c1418adf08f22b941a68401004d0a0e23c82830bb645f2141c76316720a0c162d1650009048e09180de85071d9441988790d763e7481b423d8a7e430459d41d1a27a40fc0128f4103a107e62eb8a6482f700e417a817a83b307e4176417b847a1cd40bd81f9009a0bb411e803908f20a0c0ec827d081245642dd8acd155a1a740db84e5180226bc54185830f4105ee0fc804d05da08f401c84790506076413e84090e6a05ea141c73515a109f639a8a90847b07e4176804d03b200e4141827d047a160c0e591590b761e8446b82c4847b07e417681d904790b165498a8b09f629e2141c1f905da07642ed823d04fa161456a8269156109f602685db15ae09a4559423d8bb617f441888331d8e21e411e8c33009a2b5c34c8ab283f300e420a86bb03f109862ee859883f312fc657870303f1096e27b86c880cb1e2c3c680650fa108f65498f4f151508765498a7912562a2a102c32b132907be10285fa83db11e401c41eb889e13cc23b41d98ec600e20e2c4131dea08f20c5c4f10afe02ec7a94167809642a20b2c4e9038901d603a80b6820329ec550892b1535033661d85f4811314cc3af4039a1ae022439a807f001a00e42a98164807300e4006808900fe17640078101152a1bcc066858306ce1c541d89009232a2a22066c3e908060c6c1e98efb10660e8419f887915122a2c066903682030fa420185d92332161441983d31df621e41d0833f206e339c54481011515022601c807f0aa6003c0068a91081602240bd81cb03b21bcc0db878b0eda062c61a8a8307de3b540ba8695153e09fc6de914302cd062e3b686f3155a0fb461a8a831daa087c8b7892b02ea03245038acd09ee062c3f3417b959e140c2a985f1123a2a4410685d903b206dc3c5878d0fa226bc032c74b00c902260078039001a2a4403f85530be212242c1891d0de62a440ec83670e2a06dc3c6839f07621bdc3e58283153d00e603f800f001a087439a8039011216240d7855302f5062e22b86f3039615746e685350e42372435080ed0dbe02ec35b872d0e2e0f541e683b1100e23120bdc40b135e138c0e585a30ab9022601c840b035e0bb42c489af09c602243c08589081606bc4d786810f1e1ee43c5876d02f62c645d8891322de03245338115031a020c5c5417b8d021e343a5878b035e08342ec844681130bb475e8039035e162420586810f1a0224176903d02ea07ac04285c3073e062c4d784e30e961e2c10685d902f62ec416883ed0eba0e941c38b8b0ace116c23f81ef0a820b320bdc6810f1a02243c5880d13ca1bdc2e18531073e3e0201cc5890aa6072c0d88039088a2d6a01cc21d05da06c42a981cb00722ce43548ebd15ca37243e38721102500e620381b10aa6072c2c482d107da00e45728c7d0f8e46b43be88150f9e0e1c33d403985a2140c1768407036216242ec817b0bf600e43da88170ac60f2426484cb14520c7c1938b2f04fa0ec42be403989c60bb42e983f90a0606c42a981cb0b12176440681ed01e625b40ba852f0a62110c37081ef096e2cbc24185bd04fe1f4401c8c8283df0ec436586a10d4a16320f6c4e9145105ee1fc893d092216244188833106a20544068879011219ec37b86f90df605ec3708717073e0ec40f681ef165e05d4045896d145105ee1f685030a6214b4394817b0c86112434b8390843b154c12d41d998662a4208dc33d20f5034619e896880ff435c007800d00fe08740028261058a034439a825481a3046c1d982df15d61cd426c8b3f07ee076406882e316610b7e3cf838e8237046c54b42c5801a003c03f821d04c200145b189eb058a074c1d982df16421cd40338bb907ee07640688b9105c71f6c76240678e6a0f9c2ee840308e616c43ed836f1d8e1db40338eb085bf0b143cf8bb90e6a094a162c2ed15ad09865ae8bf10ac2001210ec07f011e01320ffc515073e087203fc00f00fe055c0ff873503fe00147aa878b10f20bc481b41ff800a13dc0ff8f5512761e2c58d876d10f20fbc48987c1019205d415c41ff97ea001427b840b022a3d543c5878f0eda1ee40ff8b1b0f821f1c0ba8ad10766021e2d680b11e0e1c74043820283ff001427b80f31d7a2ecc0c68b8d076202cc0ff815a849f0fbc18541ff86fe1b220c6c2d1067a44b203fc00d00fe055c39a8b5c80ff003c0068157000a2d7403f840314061a4c7a941578b36) (ReplayFast.packedGroup 6 0x4dc16f8137080a004409185a70046000c0a391590b763ee4370851b069a297209bc0110246064c0118215000605640028b63044e1efc1e683d1019203ac2958137169505662ec8269004608540018b50828f105401180030022048c0c982270f7e0f4407581379116147c4d481368247048c2ee82690246008c0018be70046000c0e18be48247008c10a800316a22d5427285d906c501be05884fd0b963fd40ac4023824624d4001806f0046296a091c06f0046085400188311d8e2d3c7738a5a80df048c49a812300de08544188ec713be051a091c06f00460602037c06f0712048c037817da2ca0b7a091c06f000600440118005038607dc52f406f80460bec1a683e50b2d008e00880f300dd004600880230bb6048c001825b0eda20cc28685fe80230044011817d024500460918281032e008c09180110216000c1748186832f008c17241878bba2f7c007824f04b105f600181968247008c0018b0c815f02bc82440238022042c01181230bba101411b8ec70b62048c8d4817d0303000c5214123831605f401182150006048c3ed876d22de289a091c21502fa000c0918a2682fb008c008810b000606042ee8405214e08dc3c58ec70fb205f40c384e5174d061e20283e7030e108a0bec5dd0216101411b878b0eda3acc0ba8a35221e03240fc8003033a05f45d441f9880a0f9c2ee810b046e3b1c3ec8423030e1e2a0c0c02303020854154418180460ba40c5800f0bb6087c2c1818104cd062e10a81468047008c008818b0216177420282371d8e20c40018625161d062e01182150bb60b9a011c0110216000c0c580230bba101411b8ec70fb22bd42af8a16804708540c5801115be04ac507834d22ca008a0c5c0110216062c2ee8405046e3b1c3ec82e900060b6c57a418b842a000c5714137914645ac1988256802308541468011026e13542ed82250bfe20cc3b6818b03f108960828a1915ee2b9458b80d7191104de008828d047a085409b91a90bba089209bc1370bb628ac8bb90f0847b08f48d485dd142609a450d423d842a283c56f83e5061108960018a4314ba13941124137847a04da008c215051a004418582f1061a0a5a0c5c00303150a5e6c8811514a21aec8b28e5b00da133414b430b94320c345724011851a0c2c18b91a90006290c129800f0636004452f431ba2ca070c036431786160a3417d8215000645ec59b42fb842a0bea185c28d00060c2c50b830d82223642185c3e9042a0a34507830989d2176c56f834d062d0c0e8d48a42828f000c59b401183a6169c28c85dd07ce051c2ff880300210bee0018a2685e32ce48bd8a28850313dc14042e785e22b7a0cec5a503390b9610a8003169d0b7e129800e85b711cc00742a980062cdc27d8b5084cf08540018b530b0a2d5405881e70fd6448c59691651a220aa212dcba512562f7212bc5292245092e2d383b71ee20292112d17914ba296c06d9177221d087e201821e8303169c0588180843f0cfc4ce417383c20c34769817303720b6c08b417388260db41208185008616ec0b942158ec600320cbca5b031745ec5d240c389d2285a043c5bf0d2100b62478cd880370ecc2b24003805a05ec1d9800300fe1764006801b0186037c0c581970b06161410a8431010d085607c817a810f2d6c57483ed08060cfc2dc8f1b02ea138c04341978006030c0bd83b300fe17642fe82151065062e06f80c3005a05ec1d9800300fe1764006801b16d6062c2c280f916b6100c0cb418b85a205ec2fe8833107a1eac43c875108e628a41f691731e9e45f43708b5915ca45b42e983f90322095a061c02d000600340bd80c3005a000c006817b0316435c59c83e90036100c1d9807f0bb246642c288331df621e452088a90e4e448c13386e10d26103c38b418b805a000c03f85d9001a006c0bd80df16722dac20183e91df61614061c0f9167900b60bd802d0766030c2c184310186062c06f817b000603e403f801b02f60ecc10f8fad08e5087e2c28a670da61e2c10ac21519bd062e06f802d02f60ecc06185830862000c03f858502f6154c00d80f90016016c524402d8006006c205817b076601fc0c580df0186161401680f916320cfc0cbc1971ce500b6001807f0b0a006c0bd83b30bb20fbc20581d3005a409c0cbc6e119bd062e001801b081605ec1d9807f0bb2154c0e980f921ca12242c2800b15f60fa466f802d0b39037e872817a8187000c244801a8173030c369402d90ee220476387850059004620285dd0b6200444f9402d846a0046763820d046e092c008400382f6000c0cb8302800705ec00188fd22b1009e66982870b7e037c112833707aa304c1bb400b976216145d940038ec6009c00580030aee288a001c00b004e05ec89c800315f62bdc2029165097e2bf437b8930800705ec89c84150bba074c0c584050006160c05c83b3097e32bc25587030b7e311428f8693015e00b20c5c5dd1762093c8b28c33176500b6016899e82fb0fbc3b6887919f23b5205cc583149216141724003880a0fbc2ee820d0bfa28d486288330eda21e42768ed5043e0044392872702fa02e4320852300061f444288487090a1a7a005c0270ec6062c0058a0f0d76176c134825b15cd002e1f5800b0bb617f4419887905bd062e005817b041a17742fe883110663b1c43c82e707da1c9c7a782fb2272)) (q (ReplayFast.packedGroup 6 0x67a091c0d70d3a17642e28cbd02221fd43fb8ec7106608cc2ab85fa812b13c40b240938bb2048a03bc4f10632113c2d1818908ee01dc04a8f5901263dd20a5c0c9029505c638f871d1f1633fc67e8ffd10ae080a0a5c14b0ede0f220b4cfb521a208aa0b2c5a3089e0c7438e4143a0d20912021c21307f6349420d80430895048e2c281ee823734dc087840b0ad903ce87282b681a309dc0c340a38b12028a057c12b0302059404485fb10623b1c6198a8d05362a2204bc58500a9021e1dc819905ea1af40e48f170b5a02d4091407d94a20454514402b841a3d543c787930e9a00aa028c735165d013635e808707e1006e25385c6801b0034026841106f2006c0be84f705460ba482e800982fe181437f800911b21ab45c28bab001e03445aa404d809a003483a8051001a0de4208905d00362b22026d0e5001900be2329147005d00362bb807d003601fc00680f302e21cd4026833b079a252c359814309ee0a9c38285eb0bba2b0c5ef8369161a05fc4b685130b36007c792857a80fb006c03f809701e605c439a894b0d5a003c586811502d23d545ee878b0f1e13dc03e876d0f722e94489818d019245ac5bf4097803601fc0b8859f0e0a0cec1e6853d023634ac057848d109e221c75a822920ee076c04b82990e6a2dfa0b8c73517c105a62a4800e82370cec1e681bb038205a411181f5014d04061f781af0416140c0bc8d5523161df476388150a4208bc508406f8816161a015c5d9022a075200dc19b21ca07b400d4009876a1b2c36480090ce2085a00dc01b20b2066a00dc5770336183c27e81eb0be2154c0cd817d21ca006c11e81cb0202062c037811b005606bc2ec8db908121e2c5b6876d10f20fbc8c5917102ea05c45c1402b8b1236e4886802a82372cb414581b1001e046c59b406f8aa6072c0be81f70bee0764619878d0f962a74015c17d051610440ce839f051610240db806f044a0d5c11b8395052a00aa0fbc28b0bb2154c2f881d918663b1c41885fb1922160c48f89228203154c0e5828b00a20874127825703ee30cc0db878b0eda040413f8ddb09ca0cf455742578bb2154c2fd8583056a31b401b90ba849f2a2c2778a92843b20c44198ec70eda30cc10e423d882243942f786470212029415190351fa610b425385930e1e1b2c6be83bd0c9e3fe20f5c19b21ca006c2bb823d0c0a07aa11ec19b0c1e066c00d817d21ca154c14581eb0546072c5408ae3035e2bbc57a811b001d08de6ea8dd305423762112c71308c205fa10bced7001240cc325827a83ff114c63641eb80a22a020cdc19b003607ac39a817b0bb207fc27b82e90c0a3edc10b8ac30b1206bc112800f0816462c7aa811502ea1e2c43c85a306320ae40a78d88844b06bc2ec800f17be102c1aa421782f62c320ffc05102f62b0a0f5c19b03d61d8c174818104f907ae01c80f3801a03ca060c0c10c8d01f6174807c83ab18b42aa8462837313f405885ad0b96217424084f51fe216420cac4fd10ba13d40ca419b8aa60576058885d0b960a34097c6b71fe903ce39a8b4e81cb1adc364406f9bc6375c14a82ab1bbe317469f401b803615dc03780e5033613dc079857302ba07fc097419b89ee03cc18c844f0b463d640f5807701263f62037c01b01e6154c29e83cd00de00ee3818e6680371cd400d819b20ea060413e857715722b3408a84270f1e1d342a2848a80371cd42a9801b021217bc20b8fd30d6e34940dc816900dd006e83a8577007602c400d85cb0ba23c4c4518b2f1ec20a6201dd0750aee154c058801b09fa172c01d85d108b640041dc8f6105322e245bb84e5090a04540db821680cf04b4033819b028e08dc83a81d5169e1704112423780ce066c2c485d90bfa20cc43c8147025a13dc174800f0b822b8c192899e83ab0bbc033419b893a0032033c12d0aa6069c0bd80671e022a043028aab05d20a8c0ec800f03963d540db8ec7033637aa033c1a702f604b427b8ac300ce039454781d5022a0896174800e83ab10141f481a702f617640968237146a1e2c2c2887903a9019e09682e9034e05ec5408ac311aa04b40ec800f00ce181455541d583aa2b1a0ffc0f309ee18040388160825b069c0bd81ff009a04b45628ac9036e125a0ffc23d044a069c0bd812d03fe149c2d98887158a179c5554225844a08f60d3812d02f62a3a112c1a702f604b40ff8a81158a17e427d8aaa843f13d405241ff834e04b40ec41f9823a39f4039815e83ef139455d41d980720034547407d89e601f20cac0370d6e056e076856e80fb02c407a86a90b96056c362807d0b22154c03f819483af0ecc053ccdf0162174405382e2839b100c0ff41c392ba03c419941a7802202c42e8828d0b5a13f423f885d056a00dc0b0807d0d6e164437681030add024605290351fa6047408c86a70372045c048826e833b0a4c0e64197880a10720c6c4070319064e3528f52831712e42e4418783a6075a0b2c16500c106060e982ec82fb187c2194159801e2f220a3c1d303b104b60e981a680a3074c0964033865e0142003c033000d04de1fd84a482470f641664011a1ca0042011c39f085900460088003174a179c001801100462f72008c011024604dc0018302826f004400180b109fa3c1c79d87eb22462db42a882988247062c008c5e70046000c10a801102fa2d42008c13709b6) (ReplayFast.packedGroup 6 0x178400c40298006074c0038a3100522934001820d14d60dec6194029800628c40db85e107f23af4538822714ea00662818094800f000c53189c516ae2f8c20381b7041a1784087834704721e3c76387910f261dac3dc87d9073a0fa41cd84ad07962eb416782d318ae2fa43168e070732142c0034011879a0d42007c4170bde010c323400b879a0902004c2d507ee24dc01a8304800708540058011000605ec0d383f700120064354803104bd00260058011000605ec0d384bd001e00a420182eb00220024005800302f6069c75e8029001e12f42ec802b141e03e40e68585145900ae005801102f6069c0d4800e8013003c014840300160044001817b034e12f4004834700b600ac41f400980520fa4007840300160044001800902f6069c25e85d9007200ac78d81a5215900e6007800b0022000c0bd81a7097a03e4244858504aa29b2014c009001600440bd81a70051004610a800b002204b4174800b0022019c09681a7001e00e4201805103b22d541f486050a0e2cdc5a9833f0781014601c800b002204b40d380090bba18147db859904a62aaa01cc00b0022019c0d38009169e2b0c5f080390b16141c5ef40398816002c267401180720b140298011151e0bbc028405380a200e400882c5080a002c8d4800b184e2812028c0390022002452d8b4f1586041c8b28be080730024005800f007201447db8455001201447db800f007200440058a0504c2289a008c00b00220bd4005801100a312f4007803908060bac007800b144e09541c640398016002452d82a5169d00ae2748a2a805304ac6c884c300f9003616a81e48013002c004800d054604b2006c009001a0ada004c37902fa037c0058029025a019c27b82e9001100a6006837900160014156812b039636446e881b10111003600590590021002e39a8215001600a401582f5167200e45ac869d001a28a406b9165000a2d3c0bd818901f234ca01ccca1005708540058029001a28a42748215001600a45a7807f007203e45ad85850bb20034015805116b217ec07c8b5b106228a409584c3090a14842d68c5880a308540058029169e00e40c883f900fe03e45ad8585001e00345148ebd0ba62dac0a5822a805708540058029169e01fc01c80f916b616141d985d9001e00345148ae50bf60fbc049883316721db429d87c116b205d435484a32086014413f812b098635fa005c06509d200ac17a800d0052014c032817b011e001407c807700aa1cd40058123050501de01591590b7a12fc37f86bd0d760034029817b011e00141d980bb009a12ac2c18054805701942748053001a01940bd80f900ee003c014808f000a0b5c39a858500562fba03bc06509d2003c029806502f60ecc03b82d905ae160c25580ed0e3901de007873500ca34dc3c787b90f16043c205800d0052014c0bd808f000a03e40a385dd041a0b5c2c2800b13a60d0418a82d107da032c0c68dfb0eba0d64003405380ca00a40068077000a12f48b2894b001e1ab40298735174901de03284e900ca01dc04b800f05ea1cd40148bdd02462e9204bc73500ca01dc0148bdd00560b5a03bc06500ee0bd4116873500520034094407780ee3284007407780ca00a416b858500ee1cd45ef40778e6a01940148ba5017201dc5864095841a0332032c095001a05ec07c808f000a06dc051858500ca003c25f86f705e5019604b800d012a05ec047800501f2028c28181b70bba083420580650469025e006809502f6023c00280f9012e028e014800d0e6a299a04ac029001a0882029c341023500a601480531cee41f401c4029842a025401480a3151e034459b40a3801a0de400280a30052025406180af05ea003a057c0950052028c0068379000a030c10a85db00a60fd42088f8f062209dc6828181015e00ac56240c3820e2aaa051c029012a003450280d11485025602983f5042a10440068029012a030c54783791f1e00140518b2c81870254014805307ea1044006837902fa3e3c00280c3001e12fc35d8bfd0dfe128427185bf0d861a940c081231589030e04a8029120a030c0c08ac48187014c1fa84111f1e0b841a0811b0d5a1dec2d9816911b21bfc0068215062204ac087817d0176030c1358314818702ec63a40958052014c1fa8215082200342ed8a05144e0de47c780051866162476388310bf6138c5fe8193001d00a6014805382020854006805320b205ec04a8aab166e0de40838004812b0034029821502f604041bc860f000a176c156800f02ca003405c810f08162a0406182b115dd014e86b800d06f2001410a84111f8a0edc0808187001e014c57a8b3707de13a42058c9705ae2e9c2c280951751014e0c3800f02020854029816590722b8a029c00d030e003c1bc80050202059402941878822061a029cd3701723b1c124805282cb00341bc8005076e04042088165001e061e04383c707a2147a0b2c0b9120a02545874101801a08542ed816520b205ec5028a171486289c0c383eb06f20014619858902021e2c7638a5f0eda21e4418912722e217ec0ba80c909c60ae20b2c00d08223f140b290d7148505960068379000a062c2ec83b721ae285c52f85850436059452e419398661e3c3dc800d21ae28dc08a818c83170edc1bc800d01f2092c50b8a2718661e2c3b6892b012a29720c4ca3b119e0f220b2c5ad0326))) (q (q (ReplayFast.packedGroup 6 0x4a41d38054829f05cc088c17901bd0336074800f080a10644ef8ec70fb2033417a806481d308b420c8131001e04ac088822f1b0103361f48c28817f440c8a78024811343fc04440bb81c60372026c04d01763f5c02680bb019a02fc17a81d8817f40d40858fd303560724188882d0212029435680e90c8e02fc0f686f70ad103f61ff840120ba072205dc0bb019b0adc02640bb809a1d8c0ec8407087601b42ef84170bde1cbc37b81090d5a02940a78fd3206a06ac085802b076603e473b84ab035200e42c18498809b02ec0e0804d019a03f40c4820b0bc612147aa878b0fa200ac04780f900da140c0d440fd817607040c480cd03b2459417a806d049a053a05dc0bb1942076205dc02b21ae0624026808f00da30cc76387d90bc2102c06681b7231605d41f781c9095a144405f404d819a03f40e0822b017a06240e4804d03b23d543c58ec70eda1f643e387c1012e00ac0d48175017e1bcc34a803900bd01360c480bd040a178c0e4916522b21aec25f86bd00da072c0fa85bb0b7a1bfc05d81f7074637048c5804d03521c440ba849e81fb033405e8189035e141c07e422ba1ae00aa07ec3ef03520de40e483a3035a00ac07e91ac835f081405e818900da07dc0d781a8840b10240c441af831202f403681af0bc21a048c5878b02ea1db4102892b03b20bd40a74205831202f403686811d8e1f64015892b029e06bc3798695017e025c0e483ad03963caa06cc11100a501e61fc805f013603641098fd3206a105c03c8109002e3e8c102415f87d20fb40a3405f801e072405e83a307d20adc02f818880f33f4c03c9034829701541f380de823f044408981d0811b014c0bd808d02b1047605a8132820b1274416406580aa0d34033404380ca010a069c1051aca08ac069814a816713f4059808302be1b24365811f023a0d4c1b8423986220d0c1448cc68287050c1f041fb80a6399406f41b587620b741e181fb19f606d46e04237839208ce007805481b709cc7da804b02c1035e00383130009034e06981c101b60332069c0d701a6039a117c159068e01520bcc17902e108ae06a80d70205088e1a0822283db07b40e481d9068602fa114c27f02b1089e06380d50185076e2848ac2831f1004051840b0315007600e85e90b9a076c0c7839313a1040e7d78102844b36946a38f451ec5088e1a281228443014c08a8158843b073408a81ea843701f41dd42178c9e1b2a10ac27f0145080e1e78d1884031bfc375871683fb0afc03a41f78bc206bc1aa40038006163a030c00300c107d60018cc083e3000c67a41ef800633a20f6c00306c907ae0018a9883cb000c55a41d9800629620eac003174507460018b4c839b000c56041c9800629aa0e0c00314e106ee00187368373000c5ff41a9800629d20d3c00316cd06960018bf6833f000c5ec419b80062da20cbc003164d06560018bf88327000c576419180062d920c5c00316bd06260018a30830f000c569418180062fca0bdc00317d105ce0018aca82e3000c5f5416d80062fb20b4c00315b905960018a86829f000c526414b80062eea0a3c003176905060018aa6825b000c5cc412980062e1a093c00316f9048e0018b728237000c599410780062e3a081c00315fd04060018b1c81cf000c59140df80062c52068c003164903360018a1e8197000c5cb40c780062bc2061c003172502fe0018a3e817b000c50640b980062f52057c003161502ae0018bda8147000c5e8409f8d4e409204ec0bf029e3f8204bc3e906860e9c0cb409384fe06dc6ed40919c1e11f46b34089879a412a040c131004a001c1d78435032200141ae913d0836039c1948465013a07f203fc05500fb000c875807d20822c540018b5717da02042d38c330f161db40ca8003175a24ac5f482e902b201fc1d4408180062fb45f58081175a18140dc40818006140c2f08c330f221e4c3168be905d210a40ac407f80060e7c0b88cf480fb024413640779d12154474d40358006298c013c007000a167c01a8003004e2f8a008c007000a460c008917e804f001c002859f006a001c0028899004a0cec8b283ff007206641cf802700a5019e0018bac80cb000c64f405b9aae3a740a08d6e80ab000c5f140398072000c17c405380062d5a028c0032071010e0018bb51e2229aa01cc00314d6293419f8a58805f0fec4aa8329060900960038005004a107c16a841b07f6167c01c81031dd60c1c0738043077201440178127051d014622f809f0925010e003800508b202aa01cc007000a0fec2cf8039008606140fa848d0452119c194404388360fec75a822308de123201cc007000a009420d82d507f6089c2cf84590156039c0b6819e804b001c0028705004900d62f28608804b001c00284370256001c002841b010211942cf848d22ea0fec75a8467004900ae0018a62804f277c76383e9189900960c78185018d001e0158191000e0ecc01a913d207e3b442d9802508263b347e08d30804b00d4015913d207e00947a080390766001c0c883f90aa6074470f82011f82011c0138e6880730ecc1af8c4a806b0bd4003402b83e2001c1ef800317c6298c17a8763010e2eb45ab8cf51f5a1a3a014c3b90e3d001e2d58003000e056452c800f800602f2003d0e5000e31fc003800314c605cc0078be90f5e2eb2003c00303a6001c05e80288033) (ReplayFast.packedGroup 6 0x35147018f770c2100be13182d505c20a4c00684f105760a146fa802f182a1a9c7c98de900d500ce000808100be01a416582cd008a31bc1a986c30d6a00ca034c08d00a90116416805c808313f427c8001001a0194238846b008211d401f887b0e3a011413282bd00d2029402e4069914a0372022ccff050e0a72020c0a1015a0204170829303fa0b046fa802f048e058c0208e8f1b323a947518069036601143ca83ab0fc2043433740418c22211c4228f370fc206cc6cb8ea100823a2a035ce191c220824308406589f2003427e806b016a017c032406b89f2003427e800109e201d4030805f00d501d627c800d09fa01d481a805c80eb0a1c2d683b910f6094405d403f801a13f427c800109e20fec1fb803f00ca01d408e82fd224101d61fb83fb00020184035cd45026607dc6d1814f03c6168c8374065852602d4238847508d602b47088e171c2638646c0806b0eea1984422900f1eda368c22e8fb10ab636fa01fc4f109f20fec1f18293001a13f400084e302160194042847108ea11ac04e8e111c2e384c6b2814d1c3200fc31e87750cc21da44238ebf10f23c2c226872880cb0fec27c84fd09e201941dc804c80cb0b2c16690c305fe1b0a02ec001009f04ac08f8d80801b13e427e8001000e00341a38159001a13f427c80010832001c02784f1019e0194009c3fb01790036027805d1cca13e427e800700260004278817b00a63b9c3c587f70b8a019c0068159068a183c094400d9cca103400683f5081a237c09b8f8480bb13e427e8236809f13f427c84f10002021c026c001000e0184023c04d01bd010e000812b023e35d2009c4fd09f2000400986bb0086416409340438c1e004a01ec1d1068a046a01cc0cd03a1005635f8647105a029413290210e1e0b1c2388658802713f427c80150026000200ac4f909fa001a009c6bb045d002600484f9016e00540d381ef0262001c0098e851a8e00242788061002f022c09440138262001c00a804305c2069c0f78009002600e400b8d67012204fc238847520a208947168e251c563ffc6fb401783de068407d804f011e01840d589290b2a005a01cc01302620fec07b8d210121005605b813103da010c16a81a703de00241888131038a360c09c81351a8e359c23584751a2e011c68f8e271c5a38ac6e0807500ba19842ad8e0508ba12bc8504009834e3ebc0f78009016e360c09e8e2880133ebc05b81a7001206847d781ef007900260d38faf03de010c09881ed00123a1405b8038801307bc09880150026415400483bb200900f601e8e28816f04c404381ce807b00f42718c94807b051401e808703de351a01ec0b7035200f205bc1451a8e16a40dc403d807a018404385ad09c6076466d837d0e3a13d401b8156807b04f409881d303aa06e40e485a9007a076407780b71d0a01cc6ba81df1b110766098889b146500f60ea81b90b520514271813b192a00f404741d583aa074c2719005027a06846c141d5828a351a0e7c007077507260ed81c78746076c1d28b7e8373021c0f741a983ce12c447741a79f5e021a093c223024e0d2c0ea4087a1ca04c4003822f0262001c04382f500850676023804b0405027e04f80a4833301340fd418d9a5237aa0c2c107031a05020bbc1a7033e032c0dc85e102ed04560d281a70c0606e2037c5df041a17d408a818500dd06360968603023506260e88603015506163c5878f0fa21ee4269818c82ef06dc1ad84ac82df051c0c082c90145055e36a85ae80373f4c0848647206a03a400d408987ae0f3404441498002048e00780de81ab032406a40958bc6025206bc12501ad010e0988042803b061400e407d883201f207ec4190069009e098802681d315c416140d589e20ae2019c3fb006502f63b1825e80b73ebc21d805b017a00040ab85eb22b203a402940b18346053c6b9405ba2ca016a046c3a302e5016e21d805b02ae014a02dc15702b210ec02d81570bd61c144a5833b0a0e181435683cd07ae178c08a8f550f1e1d340bd808d090a138c27084f508b637a4811405b82ae0de402a815700ce016c05882d1067e10ec0ab894b0d5a03540298221038d03564b781ea80b7016c1dc81988163055c0ac405b82ae056405e805b0b3e33b40ab87050e3a1c5405882751aa604a205ec37902ae015202dc15706f20eec0948157054e0a2c0ce4003800607541a181228073016c01c8d34807b00f40b78d3a811f081c0e7806080db072c0fa8de4809b01340078409080e014c3b18158809b003c03680530bde023c0ac83ef009a1dec35686b3022603f403380bd02f6356c06a84e707ba1e0c19c85df0ed60d140b68149025205dc042830e817b0134007806d00a6023c0ac85ef0ef61ab408980fd017a019a07ec3410fad02f6007806d00a613c410f408f801e01b43b1805280db0134628878b0eda003c82c916f00cd01360078055009a0334029404d83a6135a01cc145027e35c2015c17902e5001e007800180021bdc3238189005608ac25f81d90256045401c808f000d00e60e4802b017a017c1d181ed0762360a000c02b21ae00ac000800700da03f402f804d0ec620b40f682dd0071013605e802b009a06a40c440018e0a00020d4cc3513ca06a2003c04d000e01b2102c3b11bc107de7f9900c83831a8c35986c6835f0eec6a341ab8346053c0308da502f3)) (q (ReplayFast.packedGroup 6 0x51c0838503067a01ba00ec05b02ba007483a8069003200442bb805502b2014c1d48066803b016c008801d002e07d40e58020803b016c03e90e500a9006600e801f00320e7c034825d03dd0066008805b05ea181400e8017003e00940c781cb03ea008c00c81a507d20d0c08a40198032062c0cd819107d20d0c28185df095a321c26340198bc608d476387d9012e0062011c0230022016c17a8605003a005c00f802503ea00b40188034804b00940514031806200660ca8019030100d617a81f5023606d40294031887a00cc0188099025a1eb4061403182da1eb40bd402d803a0bd402d801103ea032c0da81708047004417a801f003a005c302805b039607d448e802301e200946df83430106248a012c0ab033e07443d680b88047016c48e83e90b06004417a818f002e072c0fa80331b7e008413c817712460f141a180aa8043068c0888d9a803f007400b82f50022016c0e581f5082241d482e817d0046402c01981a302220a2c6cf81e918d6367414f8922803b070c872805b0c0a075c03f401b8382004e13886c88023005415b8fd3206a004c00a8001000e009c01985ef082e084c3b1864718ee083c66e80e9018a00fc00f85d50022056200ad0350232191c7e980e902121acc2f78213002a002c08486b7093a02941a780b2802b08fc016401381e608fc73285ef0426175400d40118622086400886a923a204c400386a9013e3de2008c131000e047c09580b1010e3602005c00b0022004c0318006802700440058e65002600ac00e8ebd00ca005200fc5ef0b8d007600580110026007473283ba803b002c732801100020024009802b1c1d004e73281e10069004602b800b8026007c05f85e90b9a004400e885f1d6a03ac07081170015007e0098e65004a00c400f80650001007e0098e65006200040928129003e386c033869d02f5007e89881051ed5004e7d78013000e007c032806a80273ebc732801300120124030401380c2004c010404982f20052010ce650776071c707401380263ebc0004013802603c4032802100e6090a010c01301e2012404280eb00ca038401080731f9900862e68eb502d608ec0104065893a0192024c01300c201c4078849d009201960018064809339942e68075009101c60308e65000201c4024c1c7035d004e7d78e6500920004004800d00263852024c0611cca1274024801f02f201940018014809317a42e6906b10be27441e6811902d6012488a4075834205541218fcd03e63ad2039c151052101c603880730c0e347c42f40718bd23f341208071079a3482035ce6500f101967328147020e1274051833d00aa049403c4025803e035c012401f813604a404d849d037a0abc8438e65003e0eec02a823902b1017e364812f08f5016630f81fe80a3000c0518147067a041a019c05f0326052402c810300b6065c0db860500b6065c02c810305ea02bc02f81930292014407380950066217428184f503821adc0ad80d080bf016408180510066087a02cc05b01be01640c98197036e014408083e500be05940e583a30c0637041a483b1018d017e091805d82ba000202cc1230002127405781090c8e016c05286ad0d6e1bdc0cb80df00b20d3c0b280c70362054a028d0d701bd013600686ca808b005c8958060802f005c02281e500a20174208804c80bb061c0b981cd067e0fb416881eb00b605a410681cb03ea08742fa838b1af208148a180930281014603082e90095013682e81728097001c0b94045802e0bd40308045079a0f5c0b990e1000d01160308605039a000409580452016050468288ae808b07ac000810f0b42061a01fc21307fa050a00bc061047e0ada00ac3bb1c1d004e273817a801b13c4022806109f213f400380010026005400684e3007e399400b80d900a6053420481ad046100fe00984f1008a018427c84fd002a0034000803f009a0324113808b07e6001c7e283d7011235140258304809b004c27e84f909e20034022803f0002138c026822d1f8a0ffc20685e3023e1412026c061000e06640004045a1ca004e27e80330422011400984f909e213f4000800d002a00cc11b8007004e0114003806100a205e48b28763000a180c029404589f213f4000800d009e005427c84fd000e13c40198001004e018400b801509f213f400384f100660004013806102f2003402283bb1aad011600a84f909fa001c0198001004e344c81a403389fa13e427880330083001c0bd403389fa13e40068033046e001c06f800700020e7c0a588750a7500ce27c84fd000e005400681f11c1d005627e84f909e200cc00a800d007f034c000403389f213f400384f90c1e015427884f909fa000400a860f0062019c000806908021e9c3ed87f70b8a05ea018c00f004d00563078014805f18440dd88251095005627884fd09f200fc01780150066001c01840338066098c054804c8063010427c84fd007e13c4018801505aa00bc0068f73008a317c80f86d9065a0f82022c0611d9635146df81f503ba182a020c015005e00fc00684fd09f202d4056807100d200cc7c48f3d0582383a019c2d5082603fc3cc8361085e038c236401589fa13e4006805d002a0422017c03f09f2003427e8065008200cc017805d008a20b41634045807e019402084fd09f20034019802f00ba0994052402f85260034188802f1c32) (q (ReplayFast.packedGroup 5 0x4006800300b6070427a80ed00361ba47bf83db033a001c45e87170436015200dc4f50035004e00a80050002003400181c109ea03b42878012802b0054007800b002201440028001001a0024001805b01f21bcc0fa81cb03de01140af818d030a00746fa801f1a7a31746ed821504fe062200fc009056601b200ec00d100e44ec3a0801e802b003c005801100a2016c00c802b008a007400a401f80be059a00ec3e90012014c301816c8033016c002805c802b0154005c00f000a000400680030822417400a800b025100560be800d038213d40ad400b801e104482e800902fa004414590e500b6072c029815902da002c0334011801a2ff2007c04d000a0004006800300b6039401b8121001e004403d80150e22016200ac0050002003401b80e50ade000a008c0050002003401b800301ca1bfc2b7400f803e1bfc38b400b867a024a004c0050002002400a8c3500660fbc20b9185001a127437980f9043e016c01d80a5047e191c0608217069e1b2c23d81ef00a21d040b78401083a1f6c3b687c102ea22c42a6400980120014059800080130024006821e8013002c00280010012003c44c807e801f0014000849d001201440f8800d07763a74007807709960bda007c00500021274114812880130014000800d01b612740fc82891ed604a2003d0fd0d95001600290e5000e00147328009023e04c409590e50c1e0064007800d0276345c19a400f800a183c7328009023e04c4095803d1b01002683e800584661004007801d0262004400481f107d210743ed876d000a002c0528033056e1bbc64087c10b4e05d42a6845700810016007801d03e2016c0988005006603f41dd81f51e71001600e813100b6001400483e90802003c0f8841d0fb23b1c0088c330fb621e43b68c810f82244c0c8817501a900760108023001e0072011c05b0262003401081f503962ff402140078262001c0238018804300442d380290dc21bcc013803302960134349872911021e140df87c0803b01a402a8763021202940ac86ad02260c04033800d09e90066098804a802f3b1c2048c548023007400c80110042001c0068001002e2ff4095811f00aa36041a380388043003400c80010022021c5fe804e803b0064208905d0832000482c8fe707ea43940a781a300ce36dc6d1834b005e36ba00cc00d00070ad4001801d0032080405380e502fd0066001801d0402007c86b8018803f2ff43648037206609c200cc01100b6072c0fa800303de3702001c01d0022016c41783b1075a0ecc1cf8bfd0032057c00b805b0022007c05180030311007e008801900b607d400f80031b7d007e0c581a5032a) (ReplayFast.packedGroup 2 0xd0006183400040038b52000600080030016243a000c019002a0014000800d0006058407a8061001203c401980c9000e042c007811b1226005c3be400b800a0004006800302c2001c008800f109e216c23d847f03061b12003c003000a150c000400380260054005800f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31488 : (runProg 6 (evenMask 217) (s31488,get4 s31488 0) p31488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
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
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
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
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [12] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [12] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h27 h39 h46 h62 h63 h80 h88 h91 h100 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u127 (R u124 (R u120 Z3295 120) 124) 127)
  have good : Claims4 f s31488 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z614 u80 80),Z4735,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 (R u27 Z1554 27) 29),Z5954,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R (R Z2461 u16 16) u46 46),(R (R (R Z7410 u16 16) u80 80) u128 128),(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩⟩,⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z953 27),(R Z4908 u26 26),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6238,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),(R Z7533 u116 116),(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z295,Z4135,Z295,Z295⟩,⟨Z1140,(R Z5102 u26 26),Z1140,Z1140⟩,⟨Z2083,Z6505,Z2083,Z2083⟩,(R u124 Z3028 124)⟩,⟨⟨Z481,Z4326,Z481,Z481⟩,⟨Z1359,(R Z5343 u26 26),Z1359,Z1359⟩,⟨Z2241,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2241,Z2241⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z715,Z4768,Z715,Z715⟩,⟨(R Z1629 u16 16),Z6034,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2507 113),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3994,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z996,Z4943,Z996,Z996⟩,⟨(R Z1948 u46 46),(R (R Z6306 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2763 120),(R Z7643 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z340,Z4171,Z340,Z340⟩,⟨Z1171,Z5159,Z1171,Z1171⟩,⟨Z2145,Z6614,Z2145,Z2145⟩,(R u62 Z3169 62)⟩,⟨⟨Z507,Z4395,Z507,Z507⟩,⟨(R u27 Z1418 27),Z5425,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u100 Z2279 100),(R (R Z7188 u16 16) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z773 u80 80),Z4799,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6094,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4031,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1029,Z4974,Z1029,Z1029⟩,⟨(R u39 Z1978 39),(R Z6354 u88 88),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩,⟨⟨Z366,Z4211,Z366,Z366⟩,⟨Z1204,Z5217,Z1204,Z1204⟩,⟨Z2178,(R (R Z6779 u16 16) u80 80),Z2178,Z2178⟩,Z3323⟩,⟨⟨Z547,(R Z4447 u26 26),Z547,Z547⟩,⟨(R u29 Z1471 29),(R Z5510 u26 26),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2322 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3842,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z920,(R Z4832 u26 26),Z920,Z920⟩,⟨(R Z1817 u103 103),Z6154,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),(R Z7489 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z275,Z4087,Z275,Z275⟩,⟨Z1095,Z5059,Z1095,Z1095⟩,⟨(R u39 Z2003 39),Z6430,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2946⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4264 u26 26),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1299 93),Z5278,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2210,(R Z6889 u88 88),Z2210,Z2210⟩,Z3375⟩,⟨⟨Z579,Z4534,Z579,Z579⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5602 u26 26),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2395 45),(R Z7332 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z618,Z4742,Z618,Z618⟩,⟨(R u29 (R u27 Z1565 27) 29),Z5974,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R (R Z7417 u16 16) u80 80) u116 116),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z147,Z3930,Z147,Z147⟩,⟨(R Z983 u91 91),Z4921,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6246 u88 88),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2708 113),(R Z7567 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z299,(R Z4140 u26 26),Z299,Z299⟩,⟨(R Z1144 u88 88),Z5109,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2095 45),(R Z6546 u116 116),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u127 Z3037 127)⟩,⟨⟨Z489,Z4336,Z489,Z489⟩,⟨(R u27 Z1368 27),Z5364,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2249,(R (R Z7075 u16 16) u80 80),Z2249,Z2249⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z721 u80 80),Z4773,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6046,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2511 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z181,(R Z4000 u26 26),Z181,Z181⟩,⟨Z1000,Z4952,Z1000,Z1000⟩,⟨Z1962,(R (R Z6314 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u120 Z2776 120),(R Z7748 u116 116),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4192,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1186,Z5193,Z1186,Z1186⟩,⟨Z2152,(R Z6654 u116 116),Z2152,Z2152⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨Z511,Z4404,Z511,Z511⟩,⟨Z1450,(R Z5436 u26 26),Z1450,Z1450⟩,⟨(R u124 (R u100 Z2285 100) 124),(R (R Z7193 u16 16) u80 80),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4806,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1735 u36 36),Z6114,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2531 49),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z4052,Z247,Z247⟩,⟨(R Z1039 u116 116),(R Z4985 u26 26),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u39 Z1983 39),(R Z6378 u116 116),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128)⟩,⟨⟨(R Z375 u16 16),Z4227,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1212,Z5228,Z1212,Z1212⟩,⟨Z2184,(R (R Z6785 u16 16) u80 80),Z2184,Z2184⟩,Z3328⟩,⟨⟨Z560,(R Z4451 u26 26),Z560,Z560⟩,⟨(R u29 Z1477 29),(R Z5516 u26 26),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z925,Z4853,Z925,Z925⟩,⟨(R u100 Z1849 100),(R (R Z6173 u16 16) u80 80),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2589 49),Z7497,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z282,Z4100,Z282,Z282⟩,⟨Z1102,Z5066,Z1102,Z1102⟩,⟨(R u39 Z2039 39),(R Z6454 u88 88),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u65 Z434 65),Z4280,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,Z5298,Z1342,Z1342⟩,⟨Z2215,(R (R Z6938 u16 16) u80 80),Z2215,Z2215⟩,Z3393⟩,⟨⟨(R Z586 u16 16),Z4596,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5620 u26 26),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2412 109),(R Z7340 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4752,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5990,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2490 49),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3982,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z988 u91 91),Z4926,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1924,Z6262,Z1924,Z1924⟩,⟨(R Z2731 u125 125),(R Z7573 u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u39 Z309 39),Z4155,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1148,(R Z5120 u26 26),Z1148,Z1148⟩,⟨(R u109 Z2116 109),Z6570,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3088 124)⟩,⟨⟨Z497,(R Z4369 u26 26),Z497,Z497⟩,⟨(R u27 Z1377 27),Z5384,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2268 u36 36) u60 60),(R (R (R Z7081 u16 16) u80 80) u128 128),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,Z3465⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R Z745 u16 16),Z4779,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1659,Z6062,Z1659,Z1659⟩,⟨(R u113 Z2517 113),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u100 Z185 100),Z4014,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1004,Z4959,Z1004,Z1004⟩,⟨Z1969,(R (R (R Z6326 u16 16) u80 80) u116 116),Z1969,Z1969⟩,(R u39 Z2806 39)⟩,⟨⟨Z353,Z4198,Z353,Z353⟩,⟨Z1193,Z5202,Z1193,Z1193⟩,⟨(R Z2159 u46 46),Z6694,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u27 Z522 27),(R Z4434 u26 26),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u124 Z1454 124),Z5457,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z7197 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4815,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1750 100),(R Z6122 u88 88),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2555 113),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z260,Z4066,Z260,Z260⟩,⟨(R u29 Z1044 29),Z5006,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1990 39),Z6394,(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u49 Z2902 49)⟩,⟨⟨Z383,Z4234,Z383,Z383⟩,⟨(R Z1224 u56 56),(R Z5238 u26 26),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2188,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2188,Z2188⟩,Z3339⟩,⟨⟨(R Z564 u91 91),Z4520,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1486 93),Z5537,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z929,Z4871,Z929,Z929⟩,⟨(R u100 Z1857 100),(R Z6186 u88 88),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2614 113),(R Z7505 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z287,Z4123,Z287,Z287⟩,⟨Z1108,Z5083,Z1108,Z1108⟩,⟨(R u120 (R u100 Z2068 100) 120),(R (R Z6470 u88 88) u116 116),(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u65 Z447 65),Z4294,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,Z5318,Z1349,Z1349⟩,⟨Z2231,Z6984,Z2231,Z2231⟩,Z3412⟩,⟨⟨(R Z591 u16 16),Z4603,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1527 93),Z5719,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,(R Z7382 u128 128),Z2435,Z2435⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z671,Z4757,Z671,Z671⟩,⟨Z1606,Z6014,Z1606,Z1606⟩,⟨(R u49 Z2502 49),(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z173,Z3988,Z173,Z173⟩,⟨Z992,Z4932,Z992,Z992⟩,⟨Z1940,(R Z6289 u128 128),Z1940,Z1940⟩,⟨(R u62 Z2751 62),(R Z7604 u128 128),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z328,Z4166,Z328,Z328⟩,⟨Z1158,Z5141,Z1158,Z1158⟩,⟨Z2136,Z6586,Z2136,Z2136⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z502,Z4379,Z502,Z502⟩,⟨(R u27 Z1383 27),Z5403,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨Z2272,(R (R Z7112 u88 88) u116 116),Z2272,Z2272⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z750,Z4788,Z750,Z750⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6078 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4025,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1009,Z4968,Z1009,Z1009⟩,⟨Z1973,(R (R Z6342 u16 16) u80 80),Z1973,Z1973⟩,(R u120 Z2820 120)⟩,⟨⟨Z359,(R Z4203 u26 26),Z359,Z359⟩,⟨(R Z1198 u88 88),Z5211,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2170,(R (R Z6749 u16 16) u80 80),Z2170,Z2170⟩,Z3317⟩,⟨⟨Z539,(R Z4442 u26 26),Z539,Z539⟩,⟨(R u124 Z1459 124),Z5475,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2317 109),(R Z7203 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z905 u26 26),Z4821,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1763,Z6141,Z1763,Z1763⟩,⟨(R Z2574 u116 116),(R (R Z7484 u16 16) u80 80),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z265,(R Z4072 u26 26),Z265,Z265⟩,⟨(R u93 Z1077 93),Z5024,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1998 39),Z6418,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z401 u80 80),Z4256,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 (R u27 Z1266 27) 29),Z5259,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨Z2197,(R (R Z6823 u88 88) u116 116),Z2197,Z2197⟩,Z3357⟩,⟨⟨Z569,Z4529,Z569,Z569⟩,⟨(R u93 Z1491 93),Z5567,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),(R Z7314 u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z933,Z4904,Z933,Z933⟩,⟨(R u100 Z1866 100),(R Z6210 u116 116),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R Z7510 u88 88),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z291,Z4128,Z291,Z291⟩,⟨Z1119,Z5093,Z1119,Z1119⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z6486 u88 88),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,(R u27 Z3015 27)⟩,⟨⟨Z472,Z4316,Z472,Z472⟩,⟨Z1355,Z5333,Z1355,Z1355⟩,⟨Z2237,(R Z7056 u88 88),Z2237,Z2237⟩,Z3433⟩,⟨⟨Z599,Z4656,Z599,Z599⟩,⟨(R u93 Z1532 93),Z5738,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2456 u46 46),(R (R Z7402 u16 16) u80 80),(R Z2456 u46 46),(R Z2456 u46 46)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3684,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z615,Z4737,Z615,Z615⟩,⟨(R u29 Z1555 29),Z5958,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2466,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2466,Z2466⟩⟩,⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z959,Z4910,Z959,Z959⟩,⟨Z1871,Z6241,Z1871,Z1871⟩,⟨(R (R (R Z2654 u36 36) u56 56) u60 60),(R Z7546 u116 116),(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z2654 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z296,Z4136,Z296,Z296⟩,⟨Z1141,Z5104,Z1141,Z1141⟩,⟨(R u45 Z2084 45),Z6518,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 (R u124 Z3030 124) 127)⟩,⟨⟨(R Z483 u26 26),Z4327,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u27 Z1362 27),(R Z5345 u26 26),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2242,(R (R Z7071 u16 16) u80 80),Z2242,Z2242⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z718 u80 80),Z4769,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1630 u16 16),Z6038,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2508 113),(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z178,Z3996,Z178,Z178⟩,⟨Z997,Z4945,Z997,Z997⟩,⟨(R Z1949 u46 46),(R (R Z6309 u16 16) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2764 120),(R (R Z7646 u88 88) u116 116),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z343,Z4172,Z343,Z343⟩,⟨Z1172,Z5160,Z1172,Z1172⟩,⟨Z2146,(R Z6630 u116 116),Z2146,Z2146⟩,(R u62 (R (R Z3179 u46 46) u61 61) 62)⟩,⟨⟨Z508,Z4399,Z508,Z508⟩,⟨(R u27 Z1419 27),Z5426,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u124 (R u100 Z2282 100) 124),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z774 u80 80),(R Z4800 u26 26),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1712,Z6102,Z1712,Z1712⟩,⟨(R u49 Z2528 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4032,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1036 u88 88),(R Z4980 u26 26),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u39 Z1980 39),Z6362,(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128)⟩,⟨⟨Z369,Z4212,Z369,Z369⟩,⟨Z1206,(R Z5222 u26 26),Z1206,Z1206⟩,⟨Z2179,(R (R Z6780 u16 16) u80 80),Z2179,Z2179⟩,Z3324⟩,⟨⟨Z551,(R Z4448 u26 26),Z551,Z551⟩,⟨(R u29 Z1473 29),(R Z5512 u26 26),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3843,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z921,(R Z4833 u26 26),Z921,Z921⟩,⟨(R u100 Z1845 100),Z6158,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2579 49),Z7490,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z276,Z4088,Z276,Z276⟩,⟨Z1096,(R Z5060 u26 26),Z1096,Z1096⟩,⟨Z2030,Z6434,Z2030,Z2030⟩,(R u62 Z2952 62)⟩,⟨⟨Z406,Z4270,Z406,Z406⟩,⟨(R Z1304 u91 91),Z5279,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2211,(R (R Z6917 u16 16) u80 80),Z2211,Z2211⟩,Z3378⟩,⟨⟨Z580,Z4535,Z580,Z580⟩,⟨Z1500,(R Z5603 u26 26),Z1500,Z1500⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7336 u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4745,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),Z5978,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7421 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z158,Z3976,Z158,Z158⟩,⟨(R Z984 u91 91),Z4922,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u109 Z1905 109),Z6254,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),(R Z7568 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z4146,Z300,Z300⟩,⟨(R Z1145 u88 88),Z5110,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2096 45),Z6550,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u127 Z3042 127)⟩,⟨⟨Z491,Z4350,Z491,Z491⟩,⟨(R u27 Z1369 27),Z5366,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2255,(R (R (R Z7076 u16 16) u80 80) u116 116),Z2255,Z2255⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z722,Z4775,Z722,Z722⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6050,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2513 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u100 Z182 100),Z4006,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1001,(R Z4953 u26 26),Z1001,Z1001⟩,⟨Z1963,(R (R Z6318 u16 16) u80 80),Z1963,Z1963⟩,⟨(R Z2785 u126 126),(R Z7781 u128 128),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z350 u103 103),Z4194,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1190,Z5194,Z1190,Z1190⟩,⟨Z2156,(R Z6658 u116 116),Z2156,Z2156⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z512,(R Z4426 u26 26),Z512,Z512⟩,⟨Z1451,(R Z5437 u26 26),Z1451,Z1451⟩,⟨(R u124 Z2287 124),(R (R Z7194 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3797,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4807,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1736 u36 36),Z6117,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2532 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z250,Z4055,Z250,Z250⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z4986 u26 26),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u39 Z1984 39),Z6382,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128)⟩,⟨⟨(R Z377 u16 16),Z4228,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1213,Z5229,Z1213,Z1213⟩,⟨Z2185,(R (R Z6786 u16 16) u80 80),Z2185,Z2185⟩,Z3333⟩,⟨⟨(R Z561 u91 91),(R Z4452 u26 26),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5533,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2357 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3850,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z926,Z4854,Z926,Z926⟩,⟨(R u100 Z1851 100),(R (R Z6174 u16 16) u80 80),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2591 49),(R Z7501 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z284,Z4103,Z284,Z284⟩,⟨Z1105,Z5067,Z1105,Z1105⟩,⟨Z2045,(R Z6458 u88 88),Z2045,Z2045⟩,(R u124 Z2976 124)⟩,⟨⟨(R u65 Z440 65),Z4287,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,Z5313,Z1345,Z1345⟩,⟨Z2223,(R (R Z6944 u16 16) u80 80),Z2223,Z2223⟩,Z3395⟩,⟨⟨(R Z587 u16 16),Z4597,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5633 u26 26),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7342 u88 88) u128 128),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4753,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),Z5994,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2493 49),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z166 u36 36),Z3983,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z989,Z4928,Z989,Z989⟩,⟨Z1931,(R Z6270 u116 116),Z1931,Z1931⟩,⟨Z2734,(R Z7582 u116 116),Z2734,Z2734⟩⟩,⟨⟨(R u39 Z310 39),Z4156,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1149,(R Z5121 u26 26),Z1149,Z1149⟩,⟨(R u109 Z2121 109),Z6574,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3094 124)⟩,⟨⟨Z498,(R Z4370 u26 26),Z498,Z498⟩,⟨(R u27 Z1380 27),Z5385,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2269,(R Z7095 u88 88),Z2269,Z2269⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z746 u16 16),Z4784,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6066,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u100 Z186 100),Z4015,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1005,Z4960,Z1005,Z1005⟩,⟨Z1970,(R (R Z6330 u16 16) u80 80),Z1970,Z1970⟩,(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨Z354,Z4199,Z354,Z354⟩,⟨(R Z1195 u88 88),Z5203,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2161 u46 46),(R (R Z6716 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u27 Z524 27),(R Z4435 u26 26),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u124 Z1455 124),Z5458,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2313 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4817,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1752 100),Z6130,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2556 113),(R (R (R (R Z7478 u16 16) u80 80) u116 116) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z261,Z4068,Z261,Z261⟩,⟨(R u29 Z1056 29),Z5007,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u39 Z1993 39),(R Z6402 u88 88),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R Z2916 u61 61)⟩,⟨⟨Z386,Z4235,Z386,Z386⟩,⟨(R Z1225 u56 56),(R Z5240 u26 26),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2189,(R Z6794 u88 88),Z2189,Z2189⟩,Z3351⟩,⟨⟨Z565,Z4525,Z565,Z565⟩,⟨(R u93 Z1487 93),Z5553,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2364 109),Z7307,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z930,Z4883,Z930,Z930⟩,⟨(R u100 Z1859 100),Z6194,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2615 113),(R (R Z7506 u88 88) u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z288,Z4124,Z288,Z288⟩,⟨Z1111,Z5088,Z1111,Z1111⟩,⟨(R u100 Z2069 100),(R Z6474 u88 88),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u124 Z2988 124)⟩,⟨⟨Z455,Z4295,Z455,Z455⟩,⟨Z1351,Z5322,Z1351,Z1351⟩,⟨Z2233,(R (R Z7038 u16 16) u80 80),Z2233,Z2233⟩,Z3413⟩,⟨⟨Z593,Z4604,Z593,Z593⟩,⟨(R u93 Z1528 93),Z5720,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2440,(R (R Z7398 u16 16) u80 80),Z2440,Z2440⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z4759,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1624,Z6018,Z1624,Z1624⟩,⟨(R u49 Z2504 49),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3990,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z993,Z4937,Z993,Z993⟩,⟨Z1943,(R (R Z6294 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u62 Z2752 62),(R Z7634 u88 88),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z329,Z4167,Z329,Z329⟩,⟨Z1167,Z5142,Z1167,Z1167⟩,⟨Z2138,Z6590,Z2138,Z2138⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨Z503,Z4380,Z503,Z503⟩,⟨(R u27 Z1384 27),(R Z5418 u26 26),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u124 (R u100 Z2276 100) 124),(R (R Z7173 u16 16) u80 80),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z767,Z4790,Z767,Z767⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6082,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4027,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1017,Z4970,Z1017,Z1017⟩,⟨Z1974,(R (R (R Z6345 u16 16) u80 80) u128 128),Z1974,Z1974⟩,(R u127 (R u120 Z2822 120) 127)⟩,⟨⟨Z360,(R Z4204 u26 26),Z360,Z360⟩,⟨(R Z1199 u88 88),Z5213,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2175,(R (R Z6764 u16 16) u80 80),Z2175,Z2175⟩,Z3318⟩,⟨⟨Z542,(R Z4443 u26 26),Z542,Z542⟩,⟨(R Z1460 u91 91),Z5476,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2318 109),Z7265,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3542⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨Z906,(R Z4827 u26 26),Z906,Z906⟩,⟨Z1765,Z6142,Z1765,Z1765⟩,⟨Z2575,(R (R (R Z7485 u16 16) u80 80) u128 128),Z2575,Z2575⟩⟩,⟨⟨Z267,Z4078,Z267,Z267⟩,⟨(R u93 Z1082 93),Z5036,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1999 39),Z6421,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z402 u88 88),Z4258,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5261,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨Z2198,(R Z6824 u88 88),Z2198,Z2198⟩,Z3359⟩,⟨⟨Z573,Z4531,Z573,Z573⟩,⟨(R u93 Z1493 93),Z5572,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7320 u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z934,Z4905,Z934,Z934⟩,⟨(R (R u100 Z1867 100) u116 116),Z6218,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7511 u88 88) u128 128),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z292,Z4130,Z292,Z292⟩,⟨Z1128,Z5095,Z1128,Z1128⟩,⟨(R u100 Z2074 100),Z6494,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u27 Z3019 27)⟩,⟨⟨Z474,(R Z4318 u26 26),Z474,Z474⟩,⟨Z1356,Z5334,Z1356,Z1356⟩,⟨Z2238,Z7061,Z2238,Z2238⟩,Z3434⟩,⟨⟨Z601,Z4675,Z601,Z601⟩,⟨(R u93 Z1534 93),Z5796,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7403 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3686,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z616 u80 80),(R Z4738 u26 26),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1556 29),Z5962,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2472,(R (R Z7412 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z968,Z4912,Z968,Z968⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6242,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2681,(R Z7553 u116 116),Z2681,Z2681⟩⟩,⟨⟨Z297,(R Z4138 u26 26),Z297,Z297⟩,⟨(R Z1142 u88 88),Z5106,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2089 45),Z6534,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u127 (R u124 Z3031 124) 127)⟩,⟨⟨Z486,Z4328,Z486,Z486⟩,⟨(R u27 Z1363 27),(R Z5346 u26 26),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2243,(R (R Z7072 u16 16) u80 80),Z2243,Z2243⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z719 u80 80),Z4770,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1631 u16 16),(R (R Z6041 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2509 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z179,(R Z3998 u26 26),Z179,Z179⟩,⟨Z998,Z4946,Z998,Z998⟩,⟨Z1957,(R (R Z6310 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u120 Z2772 120),(R (R Z7654 u88 88) u116 116),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z347,Z4190,Z347,Z347⟩,⟨Z1173,Z5173,Z1173,Z1173⟩,⟨Z2150,Z6638,Z2150,Z2150⟩,(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩,⟨⟨Z509,Z4402,Z509,Z509⟩,⟨(R u27 Z1421 27),(R Z5432 u26 26),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u100 Z2283 100),(R (R Z7191 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z776,Z4802,Z776,Z776⟩,⟨(R Z1733 u36 36),Z6106,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2529 49),(R (R (R Z7462 u16 16) u80 80) u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4050,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z4982 u26 26),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u39 Z1981 39),Z6366,(R u39 Z1981 39),(R u39 Z1981 39)⟩,(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩,⟨⟨Z372,Z4219,Z372,Z372⟩,⟨Z1207,Z5224,Z1207,Z1207⟩,⟨Z2182,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2182,Z2182⟩,Z3325⟩,⟨⟨Z556,(R Z4449 u26 26),Z556,Z556⟩,⟨(R u29 Z1474 29),(R Z5514 u26 26),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3845,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z922,Z4850,Z922,Z922⟩,⟨(R u100 Z1846 100),Z6162,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2587 49),Z7492,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z277,Z4095,Z277,Z277⟩,⟨Z1098,Z5062,Z1098,Z1098⟩,⟨(R u39 Z2032 39),Z6438,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u62 Z2963 62)⟩,⟨⟨(R u1 Z408 1),Z4272,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,Z5280,Z1335,Z1335⟩,⟨Z2212,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2212,Z2212⟩,Z3382⟩,⟨⟨Z581,Z4536,Z581,Z581⟩,⟨(R u29 Z1502 29),(R Z5618 u26 26),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R (R Z7337 u88 88) u116 116),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4746,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1581 93),(R Z5982 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R (R Z7422 u16 16) u80 80) u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z162,Z3979,Z162,Z162⟩,⟨Z985,Z4923,Z985,Z985⟩,⟨(R u109 Z1906 109),Z6258,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),(R Z7571 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z303,Z4147,Z303,Z303⟩,⟨Z1146,(R Z5116 u26 26),Z1146,Z1146⟩,⟨(R u109 Z2110 109),Z6554,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3081 124)⟩,⟨⟨Z492,Z4351,Z492,Z492⟩,⟨(R u27 Z1370 27),Z5367,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z7077 u16 16) u80 80),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z724,Z4777,Z724,Z724⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z6054 u88 88),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2514 113),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u100 Z183 100),Z4007,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1002,Z4955,Z1002,Z1002⟩,⟨Z1966,(R (R Z6321 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2787,(R Z7793 u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z351 u103 103),Z4195,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1191,(R Z5195 u26 26),Z1191,Z1191⟩,⟨(R Z2157 u46 46),(R Z6666 u116 116),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u27 Z518 27),(R Z4427 u26 26),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u124 Z1452 124),(R Z5438 u26 26),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u100 Z2288 100) 124),(R (R Z7195 u16 16) u80 80),(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4808,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1737,Z6118,Z1737,Z1737⟩,⟨(R u113 Z2553 113),(R (R (R Z7473 u16 16) u80 80) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z251,Z4056,Z251,Z251⟩,⟨(R (R Z1041 u88 88) u116 116),Z5003,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u39 Z1987 39),Z6386,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z378 u16 16),Z4231,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1215,Z5230,Z1215,Z1215⟩,⟨Z2186,(R (R (R Z6787 u16 16) u80 80) u116 116),Z2186,Z2186⟩,Z3335⟩,⟨⟨(R Z562 u91 91),Z4518,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1484 93),Z5535,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),(R (R Z7304 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3852,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z927,Z4869,Z927,Z927⟩,⟨(R u100 Z1853 100),Z6178,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2612 113),(R Z7502 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z285,Z4104,Z285,Z285⟩,⟨Z1106,Z5068,Z1106,Z1106⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z6462 u88 88),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,Z2982⟩,⟨⟨(R u65 Z441 65),Z4288,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,(R Z5314 u26 26),Z1347,Z1347⟩,⟨Z2224,(R (R (R Z6945 u16 16) u80 80) u128 128),Z2224,Z2224⟩,Z3397⟩,⟨⟨(R Z588 u16 16),Z4599,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5638 u26 26),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2421 109),(R Z7352 u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4754,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6006 u116 116),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2497 49),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3984,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z990,Z4930,Z990,Z990⟩,⟨Z1936,Z6278,Z1936,Z1936⟩,⟨(R u62 Z2742 62),Z7583,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u39 Z320 39),Z4163,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1154,(R Z5122 u26 26),Z1154,Z1154⟩,⟨(R u109 Z2122 109),(R Z6578 u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩,⟨⟨Z499,(R Z4372 u26 26),Z499,Z499⟩,⟨(R u27 Z1381 27),Z5397,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u100 Z2270 100),(R Z7107 u88 88),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),Z4785,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6070,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u100 Z187 100),Z4016,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1007,Z4961,Z1007,Z1007⟩,⟨Z1971,(R (R Z6334 u16 16) u80 80),Z1971,Z1971⟩,(R u120 Z2817 120)⟩,⟨⟨Z356,Z4200,Z356,Z356⟩,⟨(R Z1196 u88 88),Z5208,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2164,Z6720,Z2164,Z2164⟩,(R u62 Z3280 62)⟩,⟨⟨(R u27 Z528 27),(R Z4436 u26 26),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u124 Z1457 124),Z5459,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2314 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4819,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1753 100),Z6134,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2557 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z262,(R Z4069 u26 26),Z262,Z262⟩,⟨(R u93 Z1070 93),Z5022,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1994 39),Z6410,(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R u113 Z2921 113)⟩,⟨⟨Z392,Z4236,Z392,Z392⟩,⟨(R Z1227 u56 56),(R Z5241 u26 26),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2191,(R Z6806 u88 88),Z2191,Z2191⟩,Z3352⟩,⟨⟨Z567,Z4527,Z567,Z567⟩,⟨(R u93 Z1489 93),Z5554,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2381 u126 126),(R Z7308 u88 88),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z931,Z4884,Z931,Z931⟩,⟨(R u100 Z1862 100),Z6198,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2616 113),(R Z7508 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z289,Z4126,Z289,Z289⟩,⟨Z1114,(R Z5089 u26 26),Z1114,Z1114⟩,⟨(R u120 Z2070 120),(R Z6478 u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R Z2997 u126 126)⟩,⟨⟨Z459,Z4296,Z459,Z459⟩,⟨Z1353,(R Z5327 u26 26),Z1353,Z1353⟩,⟨Z2235,(R (R Z7053 u16 16) u80 80),Z2235,Z2235⟩,Z3417⟩,⟨⟨Z594,Z4651,Z594,Z594⟩,⟨(R u93 Z1529 93),Z5732,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2441,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2441,Z2441⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4762,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1627 u16 16),Z6022,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2505 49),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z175,Z3991,Z175,Z175⟩,⟨Z994,(R Z4939 u26 26),Z994,Z994⟩,⟨(R Z1945 u46 46),(R (R Z6298 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2754 62),(R Z7635 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z331,Z4168,Z331,Z331⟩,⟨Z1169,Z5143,Z1169,Z1169⟩,⟨Z2139,(R Z6597 u128 128),Z2139,Z2139⟩,(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩,⟨⟨Z504,Z4386,Z504,Z504⟩,⟨(R u27 Z1385 27),Z5420,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u100 Z2277 100),Z7175,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),Z4793,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6086,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z218,Z4028,Z218,Z218⟩,⟨Z1018,Z4972,Z1018,Z1018⟩,⟨Z1975,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1975,Z1975⟩,(R u127 Z2831 127)⟩,⟨⟨Z363,Z4209,Z363,Z363⟩,⟨Z1202,Z5215,Z1202,Z1202⟩,⟨Z2176,(R Z6767 u88 88),Z2176,Z2176⟩,Z3319⟩,⟨⟨Z543,(R Z4444 u26 26),Z543,Z543⟩,⟨(R u29 Z1469 29),Z5489,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3543⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R Z907 u26 26),(R Z4829 u26 26),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1789 u36 36),(R Z6146 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2576 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z268,Z4079,Z268,Z268⟩,⟨(R u93 Z1083 93),Z5042,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z2001 39),Z6422,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4260,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1286 93),Z5262,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,Z6831,Z2199,Z2199⟩,Z3361⟩,⟨⟨Z574,Z4532,Z574,Z574⟩,⟨(R u93 Z1494 93),(R Z5599 u26 26),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z7321,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,Z4906,Z936,Z936⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z6233 u16 16) u80 80),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R Z2651 u36 36) u56 56),(R Z7516 u116 116),(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨Z293,Z4132,Z293,Z293⟩,⟨Z1138,Z5096,Z1138,Z1138⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6498,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨Z477,(R Z4319 u26 26),Z477,Z477⟩,⟨Z1357,Z5335,Z1357,Z1357⟩,⟨Z2239,(R (R Z7068 u16 16) u80 80),Z2239,Z2239⟩,Z3451⟩,⟨⟨(R Z612 u80 80),Z4676,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1552 u126 126),Z5797,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2458 u16 16) u46 46),(R (R (R Z7405 u16 16) u80 80) u116 116),(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z617 u80 80),Z4740,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 (R u27 Z1564 27) 29),(R (R Z5970 u16 16) u80 80),(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R Z2483 u80 80),(R (R Z7415 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z146,Z3890,Z146,Z146⟩,⟨Z969,Z4916,Z969,Z969⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6245 u88 88),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2682 49),Z7562,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z298,(R Z4139 u26 26),Z298,Z298⟩,⟨(R Z1143 u88 88),Z5108,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2090 45),Z6538,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u124 Z3033 124)⟩,⟨⟨Z488,Z4334,Z488,Z488⟩,⟨(R u27 Z1364 27),(R Z5347 u26 26),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2246,(R (R Z7074 u16 16) u80 80),Z2246,Z2246⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z720 u80 80),(R Z4771 u26 26),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6042 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u100 Z180 100),(R Z3999 u26 26),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z999,Z4947,Z999,Z999⟩,⟨Z1961,(R (R Z6313 u16 16) u80 80),Z1961,Z1961⟩,⟨(R u120 Z2773 120),Z7734,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z348 u103 103),Z4191,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1174,Z5178,Z1174,Z1174⟩,⟨Z2151,(R Z6649 u128 128),Z2151,Z2151⟩,(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩,⟨⟨Z510,Z4403,Z510,Z510⟩,⟨Z1430,(R Z5434 u26 26),Z1430,Z1430⟩,⟨(R u124 Z2284 124),(R (R Z7192 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4804,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1734 u36 36),(R (R Z6110 u16 16) u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2530 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z4051,Z244,Z244⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4984 u26 26),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u39 Z1982 39),Z6374,(R u39 Z1982 39),(R u39 Z1982 39)⟩,(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,⟨⟨(R Z374 u16 16),Z4220,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1209,Z5226,Z1209,Z1209⟩,⟨Z2183,(R (R Z6782 u16 16) u80 80),Z2183,Z2183⟩,Z3326⟩,⟨⟨(R Z559 u91 91),(R Z4450 u26 26),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1475 29),(R Z5515 u26 26),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7300 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3847,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z924,Z4852,Z924,Z924⟩,⟨(R u100 Z1848 100),Z6170,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2588 49),(R Z7495 u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z281,Z4099,Z281,Z281⟩,⟨Z1099,Z5064,Z1099,Z1099⟩,⟨(R u39 Z2034 39),Z6442,(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨(R u1 Z420 1),Z4278,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1336,Z5293,Z1336,Z1336⟩,⟨Z2214,(R (R Z6935 u16 16) u80 80),Z2214,Z2214⟩,Z3392⟩,⟨⟨Z585,Z4595,Z585,Z585⟩,⟨(R u29 Z1503 29),(R Z5619 u26 26),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7338 u88 88),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4751,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1582 93),Z5986,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R Z164 u36 36),Z3980,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z986 u91 91),(R Z4924 u26 26),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1920 u103 103),Z6261,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z7572 u88 88) u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z308,Z4148,Z308,Z308⟩,⟨(R Z1147 u88 88),(R Z5118 u26 26),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2115 109),(R Z6565 u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3082 124)⟩,⟨⟨Z496,Z4352,Z496,Z496⟩,⟨(R u27 Z1374 27),Z5368,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R Z7080 u16 16) u80 80),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z741,Z4778,Z741,Z741⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6058,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2516 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z184,Z4008,Z184,Z184⟩,⟨Z1003,Z4957,Z1003,Z1003⟩,⟨Z1968,(R (R Z6322 u16 16) u80 80),Z1968,Z1968⟩,(R u39 Z2803 39)⟩,⟨⟨(R Z352 u103 103),Z4196,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1192,Z5197,Z1192,Z1192⟩,⟨(R Z2158 u46 46),Z6674,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z519,(R Z4428 u26 26),Z519,Z519⟩,⟨Z1453,Z5455,Z1453,Z1453⟩,⟨(R u45 Z2306 45),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4813 u26 26),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1749 100),(R Z6121 u88 88),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2554 113),(R (R (R Z7476 u16 16) u80 80) u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z256,Z4064,Z256,Z256⟩,⟨Z1042,Z5005,Z1042,Z1042⟩,⟨(R u39 Z1989 39),Z6390,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u49 Z2901 49)⟩,⟨⟨Z380,Z4232,Z380,Z380⟩,⟨Z1218,(R Z5236 u26 26),Z1218,Z1218⟩,⟨Z2187,(R (R Z6791 u16 16) u80 80),Z2187,Z2187⟩,Z3337⟩,⟨⟨(R Z563 u91 91),Z4519,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1485 93),Z5536,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z928,Z4870,Z928,Z928⟩,⟨(R u100 Z1855 100),Z6182,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2613 113),(R Z7503 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z286,Z4122,Z286,Z286⟩,⟨Z1107,(R Z5075 u26 26),Z1107,Z1107⟩,⟨(R u100 Z2067 100),(R Z6466 u88 88),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u65 Z446 65),Z4292,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,Z5316,Z1348,Z1348⟩,⟨Z2225,(R Z6971 u88 88),Z2225,Z2225⟩,Z3399⟩,⟨⟨(R Z590 u16 16),Z4600,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5718,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7370,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4755 u26 26),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6010,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2500 49),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z172,Z3986,Z172,Z172⟩,⟨Z991,Z4931,Z991,Z991⟩,⟨Z1937,Z6282,Z1937,Z1937⟩,⟨(R u62 Z2743 62),Z7585,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z321,Z4164,Z321,Z321⟩,⟨Z1155,Z5139,Z1155,Z1155⟩,⟨Z2133,Z6582,Z2133,Z2133⟩,(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩,⟨⟨Z501,Z4378,Z501,Z501⟩,⟨(R u27 Z1382 27),Z5398,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u124 Z2271 124),(R Z7108 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z748 u16 16),(R Z4786 u26 26),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6074,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z188,Z4024,Z188,Z188⟩,⟨Z1008,(R Z4966 u26 26),Z1008,Z1008⟩,⟨Z1972,(R (R Z6341 u16 16) u80 80),Z1972,Z1972⟩,(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨Z357,(R Z4202 u26 26),Z357,Z357⟩,⟨(R Z1197 u88 88),(R Z5209 u26 26),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2166,(R (R Z6733 u16 16) u80 80),Z2166,Z2166⟩,(R (R (R Z3289 u56 56) u60 60) u63 63)⟩,⟨⟨(R u27 Z531 27),(R Z4441 u26 26),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u124 Z1458 124),Z5474,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,Z4820,Z883,Z883⟩,⟨Z1755,Z6138,Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z263,(R Z4070 u26 26),Z263,Z263⟩,⟨(R u93 Z1076 93),Z5023,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1996 39),Z6414,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4254,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1254,(R Z5242 u26 26),Z1254,Z1254⟩,⟨Z2193,(R Z6818 u88 88),Z2193,Z2193⟩,Z3353⟩,⟨⟨Z568,Z4528,Z568,Z568⟩,⟨(R u93 Z1490 93),Z5566,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z7313,Z2382,Z2382⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z932,Z4889,Z932,Z932⟩,⟨(R (R u100 Z1865 100) u116 116),Z6202,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u113 Z2617 113),(R Z7509 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,Z4127,Z290,Z290⟩,⟨Z1116,Z5091,Z1116,Z1116⟩,⟨(R u120 Z2072 120),(R Z6482 u88 88),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z2999⟩,⟨⟨Z460,Z4314,Z460,Z460⟩,⟨Z1354,Z5329,Z1354,Z1354⟩,⟨Z2236,Z7055,Z2236,Z2236⟩,Z3418⟩,⟨⟨Z595,Z4655,Z595,Z595⟩,⟨(R u93 Z1531 93),Z5733,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2452,(R (R Z7400 u16 16) u80 80),Z2452,Z2452⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4763,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1628,Z6030,Z1628,Z1628⟩,⟨(R u113 Z2506 113),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3992,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z995,Z4941,Z995,Z995⟩,⟨(R Z1946 u46 46),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2757 u56 56),(R (R Z7637 u88 88) u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z334,Z4170,Z334,Z334⟩,⟨Z1170,Z5158,Z1170,Z1170⟩,⟨Z2144,(R Z6606 u116 116),Z2144,Z2144⟩,(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩,⟨⟨Z506,Z4388,Z506,Z506⟩,⟨Z1413,Z5422,Z1413,Z1413⟩,⟨(R u124 Z2278 124),(R Z7176 u88 88),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z772 u80 80),Z4794,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6090,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4030,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,Z4973,Z1023,Z1023⟩,⟨Z1976,Z6350,Z1976,Z1976⟩,(R u120 Z2869 120)⟩,⟨⟨Z365,Z4210,Z365,Z365⟩,⟨Z1203,Z5216,Z1203,Z1203⟩,⟨Z2177,Z6772,Z2177,Z2177⟩,Z3320⟩,⟨⟨Z545,(R Z4446 u26 26),Z545,Z545⟩,⟨(R u29 Z1470 29),Z5494,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3835,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z908 u26 26),(R Z4831 u26 26),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u100 Z1800 100),Z6150,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2577 49),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z270,Z4080,Z270,Z270⟩,⟨Z1091,Z5058,Z1091,Z1091⟩,⟨(R u39 Z2002 39),(R Z6426 u116 116),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R Z2942 u125 125)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4262 u26 26),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1287 93),Z5263,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2204,(R (R Z6886 u16 16) u80 80),Z2204,Z2204⟩,Z3366⟩,⟨⟨Z575,Z4533,Z575,Z575⟩,⟨(R u93 Z1496 93),(R Z5601 u26 26),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7325,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u27 Z941 27),Z4907,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u100 Z1869 100) u116 116),(R (R Z6234 u16 16) u80 80),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R Z2652 u36 36) u60 60),Z7518,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z294,Z4134,Z294,Z294⟩,⟨Z1139,Z5097,Z1139,Z1139⟩,⟨(R u120 Z2076 120),Z6502,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u127 (R u124 Z3026 124) 127)⟩,⟨⟨(R Z480 u26 26),(R Z4320 u26 26),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1358,(R Z5341 u26 26),Z1358,Z1358⟩,⟨Z2240,(R (R Z7069 u16 16) u80 80),Z2240,Z2240⟩,Z3452⟩,⟨⟨(R Z613 u80 80),Z4734,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1553,Z5838,Z1553,Z1553⟩,⟨(R (R Z2459 u16 16) u46 46),(R (R Z7409 u16 16) u80 80),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31488 ok31488)
