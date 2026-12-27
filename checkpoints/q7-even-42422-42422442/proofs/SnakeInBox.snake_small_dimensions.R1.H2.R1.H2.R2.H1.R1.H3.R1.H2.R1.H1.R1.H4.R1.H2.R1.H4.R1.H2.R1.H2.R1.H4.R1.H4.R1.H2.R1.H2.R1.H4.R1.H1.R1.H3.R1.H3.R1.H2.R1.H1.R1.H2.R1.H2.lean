import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s39755 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 135249057988616) (lf 57349)) (node (lf 8633859947400709554314) (lf 1135019267223158860) (lf 14496170032) (lf 8633859947400709554314)) (node (lf 119310502109321) (lf 7527172400960118521908) (lf 119310502109321) (lf 119310502109321)) (node (lf 13355992209000575352874) (lf 1071941932995690510) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 13356032135) (lf 3252619) (lf 675621311187435540) (lf 13356032135)) (node (lf 16308920467) (lf 7379481348182792060968) (lf 16510550134) (lf 16308920467)) (node (lf 12544308438262509879364) (lf 9298167919530025418806) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662547) (lf 1071946881670430756) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704687637) (lf 963877534184423468) (lf 9002749780780306956310) (lf 5704687637)) (node (lf 1116994424628740264) (lf 7527082324569524437036) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8389402717) (lf 9372081006510169096264) (lf 8389402717) (lf 8389402717)) (node (lf 206716307144808) (lf 1071964473856475204) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 95119098552453) (lf 963877534855512118) (lf 1098979475154960420) (lf 95119098552453)) (node (lf 1441187619047702576) (lf 7379517380278345973806) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241477) (lf 138001058430984) (lf 15638241477) (lf 15638241477)) (node (lf 3326223) (lf 7305577260705321746440) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3457357) (lf 7305649320498383061004) (lf 1204363)) (node (lf 846771849111306380) (lf 136347495596099) (lf 108863999836230) (lf 846771849111306380)) (node (lf 44535388921925) (lf 1135006070466052148) (lf 44535388921925) (lf 44535388921925)) (node (lf 16174915757) (lf 1130512368053829652) (lf 16174915757) (lf 16174915757))) (node (node (lf 1155085) (lf 3359103) (lf 90169885884436) (lf 1155085)) (node (lf 134702591025301) (lf 8264961092519480180776) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 8265060184905422045248) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028069) (lf 138003206160422) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 118209782145171) (lf 900815587817930787) (lf 882806692101259286) (lf 118209782145171)) (node (lf 1564851) (lf 864785692092792876) (lf 1564851) (lf 1564851)) (node (lf 778327) (lf 9372026965513663807564) (lf 778327) (lf 778327)) (node (lf 2056315) (lf 1130537660177088582) (lf 2056315) (lf 2056315))) (node (node (lf 88859811084653856798556166) (lf 105564055699520) (lf 1071975469576732708) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 7527172397661583638574) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 10402988040) (lf 7986798663) (lf 7986798663)) (node (lf 3440927) (lf 7305649318299359805448) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3539287) (lf 828743704826249230) (lf 4630814725)) (node (lf 131404458746023) (lf 1080987063388209219) (lf 108864805060676) (lf 131404458746023)) (node (lf 13624729743) (lf 864791189650931766) (lf 13624729743) (lf 13624729743)) (node (lf 13503521126143666995246) (lf 747682760361295894) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3154239495) (lf 918826693899681832) (lf 118759605043220) (lf 3154239495)) (node (lf 11437512784544503480342) (lf 9298059825442386935848) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123159866687688) (lf 8855446067257749012544) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528440148023) (lf 10402529328) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 156134677839884) (lf 1135002774548742190) (lf 108861718052886) (lf 156134677839884)) (node (lf 4094074925) (lf 7896125292435443646508) (lf 4094074925) (lf 4094074925)) (node (lf 15101305049) (lf 1144050653250650196) (lf 15101305049) (lf 15101305049)) (node (lf 115457101795695841518534718) (lf 1269840) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727112241189) (lf 1144019866924638272) (lf 1071957877524906022) (lf 57727112241189)) (node (lf 12027736550504451858498) (lf 1116988373153251374) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 66528037642281) (lf 1130511268005314572) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391789) (lf 1044909887320358920) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764803079) (lf 3260771) (lf 9076536752677232869390) (lf 4764803079)) (node (lf 62126769446957) (lf 1135043456478969976) (lf 1107994367903793222) (lf 62126769446957)) (node (lf 12396716473473078755400) (lf 8855355989767643299894) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114718383) (lf 1071941933532561430) (lf 17114718383) (lf 17114718383))) (node (node (lf 10109185075051545919507) (lf 783720904101576748) (lf 1098959680724140052) (lf 10109185075051545919507)) (node (lf 9076653869361651925142) (lf 9150593959243499175976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 1008916274136907848) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 14497022107) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 352291) (lf 1008905283517022260) (lf 7305658340891777351716) (lf 352291)) (node (lf 8523358271) (lf 9371954890327439704108) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 9372081019704308629600) (lf 1892515) (lf 1892515)) (node (lf 3449251) (lf 15570526312) (lf 3449251) (lf 3449251))) (node (node (lf 128105521160357) (lf 1135017070347386952) (lf 107764488110128) (lf 128105521160357)) (node (lf 57729796874311) (lf 9372062977818008420398) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388489) (lf 698139315632504846) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506485) (lf 8560181037701221892104) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 666609713886167052) (lf 155659)) (node (lf 26941055082509) (lf 1144026463994478659) (lf 127557845188656) (lf 26941055082509)) (node (lf 972888033719779464) (lf 9298059832039456702516) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943787) (lf 698140415546802196) (lf 16040943787) (lf 16040943787))) (node (node (lf 9740205152082650513412) (lf 3424633) (lf 675621313334919188) (lf 9740205152082650513412)) (node (lf 64324987297813) (lf 8264925063722461151272) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 9372026953419035902006) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9224480056519836713138) (lf 16845668388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 98966046916740) (lf 1008913530458210348) (lf 828753600967917590) (lf 98966046916740)) (node (lf 499763) (lf 8855247897879028072492) (lf 499763) (lf 499763)) (node (lf 761941) (lf 1117004865827668044) (lf 761941) (lf 761941)) (node (lf 136905775456473) (lf 1107993270875504708) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 125905692565637) (lf 1008913531129298998) (lf 8560172045895129923620) (lf 125905692565637)) (node (lf 175926223011888) (lf 8264961095818015064110) (lf 175926223011888) (lf 175926223011888)) (node (lf 1876133) (lf 1130512367248523272) (lf 1876133) (lf 1876133)) (node (lf 3424537) (lf 9076464691784659927048) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3211601) (lf 9395634188) (lf 1597587)) (node (lf 26941189316623) (lf 139648916504660) (lf 127555697705040) (lf 26941189316623)) (node (lf 12249052440094493458500) (lf 9150548929844295155764) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16980222125) (lf 118757188919316) (lf 16980222125) (lf 16980222125))) (node (node (lf 5167489029) (lf 3473791) (lf 972868788909555732) (lf 5167489029)) (node (lf 9002857885867424759956) (lf 7379562412976084877352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 9371864829330008408128) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135043461982863588) (lf 1130534359494672422) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 117659959222418) (lf 918829992434565166) (lf 1044936278686892054) (lf 117659959222418)) (node (lf 1466539) (lf 9150449846254446313516) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 1008923970718318676) (lf 17114603743) (lf 17114603743)) (node (lf 2072827) (lf 13288562758) (lf 2072827) (lf 2072827))) (node (node (lf 96218610196615) (lf 963875879145463872) (lf 8781695104366632828964) (lf 96218610196615)) (node (lf 97926090784102505085681668) (lf 8855337970971087274030) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 1130481581190922252) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 747672308155727880) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 675618012652552206) (lf 13221568645)) (node (lf 1071952929991475342) (lf 1117015865977405536) (lf 1107993268392165444) (lf 1071952929991475342)) (node (lf 16040648847) (lf 9298023804341949300790) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735783) (lf 101165137092630) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11745222791) (lf 1008898681950502947) (lf 12349243412) (lf 11745222791)) (node (lf 105015777091735) (lf 8265060171711282511912) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354476007624) (lf 9298239982621621616704) (lf 136354476007624) (lf 136354476007624)) (node (lf 140204444672243) (lf 138004279394352) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1279072875734794252) (lf 1144009973803499566) (lf 1044953870872936470) (lf 1279072875734794252)) (node (lf 8389107757) (lf 1008900880974118956) (lf 8389107757) (lf 8389107757)) (node (lf 827427) (lf 9298167937122211463254) (lf 827427) (lf 827427)) (node (lf 1148555360443547838) (lf 130856380489838) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 26940786647049) (lf 109962102210632) (lf 107763280150566) (lf 26940786647049)) (node (lf 12027736550504384708614) (lf 8855401021365870575662) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108807751488355205487820840) (lf 137998105182220) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408175) (lf 101164197216264) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617434119) (lf 3228009) (lf 9529851918) (lf 2617434119)) (node (lf 11216124835161333678120) (lf 1144052856904466556) (lf 9076843028238220197958) (lf 11216124835161333678120)) (node (lf 1513271053890756680) (lf 963870381587464246) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856913457) (lf 1130494776941264932) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 819749693805658147) (lf 14496727060) (lf 12013723795)) (node (lf 106115288719541) (lf 9372026945722454507560) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 1144024264971288648) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968363734) (lf 130854233006190) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1400995) (lf 1116991674574110772) (lf 91270471270436) (lf 1400995)) (node (lf 516143) (lf 6715425586424339398702) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 698134917183275016) (lf 1990851) (lf 1990851)) (node (lf 3383707) (lf 1108016360619688046) (lf 3383707) (lf 3383707))) (node (node (lf 1044936279962468516) (lf 112155823800355) (lf 130854232637488) (lf 1044936279962468516)) (node (lf 44535120437257) (lf 7896026217641687826484) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 85221681004558) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424567) (lf 1098953083654373384) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 81373255860236) (lf 1138821)) (node (lf 11068316686594672508940) (lf 117653516222531) (lf 15972810800) (lf 11068316686594672508940)) (node (lf 1663051) (lf 8265060178308352278580) (lf 1663051) (lf 1663051)) (node (lf 16980467917) (lf 747682760227078164) (lf 16980467917) (lf 16980467917))) (node (node (lf 13490004101) (lf 3219847) (lf 6125057704176870785044) (lf 13490004101)) (node (lf 11363716799950764670996) (lf 810740297540993064) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12617996332616565440534) (lf 7896107289032050409536) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727597867061) (lf 138001058676774) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 188435) (lf 1135001672419401772) (lf 9076545764274534137878) (lf 188435)) (node (lf 1007679) (lf 819749695819005996) (lf 1007679) (lf 1007679)) (node (lf 15101305037) (lf 9150548943038434689100) (lf 15101305037) (lf 15101305037)) (node (lf 136905641238713) (lf 16845930564) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8412526037914533249156) (lf 1144014371850010678) (lf 107763145932836) (lf 8412526037914533249156)) (node (lf 565315) (lf 7379562416274619760686) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 138003205914632) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 7231799291609604079624) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 972886380558991372) (lf 1409359877)) (node (lf 61026049810447) (lf 1008923977362178134) (lf 1769656) (lf 61026049810447)) (node (lf 12249052440094493409292) (lf 9150593965840568942644) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1135039063197843628) (lf 1071941933398343700) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 13758472331) (lf 774711505823563816) (lf 882786895388868628) (lf 13758472331)) (node (lf 1499191) (lf 9150449844055423057960) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 1116998268757901376) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980596) (lf 1130538757541249062) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 153933104447496) (lf 95663149309998) (lf 7305793441184017317910) (lf 153933104447496)) (node (lf 2056363) (lf 900814489111822380) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 1144031961552699476) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 127553751547984) (lf 2072701) (lf 2072701))) (node (node (lf 6715398561535624495238) (lf 1080969474624847936) (lf 91264834207782) (lf 6715398561535624495238)) (node (lf 125907840344261) (lf 918829987132964910) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 698140415009931276) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 747672310303211528) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 738668407435853838) (lf 11074183301)) (node (lf 26941189365801) (lf 1144037459110920227) (lf 1098997069488488516) (lf 26941189365801)) (node (lf 130855441318030) (lf 7896107283534492270646) (lf 130855441318030) (lf 130855441318030)) (node (lf 140203907735727) (lf 1130512368188047382) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745222791) (lf 1080956280485314600) (lf 8560172037099036901396) (lf 11745222791)) (node (lf 135802102669463) (lf 1008898681950863400) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007709) (lf 9372081002112122585152) (lf 1007709) (lf 1007709)) (node (lf 140204444672215) (lf 1269808) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 157236471513110) (lf 900818892459933748) (lf 127553416003606) (lf 157236471513110)) (node (lf 16980123837) (lf 8265105209906579554348) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 9372026971011221946454) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 1769595) (lf 3187075) (lf 3187075))) (node (node (lf 10920940888539839889416) (lf 963880282359513160) (lf 118758396526630) (lf 10920940888539839889416)) (node (lf 15503909063) (lf 8855446057362144362542) (lf 15503909063) (lf 15503909063)) (node (lf 108807751488355205353373736) (lf 1130531059214909452) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211569) (lf 12349145096) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134560903) (lf 3391851) (lf 108861181181966) (lf 10134560903)) (node (lf 3691405331) (lf 7527046293573482151976) (lf 134154915053648) (lf 3691405331)) (node (lf 7718232147) (lf 1144014369366638646) (lf 7718232147) (lf 7718232147)) (node (lf 1657386792662138928) (lf 138001058660388) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 172051) (lf 878307491996762156) (lf 6125057705276382412822) (lf 172051)) (node (lf 136902151184567) (lf 7379481350381815316524) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056403) (lf 9371909869724328706120) (lf 2056403) (lf 2056403)) (node (lf 9372063017957162926262) (lf 2056376) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 24741763391493) (lf 1144021519816441908) (lf 118758262046756) (lf 24741763391493)) (node (lf 12953575599) (lf 810743596075876398) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 698140414741495816) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 16510050422) (lf 3293449) (lf 3293449))) (node (node (lf 1400875) (lf 963882483530252364) (lf 107757508788272) (lf 1400875)) (node (lf 12101532526851584983048) (lf 7379562419573154644020) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 136904835670185) (lf 882790748645785614) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391803) (lf 1071975467697684488) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 6125057699778824273932) (lf 1138823)) (node (lf 11611234445) (lf 123158389325908) (lf 118760410644548) (lf 11611234445)) (node (lf 1925323) (lf 963869282075836468) (lf 1925323) (lf 1925323)) (node (lf 16175112397) (lf 101165472841748) (lf 16175112397) (lf 16175112397))) (node (node (lf 2885804043) (lf 3441021) (lf 7305649324896429572116) (lf 2885804043)) (node (lf 103916265447573) (lf 7084369471799921393704) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748167) (lf 9298059838636526469184) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434676557187077582389300) (lf 1130512369261789222) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 712727) (lf 810743601377476654) (lf 1044917583901753366) (lf 712727)) (node (lf 1548467) (lf 9150404810258172526636) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 9150593979034708475980) (lf 6510338135) (lf 6510338135)) (node (lf 1121531563521933496) (lf 1044943975603830854) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 25841275035655) (lf 900825483422752832) (lf 9076689887159191650340) (lf 25841275035655)) (node (lf 1614019) (lf 8855301942174068244526) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1130534357481406472) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 8559964864919107715080) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 1044953870201847820) (lf 2483134469)) (node (lf 91277957943850287122169894) (lf 1135024762163740739) (lf 16510287990) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 9372026952319524274228) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929839) (lf 1130538756333289492) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112711552835717) (lf 819747502097350696) (lf 9932505108) (lf 112711552835717)) (node (lf 11437260579116744491030) (lf 900812290088566824) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709622509769) (lf 8855401031261475225664) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440377399) (lf 107762541953072) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 18790662152) (lf 1008913530592428078) (lf 8781532967083465801750) (lf 18790662152)) (node (lf 4362575925) (lf 9150485875051465343020) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348688) (lf 1144037459110920276) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089087) (lf 134150821412944) (lf 2089087) (lf 2089087))) (node (node (lf 8486322024707295297670) (lf 1135012670153392192) (lf 882806693175001126) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 9150503890549486485550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 137998104920076) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 101164196954120) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3490145) (lf 972867688995258382) (lf 1105927)) (node (lf 62125695688745) (lf 1117024659922944112) (lf 130855037943876) (lf 62125695688745)) (node (lf 53331750395977) (lf 9371846809433940754486) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943791) (lf 118757323137046) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155209) (lf 1134999476013858856) (lf 8560181044298291658772) (lf 1155209)) (node (lf 135802505322663) (lf 8265105207707556298792) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007699) (lf 8855355999663247949896) (lf 1007699) (lf 1007699)) (node (lf 136905775308983) (lf 108864000450630) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1835200) (lf 98966985932852) (lf 135249997512726) (lf 1835200)) (node (lf 1564735) (lf 9371909854331165917228) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 9298240000213807661152) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 1099005862830047336) (lf 3293443) (lf 3293443))) (node (node (lf 101716168335497) (lf 1080973872671359048) (lf 1044953871946678310) (lf 101716168335497)) (node (lf 1646665) (lf 9150666020136072118318) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1130537656284774412) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227955) (lf 9076680864566774104072) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 127552879132686) (lf 11208351879)) (node (lf 12148170899) (lf 9150359772062875484200) (lf 15972810832) (lf 12148170899)) (node (lf 16309182611) (lf 9298122883533751631926) (lf 16309182611) (lf 16309182611)) (node (lf 16175186152) (lf 1130512369127571492) (lf 16175186152) (lf 16175186152))) (node (node (lf 434197) (lf 918828887084392492) (lf 7305649325995941199894) (lf 434197)) (node (lf 136901614280873) (lf 9371729710346070769708) (lf 136901614280873) (lf 136901614280873)) (node (lf 9224371956932425629850) (lf 9371954905720602493000) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1693419988264583272) (lf 138001863278660) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88255274414894044227608610) (lf 918834390481076278) (lf 882806693040783396) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 9150395804158429397038) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 747682759421771784) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 78074452492296) (lf 3244301) (lf 3244301))) (node (node (lf 11611234443) (lf 1080976073842098252) (lf 108857020432432) (lf 11611234443)) (node (lf 128107668906183) (lf 8855301945472603127860) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150634525732254580904) (lf 85221681266702) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522875) (lf 9076842994153359736840) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 6051171644292049518604) (lf 90117)) (node (lf 1417261) (lf 1135019264605519939) (lf 127550328799280) (lf 1417261)) (node (lf 128106595131529) (lf 900818887158333492) (lf 128106595131529) (lf 128106595131529)) (node (lf 1958123) (lf 1130534357884059662) (lf 1958123) (lf 1958123))) (node (node (lf 7305658333200028598407) (lf 3277175) (lf 828744804740546580) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 7527055300772736909352) (lf 130857453863016) (lf 8929043885775664726162)) (node (lf 12544200348022960848916) (lf 9371954895824997842998) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443662515) (lf 1098968479434702884) (lf 16443662515) (lf 16443662515))) (node (node (lf 98966046916740) (lf 1008900880973791267) (lf 9076536757075279380502) (lf 98966046916740)) (node (lf 1116998273120780456) (lf 810742496564248620) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 794717) (lf 963882476215369804) (lf 794717) (lf 794717)) (node (lf 136905775554793) (lf 1130534361507938372) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99517145063557) (lf 1008906378532012067) (lf 12349374500) (lf 99517145063557)) (node (lf 175926223028284) (lf 7527091332868290822190) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241445) (lf 882790748243132424) (lf 15638241445) (lf 15638241445)) (node (lf 3391763) (lf 666607517010395144) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1335435) (lf 3490125) (lf 972867688861040652) (lf 1335435)) (node (lf 1433647) (lf 138549404860500) (lf 1044943977549987910) (lf 1433647)) (node (lf 44535388921869) (lf 1144013269855010868) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980418765) (lf 85222083919892) (lf 16980418765) (lf 16980418765))) (node (node (lf 3020005387) (lf 3383707) (lf 747678905225494548) (lf 3020005387)) (node (lf 134702322458773) (lf 8855256902879259574312) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 8855355995265201438784) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028021) (lf 1044926383417786406) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782145159) (lf 900815593925050414) (lf 891813891356016662) (lf 118209782145159)) (node (lf 1564843) (lf 7896071249239915102252) (lf 1564843) (lf 1564843)) (node (lf 1040479) (lf 9298276018015710412876) (lf 1040479) (lf 1040479)) (node (lf 1024123) (lf 1107994370387132486) (lf 1024123) (lf 1024123))) (node (node (lf 88859811120682653817520134) (lf 105558753960000) (lf 1098997067341004836) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 900815588623450158) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 9127813128) (lf 7986798631) (lf 7986798631)) (node (lf 3473695) (lf 972867688592605192) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 972858892902105102) (lf 9463472261)) (node (lf 131403384938639) (lf 1080987068958376032) (lf 118760409792580) (lf 131403384938639)) (node (lf 16040681615) (lf 7896071254737473241142) (lf 16040681615) (lf 16040681615)) (node (lf 140203907735787) (lf 1130494776001740822) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1215997189164187654) (lf 918841537642201128) (lf 1044936278552674324) (lf 1215997189164187654)) (node (lf 101717107957927) (lf 9371846801737359360040) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354476007638) (lf 9150593972437638709312) (lf 136354476007638) (lf 136354476007638)) (node (lf 69826975260759) (lf 16844980272) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 156136825323532) (lf 1135002771931029550) (lf 118757322784790) (lf 156136825323532)) (node (lf 499765) (lf 8265060173910305767468) (lf 499765) (lf 499765)) (node (lf 123709958095064) (lf 1144052852273938516) (lf 123709958095064) (lf 123709958095064)) (node (lf 140204310388927) (lf 2056272) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 26940786663433) (lf 1144021520621748288) (lf 12349390886) (lf 26940786663433)) (node (lf 12027664485213765386246) (lf 1135002771931168814) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129453998121) (lf 891797947766325260) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457325) (lf 9127198728) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543626759) (lf 3309923) (lf 90169483231246) (lf 1543626759)) (node (lf 62126769446953) (lf 1144050655733727352) (lf 13288210502) (lf 62126769446953)) (node (lf 1513262256791060552) (lf 9150503894947532996662) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9372026984762366017710) (lf 10403102742) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 878297596391964716) (lf 9932767252) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 9298167911833444024360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 1080973869248577608) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 16846094520) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 417827) (lf 1008905279020490804) (lf 972868789983297572) (lf 417827)) (node (lf 4228309039) (lf 9372026947921477763116) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 9372063014101892137072) (lf 1990891) (lf 1990891)) (node (lf 3482023) (lf 16846225512) (lf 3482023) (lf 3482023))) (node (node (lf 128104447385737) (lf 1144024267454660680) (lf 12348686384) (lf 128104447385737)) (node (lf 44535120453641) (lf 9372080992216517935150) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388457) (lf 698140415144149006) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522869) (lf 108860778528776) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 828743704692031500) (lf 548875)) (node (lf 90671650296583557193433100) (lf 1144026468625399884) (lf 134154915053616) (lf 90671650296583557193433100)) (node (lf 1044945627757707400) (lf 9371846808334429126708) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980517099) (lf 675621316220600340) (lf 16980517099) (lf 16980517099))) (node (node (lf 11342520455) (lf 3449251) (lf 972859992816402452) (lf 11342520455)) (node (lf 11363464594523139899412) (lf 9150368779262130241576) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12544308438262509764628) (lf 9372080996614564446262) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007157) (lf 91269867372582) (lf 2007157) (lf 2007157))) (node (node (lf 98966046916740) (lf 1080958479508570156) (lf 7305658333195195957270) (lf 98966046916740)) (node (lf 499755) (lf 9297969755648862617644) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 1135019264605585484) (lf 8389369933) (lf 8389369933)) (node (lf 136905775456441) (lf 1130538759554515012) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6641602578041397330052) (lf 1116992774085738550) (lf 8781532974780047196196) (lf 6641602578041397330052)) (node (lf 12953575609) (lf 9150404811357684154414) (lf 12953575609) (lf 12953575609)) (node (lf 16443547845) (lf 85221278613512) (lf 16443547845) (lf 16443547845)) (node (lf 3473689) (lf 81372987424776) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 12349177868) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 139646433132611) (lf 1507408) (lf 61026184060967)) (node (lf 100344237589254090412032012) (lf 9298122882434240004148) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135039063198040268) (lf 138003206012948) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 5167751181) (lf 3506559) (lf 8560036929110215540756) (lf 5167751181)) (node (lf 9002839869819446395028) (lf 864783493069537320) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 963875879145603136) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618513076) (lf 1098969578946330662) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 963870385950048390) (lf 918829986596020270) (lf 1071957876451164182) (lf 963870385950048390)) (node (lf 1466523) (lf 9298023798844391161900) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 1080981565829988436) (lf 1827031) (lf 1827031)) (node (lf 2089211) (lf 16845946950) (lf 2089211) (lf 2089211))) (node (node (lf 127005338443943) (lf 1008911880586788928) (lf 9076843009546522525732) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 9150485876150976970798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 698139315498287116) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 828753600028393480) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 8781325797102559870990) (lf 10000375941)) (node (lf 1071961176664260750) (lf 1135030262339436640) (lf 13153992772) (lf 1071961176664260750)) (node (lf 16040845455) (lf 9371810780636921724982) (lf 16040845455) (lf 16040845455)) (node (lf 16175194343) (lf 882790749182656534) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171591) (lf 1008898686447255592) (lf 7305793440084505690132) (lf 1171591)) (node (lf 135802505339063) (lf 9150503887250951602216) (lf 135802505339063) (lf 135802505339063)) (node (lf 778333) (lf 9372026958916594040896) (lf 778333) (lf 778333)) (node (lf 136905775538391) (lf 138004682096688) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 4228046863) (lf 1144021519413788718) (lf 1071975468637208598) (lf 4228046863)) (node (lf 1024061) (lf 1080958476085788716) (lf 1024061) (lf 1024061)) (node (lf 843843) (lf 9371954913417183887446) (lf 843843) (lf 843843)) (node (lf 1148555359906676926) (lf 138005085618292) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 57727649128485) (lf 109956800512067) (lf 972886382303821862) (lf 57727649128485)) (node (lf 14430052551) (lf 9150548926545760272430) (lf 14430052551) (lf 14430052551)) (node (lf 108807456308923179341512744) (lf 118757658820620) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457327) (lf 118759604944904) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764917767) (lf 3309929) (lf 882783597659455502) (lf 4764917767)) (node (lf 11216124835161333661736) (lf 6420241649148895789096) (lf 127556637229126) (lf 11216124835161333661736)) (node (lf 12396716473473078755400) (lf 1008906378532257846) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856716849) (lf 90170355744804) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 819749701120606252) (lf 127553281785876) (lf 14161207443)) (node (lf 101717107974313) (lf 9298275998224501112872) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056415) (lf 8265105225299742343240) (lf 2056415) (lf 2056415)) (node (lf 9372063017957968363702) (lf 138004682702958) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1466531) (lf 1135006073083625524) (lf 101166076002340) (lf 1466531)) (node (lf 8523341871) (lf 7084360467899201519662) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 1130480481410842632) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 1130538762373087342) (lf 3178761) (lf 3178761))) (node (node (lf 1044928033423917192) (lf 112161125466188) (lf 135252279214128) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 8264961099116549947444) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 137998239137806) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473719) (lf 1107960283043332104) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 6051207673089068548108) (lf 1204357)) (node (lf 11068316684945203691532) (lf 117660831105108) (lf 16509747248) (lf 11068316684945203691532)) (node (lf 7181279307) (lf 8855355988668131672116) (lf 7181279307) (lf 7181279307)) (node (lf 16980467885) (lf 1130494775867523092) (lf 16980467885) (lf 16980467885))) (node (node (lf 13490266249) (lf 3375485) (lf 738671705970737172) (lf 13490266249)) (node (lf 101716973740197) (lf 8264952085320225423400) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248672278) (lf 8265042170506912530496) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528305913909) (lf 882796796832153638) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5838659603) (lf 1135014320024813612) (lf 91269531746326) (lf 5838659603)) (node (lf 417835) (lf 7896026213243641315372) (lf 417835) (lf 417835)) (node (lf 16980386013) (lf 9298122895628379537484) (lf 16980386013) (lf 16980386013)) (node (lf 136905641107641) (lf 108862053679174) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8412526040113556504708) (lf 1144021519950659638) (lf 972886382169604132) (lf 8412526040113556504708)) (node (lf 581699) (lf 864786791604420654) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 1044920334828765192) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 7305586267904576503816) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 8560181039900245147660) (lf 2483101701)) (node (lf 34637770711055) (lf 1080981571400237142) (lf 15570763880) (lf 34637770711055)) (node (lf 13758980293) (lf 9298167918430513791028) (lf 13758980293) (lf 13758980293)) (node (lf 1135035764260307116) (lf 1130534358286712852) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 11610988677) (lf 878296496611885096) (lf 118757188304916) (lf 11610988677)) (node (lf 65424633258023) (lf 9298023796645367906344) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076770979996205891734) (lf 1135012667535818816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135043461982748852) (lf 11141341222) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 153933104447496) (lf 963877534318641198) (lf 882787995705966614) (lf 153933104447496)) (node (lf 2056347) (lf 7896107278036934131756) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 1080987063388209236) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675216444) (lf 138004279394384) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8486322024707362447522) (lf 1080969471201927232) (lf 118758396264486) (lf 8486322024707362447522)) (node (lf 112713432342661) (lf 7896125293534955274286) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 738675560435449868) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 972868788104249352) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 828752500919402510) (lf 13221666949)) (node (lf 35737416622125) (lf 1144037461594194016) (lf 14497120324) (lf 35737416622125)) (node (lf 130856783528078) (lf 8265042165009354391606) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194287) (lf 85222218137622) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722761) (lf 1080971124227833896) (lf 9002893894868871446548) (lf 9597722761)) (node (lf 100617327796375) (lf 1116985074618368040) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 918844280784126024) (lf 778323) (lf 778323)) (node (lf 140204444672183) (lf 2056240) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 157236471513102) (lf 918833285130780707) (lf 9003083047152732979222) (lf 157236471513102)) (node (lf 12685058221) (lf 8855401020266358947884) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 9372062999808240975958) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 2056408) (lf 3195139) (lf 3195139))) (node (node (lf 101716168335525) (lf 963880284506996808) (lf 1044926379995037734) (lf 101716168335525)) (node (lf 14430036103) (lf 9150593962542034059310) (lf 14430036103) (lf 14430036103)) (node (lf 136905372803303) (lf 1071941932861472780) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244337) (lf 882780299124572168) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208302727) (lf 3162479) (lf 1071934784022380558) (lf 11208302727)) (node (lf 7717969971) (lf 774711500521963560) (lf 1769552) (lf 7717969971)) (node (lf 5839151123) (lf 8265105215404137693238) (lf 5839151123) (lf 5839151123)) (node (lf 1657386792661942320) (lf 882795697320525860) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3556941843) (lf 900814494413422636) (lf 738672805482364950) (lf 3556941843)) (node (lf 136901614297257) (lf 783720898799976492) (lf 136901614297257) (lf 136901614297257)) (node (lf 1728667) (lf 8855446071655795523656) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 891820488761327684) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 55528357437477) (lf 864791194952532022) (lf 1044925280483147812) (lf 55528357437477)) (node (lf 17114341567) (lf 7896017207143898185774) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 1130485978969063432) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 16846340214) (lf 3326217) (lf 3326217))) (node (node (lf 3154485291) (lf 1008918473160097859) (lf 118760409694256) (lf 3154485291)) (node (lf 119310502125765) (lf 864790090139303988) (lf 119310502125765) (lf 119310502125765)) (node (lf 9150666052579048063176) (lf 1130511268139532302) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440955) (lf 1098997065461956616) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 738667307924226060) (lf 1204359)) (node (lf 12684992677) (lf 131948912214083) (lf 1044942878038360132) (lf 12684992677)) (node (lf 1663115) (lf 1008905279020630068) (lf 1663115) (lf 1663115)) (node (lf 16175112365) (lf 138001058529300) (lf 16175112365) (lf 16175112365))) (node (node (lf 9597722763) (lf 3473789) (lf 972867689397911572) (lf 9597722763)) (node (lf 134702859493557) (lf 7527091329569755938856) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748119) (lf 9371846814931498893376) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028083) (lf 91269867634726) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838921751) (lf 819750800632234030) (lf 1071939182068629526) (lf 5838921751)) (node (lf 1548459) (lf 9297978762848117375020) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 9298167931624653324364) (lf 8523620447) (lf 8523620447)) (node (lf 1121531563521802424) (lf 1130531063107223622) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 56628003282983) (lf 900827140743299136) (lf 108862657576996) (lf 56628003282983)) (node (lf 1630403) (lf 9150449847353957941294) (lf 1630403) (lf 1630403)) (node (lf 7986864231) (lf 1130537656016338952) (lf 7986864231) (lf 7986864231)) (node (lf 3522845) (lf 82472499068936) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 14496661516) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 1144031961552699459) (lf 891820483728162884) (lf 91277957943850287122169870)) (node (lf 13758931085) (lf 9372062981116543303732) (lf 13758931085) (lf 13758931085)) (node (lf 62129856897071) (lf 10403086356) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 918828891447050372) (lf 864783498371137576) (lf 882806691967041556) (lf 918828891447050372)) (node (lf 11437512784544503578662) (lf 7896107275837910876200) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930391) (lf 9150548936441364922432) (lf 136904298930391) (lf 136904298930391)) (node (lf 69827109511255) (lf 138001863180336) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 18790645768) (lf 1080959579020197934) (lf 107762206408726) (lf 18790645768)) (node (lf 4362575917) (lf 9298059827641410191404) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818512) (lf 1117024657037197396) (lf 193520556818512) (lf 193520556818512)) (node (lf 14093884496544902529086) (lf 138005084799056) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1384489) (lf 1135012667535679552) (lf 101166210482214) (lf 1384489)) (node (lf 1026930679425286276) (lf 9371864819434403758126) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 101165472776204) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 882780298319101960) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 8560027918612425900046) (lf 1006706695)) (node (lf 62126769446959) (lf 1117024662070427760) (lf 135253084520516) (lf 62126769446959)) (node (lf 62127843418185) (lf 918834385179476022) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718439) (lf 138003206029334) (lf 17114718439) (lf 17114718439))) (node (node (lf 9530605704) (lf 1144006675268616232) (lf 108861583835156) (lf 9530605704)) (node (lf 135801968320663) (lf 9150548923247225389096) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844770111562) (lf 9150503904843137646664) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310421719) (lf 138001998348358) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1335331) (lf 963869287243235380) (lf 747687701318516772) (lf 1335331)) (node (lf 4362592311) (lf 8855446056262632734764) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 9372026976508780085344) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 1130537662458789992) (lf 3318163) (lf 3318163))) (node (node (lf 128105521160359) (lf 1080973874818842696) (lf 14496874534) (lf 128105521160359)) (node (lf 44535120453701) (lf 9298239972726016966702) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915945) (lf 1107970729880502284) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375413) (lf 107761266884616) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 130851414065166) (lf 13355835527)) (node (lf 16308936883) (lf 9371720700947792756776) (lf 16509747280) (lf 16308936883)) (node (lf 1089988771729391762) (lf 9371909859828724056118) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1990771) (lf 118758262923300) (lf 1990771) (lf 1990771))) (node (node (lf 696341) (lf 94568939421740) (lf 972867689532129302) (lf 696341)) (node (lf 136902151184553) (lf 6715425585324827770924) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810525) (lf 9298239987019668127816) (lf 1810525) (lf 1810525)) (node (lf 206716307161204) (lf 118760410406980) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 88255274378863047984037892) (lf 100066497560630) (lf 891813892295540772) (lf 88255274378863047984037892)) (node (lf 1144019871287656622) (lf 9297969756748374245422) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6778560549) (lf 1130494775062216712) (lf 6778560549) (lf 6778560549)) (node (lf 3162383) (lf 5534689829625983565832) (lf 3162383) (lf 3162383))) (node (node (lf 15772000427) (lf 1117004865827602467) (lf 118760543928368) (lf 15772000427)) (node (lf 119310502125705) (lf 9150449850652492824628) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150666052579047833768) (lf 137998239399950) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3350935) (lf 127552476479496) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 78074720927756) (lf 548869)) (node (lf 26941055131685) (lf 1135019269370642508) (lf 130849266335792) (lf 26941055131685)) (node (lf 128107668906121) (lf 8265042163909842763828) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925323) (lf 1107970730014720014) (lf 1925323) (lf 1925323))) (node (node (lf 1122313) (lf 3342711) (lf 7231799298206673846292) (lf 1122313)) (node (lf 1482805) (lf 783718699776720936) (lf 135255500439656) (lf 1482805)) (node (lf 12544308438262509879316) (lf 9150666024534118629430) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880275) (lf 1107975678689460260) (lf 16577880275) (lf 16577880275))) (node (node (lf 10000416900) (lf 1008900885470511148) (lf 90170020102166) (lf 10000416900)) (node (lf 1116998273120764072) (lf 7896017206044386557996) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 6241820749) (lf 1008918473160163404) (lf 6241820749) (lf 6241820749)) (node (lf 136905775554777) (lf 1098986071620747332) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 99517413499013) (lf 1008906383028650038) (lf 7305793448880598712356) (lf 99517413499013)) (node (lf 1441187619047702576) (lf 819750795330633774) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2007269) (lf 1130511267736879112) (lf 2007269) (lf 2007269)) (node (lf 3375385) (lf 972858892499451912) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597579) (lf 3539277) (lf 8560027917512914272268) (lf 1597579)) (node (lf 26941189349415) (lf 138546787287107) (lf 13289062470) (lf 26941189349415)) (node (lf 42336231399437) (lf 8265105214304626065460) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980418733) (lf 137998642053140) (lf 16980418733) (lf 16980418733))) (node (node (lf 5167489035) (lf 3408255) (lf 828753600833699860) (lf 5167489035)) (node (lf 6936804533563976614036) (lf 9297978760649094119464) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 9150503900445091135552) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641205941) (lf 1130531060959739942) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 100065692762246) (lf 900815587818102830) (lf 101165136740374) (lf 100065692762246)) (node (lf 1564827) (lf 8265006130714777223212) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 9372062994310682837068) (lf 15101321431) (lf 15101321431)) (node (lf 1040507) (lf 1130538759688732742) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120685952352403462) (lf 107215269298240) (lf 1108004266595762212) (lf 88859811120685952352403462)) (node (lf 55531042086981) (lf 7896107279136445759534) (lf 55531042086981) (lf 55531042086981)) (node (lf 6912794663) (lf 16845438984) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 8560027915313891016712) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 6051207674188580175886) (lf 10000343173)) (node (lf 855780147877691534) (lf 1117015863829921888) (lf 1044942872669454404) (lf 855780147877691534)) (node (lf 16040845511) (lf 8265006136212335362102) (lf 16040845511) (lf 16040845511)) (node (lf 16175194347) (lf 85222217875478) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 107213658685480) (lf 1071957876316946452) (lf 11745222795)) (node (lf 135802102669491) (lf 918826688598081576) (lf 135802102669491) (lf 135802102669491)) (node (lf 136354006221000) (lf 9298167925027583557696) (lf 136354006221000) (lf 136354006221000)) (node (lf 69826975031351) (lf 16846094384) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 156136825651220) (lf 1135014320159031342) (lf 1044917583902015510) (lf 156136825651220)) (node (lf 8389107765) (lf 9150503889449974857772) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 8855446079352376918102) (lf 843877) (lf 843877)) (node (lf 1148555360443678942) (lf 127557845606504) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 57727649128487) (lf 918844280247222307) (lf 882796791798988838) (lf 57727649128487)) (node (lf 12027736542807803314182) (lf 1144009971320127534) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500509225) (lf 1130512367516958732) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506477) (lf 882806691161735176) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 91268994875406) (lf 2617368583)) (node (lf 11216124826914795126824) (lf 1144052854756982908) (lf 1044953874094161990) (lf 11216124826914795126824)) (node (lf 1513271052884082760) (lf 9298077847537477845046) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1974385) (lf 16845553686) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 810742494416699427) (lf 1044953870738718740) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 9371954888128416448552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 1117002666804412488) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 127555698122856) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351843) (lf 1008913530995081268) (lf 8560036937906308562980) (lf 1351843)) (node (lf 516151) (lf 9372062976718496792620) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 9372081028500401651824) (lf 1925315) (lf 1925315)) (node (lf 3514795) (lf 1099009161364930670) (lf 3514795) (lf 3514795))) (node (node (lf 128105521160329) (lf 1144024264971190339) (lf 14497022000) (lf 128105521160329)) (node (lf 57729259986953) (lf 7084369478396991160372) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 738675560569667598) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 118756383260680) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 7231790286609372577804) (lf 77978150488493595035746308)) (node (lf 11068316686594672508964) (lf 117653516222499) (lf 1769520) (lf 11068316686594672508964)) (node (lf 1044953874296258696) (lf 918833285667848244) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175161549) (lf 738675560972320788) (lf 16175161549) (lf 16175161549))) (node (node (lf 13490004103) (lf 3539321) (lf 8559964871516177481748) (lf 13490004103)) (node (lf 11363716799950764785700) (lf 9297942731852075089960) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1761367) (lf 7527172407557188288576) (lf 1761367) (lf 1761367)) (node (lf 66528306159701) (lf 137999849750566) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12080816260) (lf 1116987276527599660) (lf 972868789043773462) (lf 12080816260)) (node (lf 1007677) (lf 9371756731943835041836) (lf 1007677) (lf 1007677)) (node (lf 761933) (lf 1144026463994544204) (lf 761933) (lf 761933)) (node (lf 136905775325369) (lf 13154607172) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8412526040113757855906) (lf 1135007172595253302) (lf 9002893903664964468772) (lf 8412526040113757855906)) (node (lf 12953559225) (lf 9297978763947629002798) (lf 12953559225) (lf 12953559225)) (node (lf 16443547813) (lf 137997836746760) (lf 16443547813) (lf 16443547813)) (node (lf 3490073) (lf 6124994647185017716744) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3293521) (lf 972885281047347212) (lf 1089541)) (node (lf 61026184060943) (lf 139651063988308) (lf 127557845844072) (lf 61026184060943)) (node (lf 12248998395249496195084) (lf 9371909858729212428340) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1135039063198040236) (lf 1044920335634071572) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 9887797121270128132100) (lf 3539327) (lf 9002758786880050085908) (lf 9887797121270128132100)) (node (lf 9002857884217955877012) (lf 7896071247040891846696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 1008911876090396736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135043461982863540) (lf 1130537658029604902) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 117659959222406) (lf 918841538044854318) (lf 1107986673470193686) (lf 117659959222406)) (node (lf 2056371) (lf 9371810775139363586092) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 1117010363385823316) (lf 17114587351) (lf 17114587351)) (node (lf 2056435) (lf 14496784464) (lf 2056435) (lf 2056435))) (node (node (lf 100617059360903) (lf 1008911876090257472) (lf 127554355527716) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 9298059828740921819182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 666609718919331852) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 7231871349203642138632) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 82472901722126) (lf 11074117765)) (node (lf 1071961176664227982) (lf 1135030259721961539) (lf 1044953873959944260) (lf 1071961176664227982)) (node (lf 130856783528134) (lf 7527172402059630149686) (lf 130856783528134) (lf 130856783528134)) (node (lf 132507192058031) (lf 1130511268676403222) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433743) (lf 1008898681950724136) (lf 882786896194338836) (lf 1433743)) (node (lf 101717107859607) (lf 9298077839840896450600) (lf 101717107859607) (lf 101717107859607)) (node (lf 761939) (lf 9298276011418640646208) (lf 761939) (lf 761939)) (node (lf 136905775538359) (lf 138005084799024) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 157234323701774) (lf 819754099167117364) (lf 1108004265656238102) (lf 157234323701774)) (node (lf 12953559221) (lf 1135001672419541036) (lf 12953559221) (lf 12953559221)) (node (lf 843811) (lf 9150666042126304673878) (lf 843811) (lf 843811)) (node (lf 9408965512754617893054) (lf 138005219836022) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727112224777) (lf 109964249694280) (lf 8560181054193896308774) (lf 57727112224777)) (node (lf 15503794375) (lf 9298122879135705120814) (lf 15503794375) (lf 15503794375)) (node (lf 108807751456828358694338600) (lf 138003205947404) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506479) (lf 1044936277747367944) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4765048839) (lf 3342697) (lf 107761669537806) (lf 4765048839)) (node (lf 1466419) (lf 6715389554328785485864) (lf 135253218738246) (lf 1466419)) (node (lf 1728595) (lf 1080963973643927606) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 137999715532836) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 864785697394393132) (lf 134150351650836) (lf 7748434236364146507923)) (node (lf 136901614297269) (lf 9372080988917983051816) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826971) (lf 8855401035659521736776) (lf 1826971) (lf 1826971)) (node (lf 9372063017957968232630) (lf 138005085356148) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1351717) (lf 1135006070465912884) (lf 882795691481890852) (lf 1351717)) (node (lf 1040447) (lf 7379508373079091216430) (lf 1040447) (lf 1040447)) (node (lf 8929278100447367282850) (lf 698136016694919176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 16846274670) (lf 3211529) (lf 3211529))) (node (node (lf 1044936279962468488) (lf 112155823800387) (lf 1507376) (lf 1044936279962468488)) (node (lf 57729796874249) (lf 9297978767246163886132) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803241) (lf 101165472792590) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506487) (lf 9127460872) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 828744804203675660) (lf 1335429)) (node (lf 11068316686594672459788) (lf 123156241842260) (lf 891820490707484740) (lf 11068316686594672459788)) (node (lf 1679563) (lf 9298077846437966217268) (lf 1679563) (lf 1679563)) (node (lf 15772262573) (lf 85222083657748) (lf 15772262573) (lf 15772262573))) (node (node (lf 900812293645844612) (lf 3391869) (lf 828752501322055700) (lf 900812293645844612)) (node (lf 101716973740181) (lf 9150395800859894513704) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419007622332438) (lf 8855337980866691924032) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68727329300533) (lf 1130511269750145062) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 188423) (lf 1144008874291871788) (lf 101165136478230) (lf 188423)) (node (lf 11585104751533025017898) (lf 8264961094718503436332) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980353229) (lf 9371909871923351961676) (lf 16980353229) (lf 16980353229)) (node (lf 136904835801273) (lf 138001997496390) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1368103) (lf 900825483422728227) (lf 8560181053094384680996) (lf 1368103)) (node (lf 614467) (lf 7896071250339426730030) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1130531058946473992) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 675614716265152520) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 108861046964236) (lf 4630585349)) (node (lf 61026049777679) (lf 1117010363385823299) (lf 15973417070) (lf 61026049777679)) (node (lf 112713566560397) (lf 9371954894725486215220) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039062795190444) (lf 1098963531162615828) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 13758472325) (lf 783718705078321192) (lf 1071938082557001748) (lf 13758472325)) (node (lf 65424633258007) (lf 9371810772940340330536) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061472918) (lf 1144019866924777536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 16845684774) (lf 2023543) (lf 2023543))) (node (node (lf 18790662164) (lf 1008901984982138926) (lf 972885281718435862) (lf 18790662164)) (node (lf 9224227824150015983770) (lf 8265042159511796252716) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 1117015860944044116) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1711436586065559612) (lf 130852286480464) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 8486285992611741450374) (lf 1116998271643877440) (lf 1044926379994775590) (lf 8486285992611741450374)) (node (lf 1026932878649893058) (lf 8265060175009817395246) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781959) (lf 747682759690207244) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 8560036922513145774088) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 7231862345302922264590) (lf 13221798021)) (node (lf 62125695688749) (lf 1144037459110920259) (lf 9076843027138708570180) (lf 62125695688749)) (node (lf 130856783495310) (lf 8855337975369133785142) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114718443) (lf 137998776270870) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171597) (lf 1116985077504344104) (lf 107762072190996) (lf 1171597)) (node (lf 135801968418983) (lf 1134999473396285480) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007711) (lf 7896125307828606435400) (lf 1007711) (lf 1007711)) (node (lf 136905775440087) (lf 107764488822852) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1288081174635397134) (lf 918833290969448500) (lf 130851950936086) (lf 1288081174635397134)) (node (lf 16980091061) (lf 9150548925446248644652) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 9372081014206750490710) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 1071984265065775208) (lf 3219847) (lf 3219847))) (node (node (lf 92919941079177) (lf 1008916274136809507) (lf 1071947978161913894) (lf 92919941079177)) (node (lf 15503777927) (lf 9298167915131978907694) (lf 15503777927) (lf 15503777927)) (node (lf 132506789404873) (lf 1130534357749841932) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326257) (lf 972885280778911752) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13355786375) (lf 3244399) (lf 9530114062) (lf 13355786375)) (node (lf 92487031301390908245950482) (lf 8264916056523206393896) (lf 1108013059601662032) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 8855401025763917086774) (lf 16309215443) (lf 16309215443)) (node (lf 13577312605488242360368) (lf 1130511269615927332) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5704425491) (lf 900814488306475052) (lf 828752501456273430) (lf 5704425491)) (node (lf 106115288703145) (lf 8264925065921484406828) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056395) (lf 9150593976835685220424) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 1130512371275055172) (lf 2039929) (lf 2039929))) (node (node (lf 29140078338053) (lf 900819991971561526) (lf 1071946878650023972) (lf 29140078338053)) (node (lf 12819292335) (lf 8264952088618760306734) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 738675560167014408) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 972854494452875272) (lf 3178765) (lf 3178765))) (node (node (lf 7181033515) (lf 1008918479804039244) (lf 1044942872669356080) (lf 7181033515)) (node (lf 128106595147973) (lf 7896071253637961613364) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063144) (lf 891797947900542990) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473723) (lf 14496628744) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 828752500785184780) (lf 1335431)) (node (lf 11611185293) (lf 131954482479188) (lf 1107993272821661764) (lf 11611185293)) (node (lf 15772246155) (lf 1080962874132299828) (lf 15772246155) (lf 15772246155)) (node (lf 16980517069) (lf 882790749048438804) (lf 16980517069) (lf 16980517069))) (node (node (lf 11476787339) (lf 3506557) (lf 9002749779680795328532) (lf 11476787339)) (node (lf 101716973625493) (lf 819747496795750440) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 918839882737614912) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905641320629) (lf 137999850012710) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3691175955) (lf 878301994572759086) (lf 1107967979624464406) (lf 3691175955)) (node (lf 1548443) (lf 9371765739143089799212) (lf 1548443) (lf 1548443)) (node (lf 794719) (lf 9371954907919625748556) (lf 794719) (lf 794719)) (node (lf 1121531562716496056) (lf 1071965573368102982) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 56628540203047) (lf 918839882200670272) (lf 11006509092) (lf 56628540203047)) (node (lf 1663171) (lf 9298023799943902789678) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 1107970729612066824) (lf 7449927751) (lf 7449927751)) (node (lf 3359007) (lf 738665108900970504) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 127552744914956) (lf 2483200005)) (node (lf 131403384971431) (lf 1144031966183538774) (lf 972886384317087812) (lf 131403384971431)) (node (lf 990904631520952460) (lf 9372080995515052818484) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826572574767) (lf 16845537300) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171471) (lf 900812295390167080) (lf 891813891221798932) (lf 1171471)) (node (lf 11437512784544503578646) (lf 8265042157312772997160) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762043081) (lf 9298122889031309770816) (lf 136903762043081) (lf 136903762043081)) (node (lf 69827109511223) (lf 108862053597232) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1269907) (lf 1080971124630487086) (lf 891795194960723990) (lf 1269907)) (node (lf 532541) (lf 9371846803936382615596) (lf 532541) (lf 532541)) (node (lf 193520556802128) (lf 1135039055815114836) (lf 193520556802128) (lf 193520556802128)) (node (lf 14093884496544902398014) (lf 135250333057104) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 26940786663461) (lf 1135014321366990912) (lf 118759605190694) (lf 26940786663461)) (node (lf 1026932878448541828) (lf 963865983540953134) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 138001058463756) (lf 1908841) (lf 1908841)) (node (lf 3375401) (lf 74772159791112) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 8781388847497343172622) (lf 1543577607)) (node (lf 35737416605737) (lf 1135039060579942512) (lf 118760544010310) (lf 35737416605737)) (node (lf 62128917192781) (lf 7896125297933001785398) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452463) (lf 1044920335768289302) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 1144021519011135528) (lf 118757188567060) (lf 1204243)) (node (lf 7010591510958326464662) (lf 9371909852132142661672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 9371864833728054919240) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 12349300816) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 303139) (lf 963869282075697204) (lf 828753601907441700) (lf 303139)) (node (lf 4362592303) (lf 9150593961442522431532) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 9298276029010826690656) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 1108013062084804712) (lf 3326211) (lf 3326211))) (node (node (lf 128104447402121) (lf 1117002669690388552) (lf 127554489745446) (lf 128104447402121)) (node (lf 57729259987013) (lf 9372026949020989390894) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 1130538755796418572) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391797) (lf 891787498379329544) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 6051207677487115059220) (lf 11208417415)) (node (lf 12282388627) (lf 6715398561528040243240) (lf 15571026024) (lf 12282388627)) (node (lf 64327135158341) (lf 8855446061760190873654) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913395) (lf 1044925283906158628) (lf 7986913395) (lf 7986913395))) (node (node (lf 5704687637) (lf 94563637682220) (lf 8560027923010472411158) (lf 5704687637)) (node (lf 864792845495992488) (lf 7084360466799689891884) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510321749) (lf 9372026963314640552008) (lf 6510321749) (lf 6510321749)) (node (lf 1693419988264583272) (lf 1044942876092203076) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88255274414891845003001860) (lf 100061195821110) (lf 118759605174308) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 9371756733043346669614) (lf 1581121) (lf 1581121)) (node (lf 1908965) (lf 137997836484616) (lf 1908965) (lf 1908965)) (node (lf 3211535) (lf 6124985639985762959368) (lf 3211535) (lf 3211535))) (node (node (lf 11745452171) (lf 1117004868713644108) (lf 1044943972181000240) (lf 11745452171)) (node (lf 128106595147913) (lf 9298023803242437673012) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052578913616040) (lf 118757658837006) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375425) (lf 130851011411976) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548871) (lf 3547567) (lf 6051198665889813790732) (lf 548871)) (node (lf 33538393350181) (lf 1144026466477916236) (lf 655408) (lf 33538393350181)) (node (lf 1044953874296258756) (lf 8855337974269622157364) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040943819) (lf 10403037198) (lf 16040943819) (lf 16040943819))) (node (node (lf 4899282953) (lf 3375481) (lf 7305586274501646270484) (lf 4899282953)) (node (lf 64324987412517) (lf 7895990182247599030312) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308434414017740820) (lf 9298239977124063477814) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880243) (lf 11007123492) (lf 16577880243) (lf 16577880243))) (node (node (lf 12080816274) (lf 1008900880973979692) (lf 747680004737122326) (lf 12080816274)) (node (lf 516157) (lf 8264952087519248678956) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 1080976068271833164) (lf 8389369941) (lf 8389369941)) (node (lf 136905775554745) (lf 1130537660042870852) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 125906229502117) (lf 1008906378532118582) (lf 972885282657959972) (lf 125906229502117)) (node (lf 175926223028272) (lf 7896026214343152943150) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876165) (lf 891797947497889800) (lf 1876165) (lf 1876165)) (node (lf 3408153) (lf 8559955857719852957704) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3178833) (lf 101164465389580) (lf 1335443)) (node (lf 26941189349391) (lf 138551552344148) (lf 14497022032) (lf 26941189349391)) (node (lf 44535388872717) (lf 8855401024664405458996) (lf 44535388872717) (lf 44535388872717)) (node (lf 15369609389) (lf 118757658886164) (lf 15369609389) (lf 15369609389))) (node (node (lf 3020005381) (lf 3441023) (lf 7231871355800711905300) (lf 3020005381)) (node (lf 9002857885867424759972) (lf 9371765736944066543656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 9298077853035035983936) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461493) (lf 1071947981182058534) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117657878806662) (lf 900827139535339566) (lf 118759605059606) (lf 117657878806662)) (node (lf 2056383) (lf 8855301941074556616748) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 9372081008709192351820) (lf 1843423) (lf 1843423)) (node (lf 1007723) (lf 13288824902) (lf 1007723) (lf 1007723))) (node (node (lf 100617059377319) (lf 963875884313002048) (lf 14496858148) (lf 100617059377319)) (node (lf 46734412128261) (lf 8265042160611307880494) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040927463) (lf 698136016963354636) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 90169080578056) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 6124994650483552600078) (lf 11074084997)) (node (lf 1071961176664260774) (lf 1117015860944044099) (lf 1098986069003206724) (lf 1071961176664260774)) (node (lf 14966907023) (lf 9150449851752004452406) (lf 14966907023) (lf 14966907023)) (node (lf 132507192090799) (lf 101165472858134) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1171595) (lf 963862690173468712) (lf 1098979474081218580) (lf 1171595)) (node (lf 105015777091751) (lf 7896125290236420390952) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454570696) (lf 9150666030031676768320) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 113038991888536552793096246) (lf 127553751547952) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 156136825651212) (lf 1144009971319816227) (lf 10066984982) (lf 156136825651212)) (node (lf 499757) (lf 963864884029325356) (lf 499757) (lf 499757)) (node (lf 876645) (lf 9150593984532266614870) (lf 876645) (lf 876645)) (node (lf 1148555360443678910) (lf 138004280311912) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 57727112241161) (lf 918844288233209928) (lf 972885282792177702) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 8265105211006091182126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820872) (lf 85221547048972) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359023) (lf 891813890416492552) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764852231) (lf 3211625) (lf 101164599607310) (lf 4764852231)) (node (lf 11216124835161333678124) (lf 1144052852273938499) (lf 14497136710) (lf 11216124835161333678124)) (node (lf 1513271053890756684) (lf 9371864823832450269238) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856913489) (lf 747687708499165220) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161191059) (lf 810742501865848876) (lf 1098997066267262996) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 9150666016837537234984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 1135017065582329928) (lf 1827027) (lf 1827027)) (node (lf 135805189939383) (lf 138004280049768) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368227) (lf 1080962877555081268) (lf 9076545771971115532324) (lf 1368227)) (node (lf 8523341879) (lf 9372080991117006307372) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 10402881584) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 1130537662861443182) (lf 3547567) (lf 3547567))) (node (node (lf 828755251310133384) (lf 1144024269602144328) (lf 127555697705008) (lf 828755251310133384)) (node (lf 57729796874309) (lf 819754093865517108) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899561) (lf 747682759824424974) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408183) (lf 1044909887320621064) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 972858892767887372) (lf 1106053)) (node (lf 11068262641749675245580) (lf 117658683621460) (lf 15570108464) (lf 11068262641749675245580)) (node (lf 1044953874296242312) (lf 7896125296833490157620) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175161517) (lf 738671711003901972) (lf 16175161517) (lf 16175161517))) (node (node (lf 11342520453) (lf 3187075) (lf 82473304375316) (lf 11342520453)) (node (lf 11363716799950764785684) (lf 7527082322370501181480) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 65426780905495) (lf 900825484228100160) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867093) (lf 101166211096614) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 1135001675037114412) (lf 8781397859094644441110) (lf 1237015)) (node (lf 516147) (lf 7527091331768779194412) (lf 516147) (lf 516147)) (node (lf 1024093) (lf 8855401037858544992332) (lf 1024093) (lf 1024093)) (node (lf 136905641238745) (lf 13154345028) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8412490009117514285188) (lf 1135007169977540662) (lf 9076680879959936892964) (lf 8412490009117514285188)) (node (lf 106115624304824) (lf 9371765740242601426990) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 118757658787848) (lf 15369543845) (lf 15369543845)) (node (lf 3522841) (lf 828744803935240200) (lf 3522841) (lf 3522841)))) (node (node (node (lf 872488965) (lf 3342673) (lf 107761535320076) (lf 872488965)) (node (lf 25841409253391) (lf 1008923970718318659) (lf 135254427238518) (lf 25841409253391)) (node (lf 12249052438445024641036) (lf 8855446060660679245876) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1080992568731861164) (lf 1130531059751780372) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 11610988683) (lf 100066497421366) (lf 101165002260500) (lf 11610988683)) (node (lf 9002857885867424645268) (lf 8265006128515753967656) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 1080969471202066496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1117027414004498612) (lf 1107976778201088038) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1543675913) (lf 95668451049518) (lf 12349259798) (lf 1543675913)) (node (lf 1400987) (lf 7527172396562072010796) (lf 1400987) (lf 1400987)) (node (lf 2089183) (lf 1135024762163740756) (lf 2089183) (lf 2089183)) (node (lf 2056427) (lf 16846094416) (lf 2056427) (lf 2056427))) (node (node (lf 127005875364007) (lf 1008913531800387648) (lf 101166210220070) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 9371846805035894243374) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 1130484879725854732) (lf 16577847527) (lf 16577847527)) (node (lf 3309861) (lf 7305658325498614562824) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 6125057700878335901710) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 1135030264486920288) (lf 1071975471724216388) (lf 8781505959233624260750)) (node (lf 122059348295822) (lf 900819986669961270) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114734831) (lf 891797948437413910) (lf 17114734831) (lf 17114734831))) (node (node (lf 11745222795) (lf 1008913530189774888) (lf 972885281584218132) (lf 11745222795)) (node (lf 135802102669479) (lf 9371864816135868874792) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 9372062987713613070400) (lf 761931) (lf 761931)) (node (lf 140204444672231) (lf 138005219033136) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 157236471185422) (lf 864790095440904244) (lf 14496743446) (lf 157236471185422)) (node (lf 12953559213) (lf 1144008871808499756) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 9298239994716249522262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 1769627) (lf 3162371) (lf 3162371))) (node (node (lf 57727649128457) (lf 963880277192015907) (lf 108862791794726) (lf 57727649128457)) (node (lf 13490512007) (lf 9371909855430677545006) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205487591464) (lf 1044920335097200652) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178801) (lf 1071957875511640072) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9597689991) (lf 3359083) (lf 8560181040999756775438) (lf 9597689991)) (node (lf 3691421747) (lf 7379472340983537303592) (lf 127557845188688) (lf 3691421747)) (node (lf 5839167571) (lf 1135007169977679926) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662138960) (lf 101166076878884) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1220629) (lf 864785690951942188) (lf 135249863294996) (lf 1220629)) (node (lf 106115288719529) (lf 6715398563727063498796) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728715) (lf 9298122893429356281928) (lf 1728715) (lf 1728715)) (node (lf 9150697582724241866934) (lf 138005219573878) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29140078370853) (lf 1144013272338382900) (lf 891802890870849572) (lf 29140078370853)) (node (lf 12953575607) (lf 7527082325669036064814) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 1130484879457419272) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 16846323828) (lf 3227913) (lf 3227913))) (node (node (lf 1044936279962452104) (lf 112163272949836) (lf 891820483057057840) (lf 1044936279962452104)) (node (lf 12101532530700077023300) (lf 9371765743541136310324) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 132506789159081) (lf 138001058480142) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359035) (lf 1044953869933412360) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 82472767504396) (lf 1597573)) (node (lf 11611234469) (lf 123151745450051) (lf 107764488208452) (lf 11611234469)) (node (lf 13758980235) (lf 9371864822732938641460) (lf 13758980235) (lf 13758980235)) (node (lf 16980517093) (lf 81372115238932) (lf 16980517093) (lf 16980517093))) (node (node (lf 1006739467) (lf 3416479) (lf 7231862348601457147924) (lf 1006739467)) (node (lf 103916265447589) (lf 9297969753449839362088) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248573974) (lf 9150485886046581620800) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329169461) (lf 891803996086911014) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 450583) (lf 1144021519279570988) (lf 118757322522646) (lf 450583)) (node (lf 1564861) (lf 8855256905078282829868) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 8855446073854818779212) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933528) (lf 118760544624710) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 30239724216359) (lf 900825489529700416) (lf 9002902910864219226148) (lf 30239724216359)) (node (lf 680003) (lf 8265006131814288850990) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1071941932593037320) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 972859992011096072) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 9395896332) (lf 1409392645)) (node (lf 91276186993368266130636814) (lf 1117010368419266646) (lf 16376070260) (lf 91276186993368266130636814)) (node (lf 14832738501) (lf 9298239976024551850036) (lf 14832738501) (lf 14832738501)) (node (lf 1957999) (lf 1107970730417373204) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 810740302842593320) (lf 1098959680723877908) (lf 13758734477)) (node (lf 65424633159703) (lf 7527172394363048755240) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 8265105220901695832128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440377431) (lf 16845832240) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 153933104447496) (lf 1008901980485607470) (lf 8560172038198548529174) (lf 153933104447496)) (node (lf 1548349) (lf 8855337969871575646252) (lf 1548349) (lf 1548349)) (node (lf 193520556818524) (lf 1135030259721961556) (lf 193520556818524) (lf 193520556818524)) (node (lf 1139548161054572732) (lf 138004682096720) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8486322021408760414342) (lf 1116998268757762112) (lf 11140464678) (lf 8486322021408760414342)) (node (lf 918844288368394372) (lf 8855355985369596788782) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781927) (lf 1130494775330652172) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 91268592222216) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7305649321597894688782) (lf 7231862348606289805445)) (node (lf 35737416622121) (lf 1144037463741677664) (lf 127556503011396) (lf 35737416622121)) (node (lf 1071978770662473870) (lf 9298059833138968330294) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203773485231) (lf 118757658902550) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171593) (lf 1116999921246863400) (lf 891794095449096212) (lf 1171593)) (node (lf 105015642742935) (lf 1144006672785244200) (lf 105015642742935) (lf 105015642742935)) (node (lf 680011) (lf 8265060189303468556360) (lf 680011) (lf 680011)) (node (lf 136905775440055) (lf 138001864130628) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1843393) (lf 98961684070435) (lf 134150485868566) (lf 1843393)) (node (lf 16980091053) (lf 9298122878036193493036) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 9150666047623862812768) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 1130534363923857512) (lf 3227907) (lf 3227907))) (node (node (lf 128104447402149) (lf 1008916280780783688) (lf 11140726822) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 9371954891426951331886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404841) (lf 1098963530625744908) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195187) (lf 9002893888271801679880) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 14496677902) (lf 10134610055)) (node (lf 12282405043) (lf 8855211866882985787432) (lf 15570108496) (lf 12282405043)) (node (lf 14430134419) (lf 9150548930943806783542) (lf 14430134419) (lf 14430134419)) (node (lf 16175194345) (lf 891802896575283236) (lf 16175194345) (lf 16175194345))) (node (node (lf 172037) (lf 900827139401121836) (lf 7231862349700968775702) (lf 172037)) (node (lf 136902151184565) (lf 9150368781461153497132) (lf 136902151184565) (lf 136902151184565)) (node (lf 1663131) (lf 9298167929425630068808) (lf 1663131) (lf 1663131)) (node (lf 66528440393833) (lf 107762542051396) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88253503491431971867082756) (lf 918834384642424867) (lf 11006246948) (lf 88253503491431971867082756)) (node (lf 17114325175) (lf 8855247898978539700270) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 1130493675550572552) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 972855593964519432) (lf 3195149) (lf 3195149))) (node (node (lf 11745468587) (lf 1080976071694614604) (lf 13153894448) (lf 11745468587)) (node (lf 110514274869385) (lf 8265006135112823734324) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855486620552901755048) (lf 1130512367651176462) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3506491) (lf 9003056017858387312648) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 7231862344203410636812) (lf 1597575)) (node (lf 12684992653) (lf 136350381572180) (lf 13154844740) (lf 12684992653)) (node (lf 1679437) (lf 1116991671688134708) (lf 1679437) (lf 1679437)) (node (lf 16980517037) (lf 891797948303196180) (lf 16980517037) (lf 16980517037))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 9076536755975767752724) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 7896026211044618059816) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 7896125303430559924288) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664576181) (lf 118758397141030) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838921751) (lf 864786796906020910) (lf 10066722838) (lf 5838921751)) (node (lf 2056381) (lf 7379562415175108132908) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 9150666036628746534988) (lf 8523604055) (lf 8523604055)) (node (lf 1121530463204868280) (lf 1130534361642156102) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 88858040197222780681601030) (lf 918841539252813888) (lf 1044953871812460580) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 9371810776238875213870) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 1130538755527983112) (lf 7449927719) (lf 7449927719)) (node (lf 3408159) (lf 828752500516749320) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 6051198666989325418510) (lf 4630683653)) (node (lf 131403384971407) (lf 1080987066810892384) (lf 9076689904751377694788) (lf 131403384971407)) (node (lf 16040681671) (lf 7379562420672666271798) (lf 16040681671) (lf 16040681671)) (node (lf 69826438324271) (lf 738675561106538518) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3154239499) (lf 900827139132686376) (lf 101165002522644) (lf 3154239499)) (node (lf 11437512780695877238806) (lf 8855337967672552390696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930377) (lf 9371909865326282195008) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528440279095) (lf 138001997414448) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 1269899) (lf 1116988376039227438) (lf 8560181045397803286550) (lf 1269899)) (node (lf 8389140541) (lf 918828887621337132) (lf 8389140541) (lf 8389140541)) (node (lf 15101321433) (lf 1144046255204073556) (lf 15101321433) (lf 15101321433)) (node (lf 14093884496544365527102) (lf 138005219033168) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 22542605918217) (lf 1144019869408149568) (lf 1044936279760633894) (lf 22542605918217)) (node (lf 1630279) (lf 1008901980485746734) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 882790748511567884) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375405) (lf 118756382998536) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 9002749776382260445198) (lf 2617319431)) (node (lf 62125695672361) (lf 1144046259834699888) (lf 1044943972181082182) (lf 62125695672361)) (node (lf 62128917192777) (lf 8265060179407863906358) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 1130531059885998102) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 783720896249823267) (lf 1044916484390387732) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 8855446054063609479208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 963880277192114248) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 16845832272) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 319523) (lf 963877534721294388) (lf 7231871364596804927524) (lf 319523)) (node (lf 532543) (lf 9298167914032467279916) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 9372063005305799114848) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1130538761970434152) (lf 3350935) (lf 3350935))) (node (node (lf 101716168319113) (lf 1117002671837872200) (lf 130853024677926) (lf 101716168319113)) (node (lf 40136939708425) (lf 9298276001523035996206) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803301) (lf 16845471756) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424565) (lf 972886380290555912) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 6124994653782087483412) (lf 13355901063)) (node (lf 16308953267) (lf 7084333443002902364200) (lf 15973679214) (lf 16308953267)) (node (lf 64327135043605) (lf 9150593966940080570422) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 1130531060825522212) (lf 16577896691) (lf 16577896691))) (node (node (lf 3556941829) (lf 963864889196724268) (lf 8781388851895389683734) (lf 3556941829)) (node (lf 1116998273120780468) (lf 7379508371979579588652) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510321741) (lf 9298276015816687157320) (lf 6510321741) (lf 6510321741)) (node (lf 206716307161192) (lf 1130531062973005892) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 99517413531813) (lf 963870386754863158) (lf 1044936279626416164) (lf 99517413531813)) (node (lf 1441187619047702576) (lf 7084369475098456277038) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443580645) (lf 101165472743432) (lf 16443580645) (lf 16443580645)) (node (lf 3244303) (lf 7231790284410349322248) (lf 3244303) (lf 3244303))) (node (node (lf 15772016811) (lf 1117004870861127756) (lf 13288128560) (lf 15772016811)) (node (lf 128107668906181) (lf 9371810779537410097204) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 1044920335231418382) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 134149546344456) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p39755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c329fcc59d07894d3e9a787baa7ef1b242b642d98d060cd216ac2d505b20cd29fac54526ad4fce1fa85f6910b1fec442480f82ce06da3adc75b101d4f862c093e0a7e30fd42f953ef859e06da9f6c391006a0eb29f5c48d056204aa9f0c39927c14fa62d29356a7974f2c31553638f261e7a405d36310154f9e0af85a3056e068a9f0c05327c14f960af85a503454c562d69314a7c716849ab53e187fe0eea9efc22903414f76025933690db21b43dd529d801e007c94e53dba5be20529ecc40b09914f5e007801b02094f5642787b8a7234e4440453d38ac6198a24fc49f093613e29e8c3c5279f4d0443253cd845606829e5c5630d514f263b9934f8ff6206c1e243c387260f0a25ac39b07ee4d3a259c4b309ce12d29e3c4c90796130a9e2c58b26a14f0e15b93ac90db1fec43685c8a783168424783c68ee3213c3b853bf80e20252172c5b500ea0f5a171c2e306420b929dec57f0e1e17e29ddc57f0e2217e29d6c15f27594ee6023807501294ede3db877f91021dfa9dac5690aba4ece25183d6a763004c0078124a75f003c09353ad8b3201a40d147078cfe1c1c37742af8da21b4c09442ab855e0c6415553aba52205429d4c52b079612b296ec08125b94e9e297864f0e894b961bc92e495fb4e9c5fe834915f94e9e19f833906762c2a096c4e309ba0ddc3a44129825a006c094532d8da64c3a359c35f0a3a4cb2356c415089d18d635985550d5918c631a85530c614e9644d87c390fa1f0a9d1c6910d2632ca9d0c5970b994e7e3018662a73b162c355539b86ea0b729ccc56b00554e5e0718126a72b15442a98662a52f08ec3929296a7271fec4365391911e204c1e2538f81c604229c6c6030c654e2e17a82a6a7134b1419a868705051bc633f86ae8ddb1bb42ae86f0a68b0c549a28892a70f059c0dcc5b703714e161b892e8a7070e6428883bc8ff322b418a88070ff14e0615e937f914e1fa644587e8a6fb0e642c783bca6f70b44257537982d207e4015535780c24d5a9bbc5a5078b0e4c1e25375872601b41e3537384ee0cd29b8c05302094dbe0b385b30ad94db694c876aa6d703ac24d847aa6970f8c9a553698a4e113a9b3c1d90b6601cc0da536581121eae3d5936391221db29b0c8690fa722043e9535f8b964d760d0935ba5322192416c84f10594d5644787cea6974d2c9aa8088a6b34d04413535787260f14044881326ab223c3b548a19142228c418535383ee091241ac88b10694d461cc8401269f01241dd534d8ada1cb434284f8a6970e4c0af87b31026068c36083c6a6930ffc2f953478b4e17d29a2c8a30fdd4d0e19e838291131bec3b0c76111110eae1c883aa87830e4c1e05341911e204a99fc4e509ee10f20bdc15d02f54ce63969338a67b0e442b983e707554cee3bc87aca6731a0427c533781c60412996d32d0a6d4cd6395852d0dca1d22999c747059e0932998c365022e0542983c35d260d4cbe1a48734a65b0e14995c85910b6200a994c72b06e614a43a485af06a2144c3019322886314a4993442d885a133c21853278e560dcc3a55325892620fc3d053238e521cdc33f85850ad9041e083801302194c860b280470b1a0a7c0ef81908eab014c1db4753801a1d543a9531f8a721cfc98ed28f10a11e264458788a6370de43a653198b020ed298bc58303ae17da98ac167059a076c0db53138cd2164c2e753118aea05ea987c3770e8d4c3625083d6a61709fc19a530984ee0b7a983c33f07094c164478864a607038c095474d8e561d32701c39902ca0154015487f8b0e10dc1da4873911e21ca3adc75b10fd38067018e0109f14c0696b8866a5ff163c02a83b8a5fb213c40752d791221eaa3d8c28505fd1d7e3af87b0813f04fc04f479da5ae1e7297dc51125f3105421e52f78a1e140c5af52eda5da1e7297ac63704951da63ce876910a214e2979c72b037216cc2db874ca5e3059c0dc52ef81c60492976c8a310a14bae2b186aaa5d307dc12552e7a5b214e2972c72b0a5e19843a552e382ce16e40dc477991021de2970c67f0d511f8e288843c8ecf1d9c3f152df9122202a96ec5b9036d20ee451883aa5b71e4c42947c1912e1f0296cc89510a54b5e4518892907f1d8441f52d5901e213c3d752d38fbe222c3ca47478e561d1a968c80b1122219a967c691068a1cca43cc6030c5919ce43c8672a59b1f7c4458898a59707dc12345fd8b5217ca2fdc5fb0aa217f2964c389113921ee2d786ea90f3228445188788ec71d8c43d52ad868e4ab2963d28f11254b061a192c0849f0b9c194824ea58b05a40b58334a5870c6c12346758b8219d294fc723253d4b06391850f0d221cca95fd2a507054af63ff8793912e1e4a95dd2a507014ae60bf92b786a6088295ac33f06762cea3eec8970fb94ace1ce839f09f14ac62378492a55f0a4c95452ad8a1e1cd2955c277255307dc1a98334a54f143c0a252a5912a1ffa951c7691076124a950c35d06b62e0294fc50f0e654a762c583baa5371ea494cc88f0f65217e3b28386900b1d9c40247518ea2217c2a752978e7e22a43e5c87d0f951f1e45187c6912b225c44a52958ffa4a4e451879ca52322ac3d2c85b0f494a3e45188a0a51b0e143b2c8a111461ff21c4c7650f310e1e1c48307070d4a2e2819289867a051229ec51d06be054229dc53d099614ea943c4190899) (ReplayFast.packedGroup 6 0x2f6407c86bb213d52768ce807107ae1544a0c947ea93745c482c91632933019411481a10f6e1dfc06180972045525ea4b905b20ae413c336947b26ed525ea498469104e4a649a09497232a4ddc8b25497a92a4584a319446a92b019411485990341524e989866d22ca4bcca3b5491905611a2a47c5730b9552362d883d6a9170764a44d17f07c245eaa43d05b07c2415aa42d16f07c245caa41d05b07ce4152a40d16507ce457aa3fd17307ce45b2a3ec5970cda0f14a3dd35908d151e6336866b235151de9bb93d5a7aa4f92a3ac229012e16949af5401a0ae408404b916122de08a403294010186038c3bf812b0f6e0ac40cf5473884e4cf2a38c71f0cfe1c728c4c3e107b64622a37d46320b245c49e09162a6934d249bb546d8b2e173c4328869268220ac1e2846500ce107c8018427076e4152a35c0370ea551a62f387090e1e1a242b6544389ce13bc227541d86ea0b7aa00d16f20ae458484c902102be08a40328037012e030c3be877f0f6e067c0d082b10a9604ac06e8752a7bf1604a0c5091a8c6424c81f909127834ddc2d2822926914ede44a884aa6fb025c11a935f81864edc0d0534ba3260f848cf534990361ecc0d053338b6606d2997d19307b6461a44bc4dd112d4ca6a0e81a4a62745bc3369194a623149c35652f3856204a2967c8750c814ab62dc83d6914716ac1eb489789c2113a448c5a32695223e281853691170ddc99948838b324d7a440c599262521f602a937c90ef059c979487186920842437c05b2885218e02f93de90c301b4a00485b87264f0242cc15d2621213e391932e88634ca4218484d8b024d220bcc15d02f105de0ae817682fb05740be43a987220ea21d7c391075d06960af81a4833f057c0cf43c787260f1a0d0c15f03411cee392873a8e831c943a0473d8e4a1cf2425c7232559201e39192ce8e671c8c39943c987260f2239ac7230e691cfe392873e8f4f201c3d3479b900e1e6a3c7c8070f1d1fce42d87f29047216c42c47fb90b6208a3c6c85b0f191d763fd875c8fab1fec3ea47818ff61e023b9c7fb0ee51d6642787589033213c40c482190fa208240ec87d10391f7e44587de908f225c42347f1912e1fc23c1c8970f05038644b80e0903f225c40f4601914618023fac8a30fe91f9645187e4909321dc441482b910220aa3abc8910ead1dde44887768e9f223c3a7460190de1802423c8710c01153e431854e908b21842a744db909a136a421c84709b51fde42484da8feb210c26d47f39096136a3f8c84509b50c563fb83148fb31fcc18a47d78fea0c523c1c7f1062909d63ec82748eaf1f5c13a40e18f060382006c75700191d3e3a7800c8eb31d64006475d8eba0032a33c5630c594fe603393f8a76b01fc9da53e580da4f92172c39b05c94d9e0b39366a6d70e7c9b553a78e564e9a9bbc06d26ed1d561cc875490ff0e6443f531987324c6298bc5ad262d03b609e80ec8d131cb4344420182d208023a2c72b0e891d2639587488e971cac3a541b582ce06d20d9c1670365064e0b28192832305940c8418d82ca06320c7c165031d06c60b381b0876f0e641db43bd87320ef239bc7290e6d0f5e1cd83d6850705ac141447b873e11ea0c5c165031551961a5929e87730e641dc43b587320ed2a1cc52f287150d62da9434a62b01f498a533586ee4cd2971c08125c54bfe1cc92fea8c7019c036904ea8c30ca419182dea8bf1dec404545d8a8e1902a2dc1d925b951661428106a7fb138422953eb80920fdc04a535f838a4d7a982c3fb0736128417252ab8c0618aa0d1c59703464c149d048138b0e4ff23ccc375255509063cc831510b61fda0dbc1d900e6059c9b385b3047a09040db47bb80e607649f747b38ff61eea0d1c15f07261ecc40981a327d60f1a0dbc1b726bb0b0c19a5313838a057c989822b26b94d7e0af822b0cd24d7aa2bc04908024efa943c603250d4d3e2cb934ea79f4f3c2e5545589de12daa29c223018551460b382cf0b6e06ca14cc4150899043614c810ca7df059c9f74833912e20ca1ddc3990775513e95e837e8e0f16dc1678706875b0e441d6544d8e261312a25c15f034551261aa8334a793165c9e441b980fa059c16d81b8a88f165c1e254458a8e172a96ec16725b9033e067802aa79b057c9e652dd859a4b72a21c59927bd51062b985930cd2172a9e8c59727a14fbe2db93eea87f014c99b543da5a24e829c9c7732726172aa1dd3930ee550e6330931aa86f1444a1953b380fe4eca223c44709f150d61cd807f09560f5a1ddc05307754c7e28d931ea867105427c44558092077404a445188a213a422a54318eea50be061877b911e1dea43ac88110e950b69aa8264a81b057ca06542b808a0252a14c52f25651fbe45187ef06294fc62d593f0a7bf057c0e193dea84f149c2a154258cfe1ba2a11c57d0c0619dc31754218a8a0f12a0fc16725b950769db80c2910b1b1c44287baa8370d3c110541987320eeaa0bc3c5282b030ca09c77f102d50462d485f4a81f13bc27484aca81b06841349355a6aa1ecaa05c31b04894ff61cc804f27f9502625282d10251501e1508304852b0a6414a8334a80b105422954038542041a9d9c5ab07360fe49d9540187260adc9e093e527ab4f5440c53ff873615f402783f527fb10ec1dc53f18b024fc29fdc53f098d4c361cd85a907f2)) (q (ReplayFast.packedGroup 6 0x169c11480bf20361d4c01d916d0b0251fc2fb841f2783199423252cf8aee0eb28b3d377102e1dfc03390f30452030c04b910181b2404a84fc2e52956466a827c1bb03ca413c8ae8067278245aa827d4ab03ca45ea628c0d920412f7608c811718a10b9622a8b7717ba4114827905b20a207148cc8bdd16ee413c22a905b20a20b948ce505d82360f1a172c1c50cda1664822808f01160b9482b9377102e4d04415886508ca523c2e5841f29864152172c1c50b3201a4172948d20c241749e1822b11061edc2a392ce97bb11545bb919d17ba427c06c94c100c64664a4b910122ca40648ad8597012e19b41e288170efe20ac06184650232094420f947519da2ccc024861b07714406031934b26ee206c08b87b3034a08a48bb509f97ba11545bb919d2982018c0f481bb011e036484f91010786205c9a0882b10ca459c8b2901922b6165ca59866d22be4eb623285cb083e530a8b3c11728ed4406031848f28de44048b2916722b6165c386866d078a4ca626388170a625242880c11f28ed427e8ca916122de40842cc941297bb11545bb919d00ea52341eb859117ba025401680490086011484f8679265251e4880532980c645cc8ad916d2036424c0af8391012e51cc06f9498a1fb467c0e29162a13f43f4878909f038a43ca8ccc11915752f7603a83d70b22523422a8b77233a06ec84f80d917ba51e433c9101823233b287fc2290341427e87e90f121fe019411a866703421edc94c887510ca51143204455a33a427c880904f00e64ab4a4f8455290d44065bb909f208a46648ce8069220252ac82b949f0b4a1604a3f841f26524eb438a94c7098e17ec83085310cca123c1e4935908cd4eb684f9052a6532ddc84f9045233a466488081e520a54406a43905b290601d4172948d0b3201249e2906120ba025482f82b70dee199c0dd857110da4eb284fd199233a427c03992ad220207742d68095009252fc8d4c715231f15f42fc5101a13e01cc9569199233a462402484c1231e0eda84fd19916ee467484f910123520364882806323360f6ca448715098e055c18283030562526c80f916d012e457c2d282292651526e13b93c50b024f84a6382ad062e0b9aa44d15d233a466484f910116ee0364882919b297e0e4c9f0917702be018c114901d212a025c06f8037290b52dc06147818f02030aa40c41f084e4614a3fc0490b020ee28d4d10103ca460a880d09f23322ddc8ce94a900c646a49a5948928fe03648809485292e025c11481c501861dfc40b83c9091e46ac38684c4a8ff4d2c8ce8b772952018c06c9101290a504e04b932ea69716642d29194a35345841f09164a31f14fc3565101a04a0f84810509fa3322ddc8ce807505ca228ca4683d70b224404031934b012a01240219481213e025c8d48235299246ac1f3918ea35346a41f3918aa69746745bb919900ea0b94451948d07ae164488080630aa206ec06c935128fe427c04b9481265f08a49af5101a96a43f4878910321fe01249e280650cce08d404a9101037615c437b886d034146668ce932f23324162997d32f009201cc956809503ba4d2a8ccd19d265e2ddc8be949b269643ec2c081e500c603648b89023012e531c8cc9163234a1694114848f0186504c1e451998b02531c0319161045253148cc94c9856e4ca2a63c5a90e1617e2a62c5910b4617e438591988f03119c3c0882ea9374cbc024807507ae02542c881bb01b2526aa61c56f07715306878806521f243f487981c5278152fe8bd83db22f152f62d48703284952ee8bf915d038a45aaa5cc545075552de3bf800ca96b43f41f390f6a96700ec2cb947327b60f1a9c8c03b28e6165c9c854b1a02643f487c90f70b2e019c01d939128e552be415880ca65f4cbc03a88a3230e0f9c8cf45d190ca173e2e885450b9d52b69898464a95701d44514e799cee39e427c54a9a1fa0f8487c424f86ea093aa53c32905cd518ea31904f28ee4ddc2d28817103620ac3d9846504b20692a52c4270755528e3be877f25be205ca10d421075552862be86770bed527e82b83db20a95276406882b08ca19b482854998e9e20225bbc07116ee004c0935497a32a45840e2916ea91701c40935475a032109c8af546da5a2523aa00d35b291d4c0e8bc8427203946268c4919507ce461284fd02507ce407a848d48f0ae600fc43392df07592dde038809500e22ddc45181bb03ba07948ae905322d645ec2d2822900ca06843db877f0186025c06c901c96ef01c4042919d012a03640dd8b77213e42440ec905322fe45ac8bd866d0b2e019ca3683c50dea205c41584690a62131c8be5091837650048489497291614c437a84c728dd42468ad947528ee42441589302a917522c82d94938cda51b2a45d46329264f04a369164a8eb518c1c9905122b6406c0af937728ee025c01b881b05621d7406e812aa13f06ec087919d07ae4ab4a46859117ba51e484f84c102ae19e46768c95027214841af87852526054284fd163213e41629bec41f08c9427e0dd949917bb41448ad9175203601949be4b7780e202540dd80d9233a2ddca459487290a50041f0946322ca51d48124b7780e24e5c8ce807101b202540dd92ad07ae1644a4d81e90aa25234a1a949d28f2130429f86790e8a114c094841505920bcc17583b9049a52045bb822929052dde5e48bdd16ee) (q (ReplayFast.packedGroup 6 0xeaa9d6c3df07894e462bd94a4a6fb16740179356a6cf09dc1705361809e4f7a9a5c089265f4db40d053298b3a4d5a989c5ab0e2a4c0e1fc85f8a5e70a7408151ab8b7206d28d4c66d07c2172a3bac74f0eea02b28d2c82b08c9468e0329412a34300e4104817aa333101402381e3277d465e41a8842a31b16340c8518b84ee0dd4170518584ca4d842e7516789ba12c287dc0470129418e2a8818ea0b701cc04a5059a5ae219c2e5505583ca02523ccc80f036a06443cc818ea0a3163c0c8400d8ef20032812c58f031d408e023818aa03f14aca02501d8a5612b2809c5992025406e2cc81c7034140662d2806d04564d22801c5b9019a06d273ac573287a427a3bfd2f9082a1374226477d8b2e0f841e28817268220ac43293ac8ef7090c2a4c5b325e10b961219332836f51b484f41a58d3615b2061c0c320b2030c172840120aa101482d919d07b203648018427293a427a061c1a50186077403980d90b5a06d411182e5080610141ec919d036e019c8c39023012e109c01d9050836f030c17285bd203104363cd81468187069417283d90ef60efc033901d0f76036408691ab204a168404b83c5102e1dfc061822326ce1142086d19d0ef6019c17283d90b2e0f149a08865102e21d4415877f102a40740d280d9077e43dc87d84012962406c234853122ce04343be85c6821b165c06c85470a9215cc8318e751ce6407c8c581b7008a043280dc0d9203543ee03383d90b2e0f1440b877f01b245c4811809722be030c8d0822326cd406e33690fb20364d9c04b9452a3030dbc1c7517b8076109c8b7517984261f0c3eb51758a6e1fc4429516f88ca20a441392df2682508280ed19d05ca0f643bd901d080246b40338597078a205c415916f08ca0364981516f8cda45aa8b6c58722cb10ec1de501da03a467a8afc06727f208b4a0a501d8ef60b9403381a500e60f642cb83c5102e1dfc8af85b3012603640da82230186025c80e515f877e114287dc66d0cce45d281fc277054940862db81b48ef70b941ec919d0ef60fec81f901901b2408484f8427101a20aca56477ba3260b948ce81a50ef6076403980d90b724b740da8223207e406481190fb012e427c031942f10111dee8bd82e507ee03648d682e507b246748bb866d22f24c0c3bd901ca20307fc2b650f989ce13bc22950f7859a04a284cc4ed09ee113a831c22d0c8141862ad862aa03340648ca8405232540661fd83fd233d314684f842720c11dde21087f4834b418c17283d9233a1ddc03381a522b6458c202840122ca457c2cb866d0ae60f1440b93411056219423485c70a621df637a84c2834b1ddc03382e507b24ddc40d87b30b4a1df411481a5022e1ddc03382e507b24ddc40d87b30b4a1df411488170efe030c04b909922011df63bb82e507b21df48798c51080645b406c9377102a057c03383932036025c01d81110ea5314617283d90eee4ddc40d87b30b4a019c1df91770452069484c811729811df69bb881502be019c1c9807101b2406c04b9397024e424c06e946a8eef0b941ec919d0eee456c8b083fd07ee459406c915f0cda51d480c877b88ca52bc84f4777a33a0b943bd877d080646148b783d918a208a403287768efb45bc1ec9195292e4c4c9a5949525322194a47903e8ef701941fd83fd01b2408c8cf9171012e16640e2932e8eef025c01d842701861df43bd92df0eee209c1d580ad08ca151412f932ea1e314c40ac5099a5e6069284bc5a70afa19dc2fa50578afa17d280fd2df00ce0e4c84b901f01be025c82b8752a0c352bc232503fa0c20fec81f5061a3260fdc8c3505f86ee0cd282bd09f006e425a829c897284d41162c383bca07f10048c25013a92a19b4a004b77878a199c9e749cf90ca11569a0937685cb46745bb845505ca01cc95689cf208a415c0359013012a00b40248043008a4154801903f084e426482d85ad21e24ef4829905f0f7615dc23f9061075e4f6c42d509980d64e42809c1d920a5273e8ce8b7708aa0b9403992ad139e077404a802d0092010c2d681b50446404c022909921e24ef48d48063044646748bc901d260642548c0809708fe030ca2f83a8a1e316b40ee918722fa1eec9dd909b234a468c247847f19bd42660319185204242648bd809729024eec06191970efa11fc2bb92df075d404e87c90f72026019c04b842720a3528c06149cf85ca01cc956845516ee4674828806321e202540168049008601144e7916723324ca48d685970cda0f1440b9341105621942348531098e1bd438985c70ae215cc8c65329a30e467c2cb83c5102a4b7c84f9022a33345fc80e939122f1459e8b9916d2722406a4e7c063232a461481090990722427c04b80df10121d3c08c89cea1e346745bb845505ca41440318073255a06ec0ec917b22d6023c06c917d22fe165c3369493078a1bd4994509f807651ca828c073255a414404a8049008652c2828c1d921e9413e1c7831905b90b96827905105ca52ac82b8b77208a11548ce80d92006427ca3182b117b9427e20f842728fe4152827c2e508aa2ddc8ce904f213e459c878915b2332036480c809700ce0e4c0888119139e0f0c40a88170ea61dfc415803b0186457c12c937d28fd459e84f8067233a0e4c5bb845505ca413ca55815f0b4a4ddc40a8817103620ac3d9916701b2045c0888451034a) (ReplayFast.packedGroup 6 0x144082560b8c064dbaaeac13d2ba958262b985751d7201547355607830a08829ccc13d027e15a49cc5605a13e2034415842707ce1192b01d5ed0e6d580607d8cd2abff156c31955fd80ba0222afdc015002e15f419584f30cee180c2f994690bed57e63dc8819079157de1ff87150bf157d62d685f8abe7073cadf55f1812e02b2af7c0fb167d57b62bf870f0be557ae78995e98892036a78bcf1707c63cb2af3c80b0111579604280daabc7392c76a95e1859a4ec2aefc0531c1a577609e812f1cde38fc16681248617147418555db80a63832aeccdab025e36c2aebc22d04c957562518126aba716b40da53558456167c02f826526aa0682ae8d5d1045a08a475355d189ee13b427284f31bce08ac70055cf9d2608a46f855cd8736113aae5c0930815572604985ef0815571e9b68088ab8b0d7c1c155c3ab8606f40e48d78ab87399c0e18d74ab8357040e581c51ccd570673e81bd1d4556fe2cb935691c704f409f88e311c200aaadec119029d524e2dc8081292556ee05581468c1b183430c856cab731fa440046078e5e181c27c55b78a065392adac6170c1615b2ad9c69f0d4e15b2ad8c51b29ae4c7429b55af8d721a3437d55ad8a32146c65f55ab8aba154435754d786ce535aad4d2db0a6d569e27784e909610c2e0a98215a5da14da107c2150616083aad2d28f25260db4ab681530c6e02f422b54558a56515422b5245a48a3f9c1ef925eab470f6c1f48fc6ab430fa41f38ffaab3f492c7ed83ed24ad56760d38248ab37032c1e98450aa371c8ca8d5599a8a6113aacbc46f0909563619d82532b19541e18d83170352541a210c4d70842120aacac66104910936368852d0e91092612683230491564e06686530495564636893a6ab1f1b44a1c558d83e60842ac5c1a705c55626328889aaa37546c39a5587834e5616a308246ab07201426d55818a52226e1bc874a851b1a441a4929f1132226c3ef87c3051955fe2db81b2aafb1404403557b88ee03b2abcc3d30d5955de03c81b0aaeb02ac108557383e6065c11c5571a83e1142a9ed53d113155be31e956d86da148c39f556b8b82097c9075569868205bc14855678b12063aa79c0ef29e54f4e2ae93d2aacb142c39a55638e4a1af413787f90e795586a2984c4aabf1d049488154a5eb02f497a555d8a5e4c9aaadc07d036155668bb95578b120632aaac6d30e91554e3c187e705711f363d287cc846f065c11b428d84be05bc10683130519554631e873aaa9f09bc146554d83e6224c44d87c70f861d8c11c820d038219c2a6bc51b29ad552e0f982550421213e285884eaa930c4c102828ca59b1a5c96655478ca60334229554587aa1142aa1c6a30e6d550631b873eaa7f134c242553d906a1212a9dc41b018e027aa9cc1ad273554de36e86e32a6b186c307856ca9ff147ca7f55338c0616143155531913e5382a97c3450d2e1cca450c46f0d761214450873caa17144c1ab852906ee1d243a586132a1554960599524aa5b07dc066866106f2092aa95c17f054954a62d685f2aa4f18f439f5525815e00aaa91c17f03cd548613b82a8aa3f10f4a8ec5872831546e3f9889ca5774aec3994767851e1d9c41c54d98a4653621c0c3812a334a9439a551786ae545628987368ff71fec21455138b821bfa966c345259a1ccaa88c2bd2a1f1fa43d0550d8b6606caa85c5af26455426947873ea36b06fc8da550781920912a82c79b1071540e402888caa03225439954ff8d761cf2a7bc5c129ed53f62c48190a9f70d2c2878734a9f305fc15354f784b2479aa7ac3d10ad953ce34582a88577065c15d46738c7a19caa78c1df21f553be0669384a5df01fc97746738ce61cfaa76c229057153ae42593a504191f5e13781970fae1f2c11c54e986da1cf4a73d29102a5539607c8144a59b4b3414754e38a0e1a3c39954e18d1e5192a6fc761114d537641a8480a9b71b1439e54d986ce535e35e873ca9ab0a1c3f754d3850e084aa68c3410a0a02ac0808148a99f16b40d946f98df21d8444c4131a99604c23fdc7fb113953363b08700a9971e4c3c354c9844207ec31554c7a5a60a42a62c0510315530e08786b505c153060d38244a97f160c0c6510ba21652fc036806b1f1952fe8858faf00d23e4a885c05d00be018488554b78af64682a5ac5832967011c0c754ab87fa52aa9f9c58127e552c60718e02a95b16940d054498d5e1aa413b9448a9534d948d054a58a8a0682a51c29d020d527e37a85cea93b01e43bd549b80664d94a3c423b8b32017c80d944b04de0d8c11d87cb0fad52662cc85750cda172aa4bc5290e914b3e23f92ce85cb01e417242338aea00cc2cc805b0eda1dac96b929910b205f4437901b289609bc1a0822f04661fbc3df8210a8b34b5ca2c541380a2504aa2cd45902f9524e2c780550f31524603e82cd101d5226028858d05460642a43c04f076d520e1f99418a9030fcc1db54798aea4682a3bc7d304c951d62cb83e500664e4e2ba93928c13182410054738aea164c3349059234151be017805b01114b760e992dca8db128c1f992aca8d7163c02a9418a8c700bc044545f90d61dc40445393a7260222a29c49d093213e2a22c41f075550f611a901aa85f038c9794b778b262ddaa0ac20904c9111e2208446a79b167c9e6541383c2160ca00c29d03214fe620f93cf8af6)))) (q (q (ReplayFast.packedGroup 6 0x4ecc17040a59da20cbc09e8325027e3d540528d691b1635e43da95e9048e365c115859f0cd621d47018d750072082413287d10f9e4b5c439945d02f521d66bc8d8b1ad213dc19284e5065610f46c184271b1e4c349d98d9d05ce35c415b8b828f6b02947aa857d037635fc9898d8e8bff15f419584f30c06425c2b687110e161a22052cf550afa3b4405281bb03863a3c9898e9e814b3b447aa85ab073613dc27280a51b6a017c2ff87b5087a57cc044876b25324f346e993c107f2372a3dac5ff014a36d402f8ed1027a04fc70195e91b62374c044936d279917fe0528dc71eaa0fa46df8dcb27c24eccaec40a59eaa16ac1cd80a50bfe1ed474f93e1276638440978e408f6b02941cd8f550b5617fcaf4857d0f6a3d249f093b319b11ed602f831d065e04fc09e8e0304420f640178ed1064a18dc115859f279a091c3da87b725ae20ac43a866b281a0df40ac85312bbe119a43ac13f027a380c8ce820902ee238c07c80531c4517fe1ec8ed109ee139421e93c12c32586c02f822b279a1ed43db92d70fa617fc43a83e91b0e467243acef71ce619aca0a45ff80be4f343db88750fa6167c11583d90afa04f418e84ed09ca04fc0b2802b2c3a1994a06864104ca0df42ff820302b218cc2a18737277a078476e83e91e1958761ec857d0bee060431786310bfe51e4320866b1e59586e74d83e91d25586679a83e91e014f062be832f027a0c7409f86030cee18bc2fb82210302059401540a59da23d542d5857d073613dc197813d063a139409f80a5087a4f0430186770c5e18ac1108165005615b40c090972c071a6c39b53c1805e16ac1cd813d027e580c0b2802b00a2586402f80890eda1dac3b792df253220ac9e68f351e0238c421392cf1eca3d241fc93c12bd95866b01813f027a0e6c0b2802b00a25856708812f1c824ecc74f5603805e580c74d8e931cce52dcb07d2d52721580e017805f01121db43b592d725324f3474094b71e0102967688f550b560e6c197813d063a04fc70183f5044257a4052805f1d6502962be8eb3005e02243b7882b0ed64a643b692d7027e04f4701815f279a3a0410494a902ee23d44798a6f0af200ac0f38f6500a61c4471885f301e619943a980a508ca3cd27aac77b1da2373c6c98f311d46580caf48f54ac07017c0e1802f027a04fc335822b279a1edc3dc87d30ee20994044820907d239f47018efcac03578472e515f9b6a3a9c74b915f1bcd57ce01780351b7d4bae975862cabd70724737533ba67602b2a4dc7110e6d51e618e84e52c0536c6019802f1b65361e0e494b69adb3c341ef8f268ef736c43bd83d91da204f409f94730b0e380ca4d8d691aea362c1048039039651e41f087ad1b0e1de42248d6d2be2577e20f83b4a9371dec6d883ed07ca57aa6d8c77b027a04fc6d88e0328e751cc1f583ed1ded51ce6c583e71b0536c63bd8ed11b4204f409f81cf07d60fb41f28ef71e5a371c79a919d1e260e64334820928f21eb43e9826504563a6c0b3946d0056394c029812f1c453366718812f1cc127667a494411df51dee7688da1039e1dec6e58dc70cda5854b0c8db30aea00cc6d8877110d6172c2c995e91ba51dee7688da10ef62764b0d866d1e812766af484f709ca04fc09e877b1c0610f47688da128e616f44ec866d29363bec207842719b1526e7688da10ef62764336962493b304fc09e8e031e5a3cd477b86692c3d1dee7688da12be61dec4ec961d2c4d27667688da12be61dec1cd9473039e16f409e813f1cf64674336949b1d02164c0db8e7307e6276455f802b2bbe07aaa4dced11b4257ccaf4877aa8e73b446d081cf0cca583c01796012c3656fc3bdc1cf0b7a13dc27684e509e639e4a4d947300be016c02e8f1d1d2e37d472782e50ef60b340f7562b9de651d4739561b805e073c2de84f7027a139409f8e03087a102cb0d9629ab7e3bcab0dc02f2c363c4c2cb80612c2d586e0b2813d027e109c0db89c7156e165c015818300a2300407c8e1eac033684768960f0b7a13dc09e84e5027e0e6cb0d8f2d2c4e39ec0b28e0300563bec21e840f00a2109cb008e26ac4f073ca4d947300b63d242248dfcac373b446d0960f0b7a586c33c5625873604f409f81651c0600ac028961f1c3a588eaea8e4b825e392ab10c5630c65587e1cd81cf2c42219c96f961f213e04bcaea8e52ac4351046288f34ac371994b0e839b005e073c09e813f0c0616c4b0d876d0ee24b7c4358e8702ca1624701961f0ada3c3484f948f259e165479c867f1e79587e09e813f02ca380c01580511c46427c70e561b805e51bc044805d2baa586ab0ec1cf293651cc02d805d2baa3984b0dc4491bc5583e33281cf1b96371cb0a839b2c3236cc2ba80331b621db43b892df25ae21ac0be94991b6a059cb0d85cb1b7e164c2ca83f31ba6583c250948cac3719940e785cf0dea0a146d980330aea0c7427283ad2882523c3498dd30b2216546eb86032c1e4c8c31a4db1811201746d85619839e58541cd813d027e059401580511b5604bc6d8d5d51b61585609e813f1b8658542cb80611c0636fc01a9617a8be523aaf9c02f2be558566d98dc328eb0184a3a561389ee13b4226515f812e457aa0bc09700ce505ab08c1cb28f11c1e2508706ac1f073c6ed8e85293651cc030805b1ed23c8c2248e04878f01841e3560d827a) (q (ReplayFast.packedGroup 6 0x29427b813d09da139409f843d116600ac6d395c11b6b508c2294da78122023c5404d9d865e0ea418e8d6904421dec0528ed109ee04f427684e5027e370c6da8da71b660e6c0de84531bda00ac024843d1b7e3674a1190131b9d37b627684f7014a1dec192832f048a0ea46e18d691b663b446da81bd1b4e08a4229831d0442156445a8093124612d46cec4f709ca10f46df942307ce373a6c3c653048d360e1048e729ad3029427b813d09da04fc0b2804700560e6c2278b4181ae0292471c4050bf122ce1cd80a51da2370c779842701ae0e6c74b832f064a09146fa822912591dee052813d027e0ea4789839b0ef60594023802a8ef73a6c6e380a51da20cbc18e83250442467410481bd01ae09146fc822914d6023c47143a9877e029427b84ed01ae113a195c13d027e22c4459802a81eb0efcb0940a58752362c0528f1300c2361c7688dc70ef603d427b84ed089a113c6b48d931d360b945a081bb065646726b4c0a507523c4c6c58ed10ef603d4197813d063a04fc1ec8f1707be0ecc77b8e0304410ea6768877b014a03d427b832f027a0c74276813f0752107c6b48d87089a113ca1182211c0635b45a08d83084e3bcc7498d9383864fa26c1cdc31b6a16946c14d87827a04fc6d88e032be5360e9ab81c3039236d46d98dbb28264c54aec4d698752107c768877b014a03d427b832f027a0c74276813f1ad2109c6c18e030442364a1d4c3a91b412d060eb82e4951f033406d49c5863a13942f985f72936079a1d9c57d13890ea6768877b014a03d42be832f027a0c7409f83a907b20f8c1f48f171de6380c11083b31e3a271630186770b4e51e431643b389ee13b431b844c87533b443bd80a501ea15f409e813f0752370c03083b30376070c0e48db51b6636ec7018e472be636fc332916e8767018409e813f076636cc70195f31b7e2406044876d25be4fd41d543b380c215f4768832f063a05b4019822101121db43b5876f25be4d0441593cf1b7e39bc6e986030cee508c31683b326ee36d21d4c3a91da202944808f268f571eac0bb4901839200bc030832a87532714768877b014a03d427b832f027a0c7427684e509e604fc1d482211cf22a3c0dd95c32bd6059c98a93ef1c7e12dc742848f12022d04aee802b2bb64cfa547c061005e15f49be80891d021dac301867728464d047aa43a9938a3b443bd80a501ea13dc09e84e5027e380c21e83a9151e078476c4a8f827e04f40b28d8714e2230c0158051030a387c07c8a8e9b0f070c6c38e96875300bc76880a500c20ea440d8773011206ec0e18d9c878f3c041e38df09b3b13dc276844d089e0b9475943a989ee139409f813d1c0610f44e28ed10ef602941d480f4878f0b9474943a980c204fc09e8e03005e36741d483c71bda4ddc1e294b91d2537b6a098061027e04f4701857d262a391c332917b1c9638721e3d41300c220443b98089038637b409e8e11025e390474f9409024e3abc24685a1078d37b60308d9d27de37b2723c5ad262e17d438a84089bdb0f142d08f708753018409f813d1c0600bc76a83a903863a3c72e88291c8e20343bc95f11bda0b947378ee89c8f04fc09e8e031daa0eac2a283c72c1a123470c8127025e391a72ed2df28410ea609f813d1c063b540b2808914e2230c3b6802b25be01440c283a91c3204045474d9d83ae07849bb8e8e938b3b443bd80a501ea08244e2876b2682367472e4e6f8cd6119272ec4f709da13942798e791cde018472e81db262a4fbc71f885b1d093d56316933f076639769bb8e6687670e642d3813d063a139409f816726de00ac1d996030be5367610184f7027a13b4272813f1c0610f46c9d42308992716768877b014a03d44e2806100be017474b8e4f262a3b624e2ced1041200bc3bd80a501ea02240e189c51d2e39dc6c3ced9262a504c727812f1c3d2716768825f038608243bd80a501ea04f409f839308ca209c9a083c50b2216744e283991c06399c74085ff1cdd2716768820904061dec05280f509ee139421e94231e0227144f4ce811dd2504c71849c5805e028c07d80f1075220244f4874e81eb13dc09e84e5027e373c6c98f311e3200bc1f1839300c236746c382091cfa0594701843d08163bf44e289c7014600ac0288e2d01ea1db404481c3025e3a8cb008ee481eb4b7c3a980f50751361e6e78d931e623c646ce83e309ee04f4272813f1b0e39f40b28e03087a102c59789c7005601440c28e2d01f230026c3c06107c600bc6c34d9d80c20f8c017813d027e109c77e8e031cfa361e0e4832ba7ea52a2052c77b014a0cac6c98d87027e04f41cd81670056014c716812f1cba51b47a24d879da21dec1958f311b26373c09f813d073602940b3802b005a3bf43e78e7d00a238b46c38d97825e39726c3c13f027a0e6c0b3802b005a373c79887cf1cfa4b7477247cf87d2583c6c3432b827e04f41cd80a502ce00ac197831d065613cc2be87cf0c0619dc9b78d7903ae0884317862d267e0ecc9f892ad0d9635fe34d86889af315f41cd860326de19dc2dc84f709ca0cac279941f27e6425c366843d0d121a6c31545ff82ce076c2ff4d75a356400c1254d719df60fa47964cd9a8b21db243ac52329d11ed62dc87b5019a4bc23e7c0a509da13dc3e784528fa304bc72947cf819a4b8c8d581db1dc21ed6192832b261a) (ReplayFast.packedGroup 6 0x526474947af9bea0e6c79c8e1f065635a409f80bb040639dc42c87af0ee239e6044805f00b603546f34e77827e02ec10e820307363ce46b48e6b1cce19b402f85990ef60224740876b0ee24a64435886f291e39da70fcdf507360cac042802d006a00cc0188f3922da387a73bc449262d387e7398e1d0b12416410e8193053a07b26fac32b1ad2584c3018ebd1bea00b401a8033006239dc3368e1f087658ac70e8589043a064c14e8ed49c3f04fc70f4e77827e393e9b28e1f817608748228e729beb37d49be8f129beb387c6b48e4f0eda0224030805b01aa37d2727cd6909ee13b427284f3027e4b7c96b916d1c9e4cf420f80bb0406087442c937d1cf1393e6b496289c3f180c05980b5009a012c0278d691c3e1db4044806100be017474b8e4f2bc23b6270fcd6925ae387c70e962b1ce619942ba817d0c5e0a242c28f049c3f4b5c96f8d690ae60eb49be8e1f1cee3d5607e817c9d7b35a409f8ebd00c2165c9af80890eda1dc496f92d710d64e4c9e080bb2c12172c3328f54a783107c21d8ec1267a3ae29c9cd690406087442c8e6aa6bf04fc9af537d9ad256fa9b6c20301754d9621d8ef6a62f04fc6f893171bc94d7e016803500663ae4735931788764b9e10e80baa5ab00b49ab51ab805e364a195c0a5001e46ac017832b1b7546ae0528e53235601e479392e71d8e4b546c98ea2a5fb4c8c979c4ed064a1d22973c59707ca35a49ab52dd8ae60eaa96ac3e31e6146ae7299098a2f73a8c75394411d25394e04280a51b8f01ec06d411d9bf2394c6e38e9b22f600bc04b8229023945ee044946f06553a1e97387349ad306ec74390591ad1457e8af8e8aa2df0bb40945059809a4162743cc511b423a1c0e48ed0a0b3162410e818ea0071c2ca084f71820a0ab27aac31d09ca18c431785850e6d3cf609e813f0aca159c0154c5198a203640524c5189ee13b40378c50823b04743b54f39827a04fc0b3808100553bce2bd80411d1f4d940bd4e5d817a113a725c07d059a06c22a5c2350b3e4d7a08ec15f253206840cf854b023a1d3a723c1bf07da16649c94e3f8a46054a703c5b507ad376ea3996171ded375e2e392d1213d373e7608f35279a3a6a6dfc34b0e6936d694a83829b6702048d54d838ffe0dfa6b4c4f709da02946b48c5101b535e61f0947c9ad3032c0524c5180ea113a53bc4f709da114a538c52329b24a449984a6f8196036a459c3e326f91dee115942d279911ae05e80da878f10943fa43a98afa17da195c13d006236c49798daa84cf01042bd846b296d029605283a91b06099c1958f3103ba35e2195c0a50752059c6f682671dee360c2d9813d09da13cc09f83c7101e0cac2c48047032200ac1cd8f131dba4fbca489321053a0bb479e8e53096e3ce4711848f0dee11fc696432b84ce3b441d483c7014a059c6f68ef709ee139421e832f063a0884459919d03960cac538809114de0e8c53943c7814a0ea413381d91db9099e05283a902ce37b4768813d027e36cc13381bb03ba07546da83c71dfa39f478c8427007608242bd817b07b611ae96a83aa878f13dc27684e509e619b41e3846b213e06dc40885970ebe584473c446b9de639cc2cb96110aea4162133c0a50752059c6f68dbf14ee099c1e3c3e107ce3bca133ca771b7e0ea46c185b3036a088c6d98637014a059c6f6819504ce3bcc1e38597282d099e09f813d0752059c3bd802b0aae29dc7688dbf0cda360c2d981b50446203c1728db309ee13940528ded087a0c74276832509e6109c84f88c3101a072c3e9882b08d614c40ac837d071e099c9f7949105d2080c25b819301851dee7688dbf0cda0ea405281671bda360c6bc8db3065e0c7402382210ef529de7688dbf0cda0ea405281671bda360c2d98d79036a36cc197813d063a04fc1cd802b008e088453b877b98a2011c3bd8d69012229ba53bc66d07ce194c3bd8d6914ed36fe1d484f709ca02940b38ded087a360c6bc82e51da236cc197813d063a04fc77e842721320e6c0158047008a088473e8e2d041257ba6bcc2e509ee13b46bc4db38752360c27b84ed1c0e0b946d98dcf1af335e42274db39da20ea46c18e0705ca16cc0da8223014a059c27b813d09da04fc6d980471bad36ce0b38ded1b7e0f9c33684f7027a13b409f8db31baf57340154db39b66072c0b38ded1b7e01042b980451b5636ec9f78ddb0b2a523c848886710d211fc96b87d31bae372c0be82690e260a141be83049c0f02941d481d91b75360e05283a91b0613dc276844d02ce04f409f8db58736023c0154da7ac223676a3b87ac9b070ea419783251aea584a6b4cefd039639ca5a0c39b089922ce6e3820923391dee6c18dbe87731b6417043a996820c741978d6904421dec0528ed11b3a0ea4ae888b32b8229ac01c82091b4e58443d687af0ef24bf41dc909f2b9d0ee62c380490656024c1dc841f2be2381a6d3cdff04523a8a535ce6704523792459c4f709da15f4a11933f096a113a1d4ced11b3a0c94197824507520c746b48221014a22cc2ac88e1041202ac73b8929096a4cfa459c77b1da23674192832f048a0ea418e8d690442029427b813d09ca04fc6f6843d1b4e22cc0158db52b8229ac1048e7307ce39f2535c08f14d536d627b84ed1b6937b609e813f073201240154da78ef63b44192832f048a0ea418e8d690442))) (q (ReplayFast.packedGroup 6 0x4cfc07a823307ea3c9a279ce6f1e3903d611980f5005e00c42798db11b56504c6dd40f581ea13ce1df89d881eb0efc11980a5003e007427986030cee169c07a87538f5e180c18e84e525f903d60528233077e03d4279909900f215f430186771da218ac6c9933f07fe3a7a279c0611ad202243b592990eda02941c98ed1046613dc27684e509e61ed46ed807d26ae15142a6859d1ba6380473094a9012e1d4c06f89e881eb02941df82331aea03d26edc3bf22be5744a5647b5814a01e46c987b49aeb007400f857d0c0619dc2d3856d0be61ebc6b3c4ed064a1b243a447af89ee13b43d7866293b313dc27687b181aa113a3d7c0d1089d17fe38a821d03cd0cae20f936c805b3b44007802d046635a4197832506561ebc2d687b10bfe276412581b503b63b649948ee893b3003c441c0d501491ec611987af0b5a13b427b800f014a1ec4121832b089d1ebe3d7832b001e02941198d69065e0c9444185a70f62240606682449107003c052804f1d263a5c1ef802d0f6b4ca475347af80be0cac00780a5005a08cc6b485ff0f5e169c3d882230f6a220c79185a32695220e2d293488f6b35a419582330bfe1ebc33b85a7002a15f400b8603001e029405c831d09ca4c8a3d7c02d00be02243b5929926824f349bb8f1c8bff003c052804f1ad90cae00780a5046613dc27685ab0bfe0cac1fc95fb0f5d0cae2d5804b009e003c195804f1ae2017c026802d1ad202243b6876b25be4a649e687b5075639ec7a4841f1de6080ca1147b5809a35a42a2857b03423a0411187b1802a005c2be831d09ca180c33b866325fa02e631580b90c5917fe11987b10f6a3b8400785ab002e0cbc19281db0bfe35d23dac5ab001e15f427b84ed07f257ec37887b508a521be07c81408f6308cc00780a5009658523d7c0d508a51bc60ed931286573874b118efa84670214195823307b2204ca39823306560f644098efd07d23cc2119cd6904661ebc75187b11e321bc42d292d48de308cc3d78ea300be0cac11d8efd006a02146b486f1011239f43b6858920b208740c992df03da0a7414f8e2d259e3d623d8c2330f5e3a8c02f832b1d8e08ec77e80351ad204fc3d8800f00f61bc46ff80891cfa1db43b5821d25be4a6405d90ff083e52e23d8c39b04660cac09e813f0f6239f442cc165009a00aa3d8c32b0f5e08cc7518d6900be08ec77e803501121db496b92df0af61bc41d6817d009603f471647af84660cac3d7839b1e721ec4772805d2c011ec6119832b04763bf43d7839b1e72013473e857b009638b404080351ad202243b692df25ae359c1d647af84763bf401a8d69027e3c6403087af1cfa087402680bb083e24023d7c06104763bf4378804b1c5a15ec03080351ad202243b6876b1dca4b7c96b9341259e05f47ac8f45050a161438986af0cfe3d7442d96008de308ec77e857b006a35a409f80891de61db410192df288a02ea11dc587009e4592119c32b027e08cc11d802d006a00cc727423b846637d4195823b0de221bc1cd8f39009e3bda378c32b1bea08ec1cd86f11e72013c02588588de337d4119823b0f5e35a409e813f0de2380c8ce8f351d823a6c2ba87068de31bc475c47af9ad20164040807b1d821ec474d423b847608cc6fa87af10df3a6c02f8ec11ad211243d8cdf92b8e21ba3d7c23b074208cc6b486f11d811c1e02f88828de3021479a85930cd23a6c02f8dda84770cac6fa839b1e72012c1198e231ad237d41958573046608ec3b692df25ae0eb4040839b1e7201342b98d6684770e6c79c804b009a15cc6f080890476112479a94411d8108ee02d8df8846737d41958d691c3e1ebc007804f00960134119823b0cda1bc422488590ae63784a20948f0b9e3a0471885950dea3da477482cf270e088c383880d10221f4c3af826902fa0df43d84707a8824b3c7b2870713b13786007886710d64b7c96b8771075a022402e8d671c12578470c4d679eaa577242cce1d025e578a378c66d009e0134025839b1ad21bc47398e1d1be215d402d80890eda1dc496b886b02fa172c14485950b263c1478488591e011bc6336800f009a012c6b486f110224b7c3b988670112523c02d805d0b2a378c70282db27611bc63368d690de21db4044805b00ba378caea8dfc8de315cc1d68d6925ae1bc443587710112016c6f28f551bc11bc696b8573075a35a4a4785cf0b2a1bd46b38e0d1c6e05f414286931c6a16143784d679ad2523c2ca944125ae15cc1d6839b259e3d547408e851d062166301867f0b0a4dba11dc32b1c3e1ebc027804d009635a47358eb92c12385406a8de900b602243b692df25ae3d541d642338f5e003c70f8df51ad208cc044805f00ba3904aea8e9e84670cac3d7804d0096013c00a8e1f1bea02846b4877110d639dc11d805f046508ee3b8886b0eda4b7c1cd8d691d163a4c8bd8e110cda180c2d892cf291e3aac2ca85851d5e19fc2b642338aea35a43b692d702fa21641a0877110d61dac94c94991c8e406c6b3866703e608cc11d4e779ce639ac73385730cda16642e547af9c3e37d41cd832b1ad204f409f8f390f5e107c21d8e771cf202243b6876b25be4a649e0933d1ce63a4c0b2886f005601ec98b4e79827a04fc02c805f005605947334e778656387c3d78df507363ce46b48e790876107c6b4876d0ee24b7c43593c1267a) (q (ReplayFast.packedGroup 6 0x4e1a2a4c0730a91505607782aca8234a44ab6540d98fa314c2df8c7ea813045c15e53ff86ee4c7a9f4d50d27d14fe62919330a7ef01f4a2a53f5a88612ba9f9d57f25c606c403e84b2a7d34b8cabb8450a79f3e9c0e08ffaa7970d6c1c153c182361b1415f53ad84f2038c152539b86520ab29ccc33f0e654e4e372874ca62f18dc98b53918d7a55429bec0bd02994db635a93658c6e1d0298dc65d26354d7e369812d0e6d4d2e1e68408819f197c01580cf2a894d262df8700a67f1ad43a6532987961022992d2b326454c7e32791a8a62f02f4a0248ad9d7a22b2986c3cb08a14bf69d58df8a5eb37e4a618150a5ab05ac78b52cfaada4bd471f52c386420a92957c72f03f60cd2956c353030e1a9415352a98c6e02f480f4f398da63ce28d4c52f0e9545ee3ce8732a2db09b43f740d1912a1cd2067c0d1019d459609e82792551457e287834b028a44069649464a1ff5634812c7c30f2d406e35482a6a02737d43cf4f6980fa06d27b2c6a905513b861af8ee11b8d3d761af8db51b8d3d6694a81529eab046c09a4f49832e46ba79ec3771e7314bc3a44f3586520c6c1534f31823231ca791c27b0d113c7615382a900a2063a78cc78d10053c5e13c802a9e271a9438c4f098f1204e2760c6e31d813c061238f0104953c16962910106693c0603c880e9dfb4af41c34efb84f60cd277bc5550aa21bba774c335258a07ec2b64b41873a2d0243bc07d10ed3b966da93309dc34a541bf46858d0a15b276ec1f706a600b495782209db30c4c11c4ed585260cd2763c65d0ad93b0636e856c9d7b20141c14eb99be2306a759c11f0a420542757c56d1d5606bc16f4eab8d9a1b5c2b646458c8a192c2b64ea782da07ba751c17f03dd3a7e29584529d37191c326856c9b9f0d2ca754dc38e4a4c7a2a5c5271b9d133e1b88dc287670f841d9406580ca152a210c4cf08413a5e1a0954896ef0f845bb4e7587c239d2749c597235106de1f381b69d170f9c8094de186d6549a2bcc4151bc113de2b884f689e715e427947cf80661f3a742c06127593a0e29095bc9d031604afb4e7d8686539273dc35329f139e60e694749cef017ca1e4e7380724e42393c06521fd1806393860084eb058c13a48478e4e211a3abc1630ead39ae1a38e089bf3148c6fc4de786ce379a733c527280939862938dda9ae30d2c6b84d6d8a5e35b2729c5072a5d393e01f92ce9c8f014ca414e41838a525242dc06b10b51ed62c487b49c6b0e6c79c4e3180aa409270fc1e329693876201947e9c2b02049564e1186da4a4c94785231bf2054435a810f0961383627f845d0a71382628695ba9c0b1434a2795ba9c0714341c192bd2b75380628183430a6e4b6cadb4dffa5fe37f640982209bf30db439e4df58696143c3c98895028a53cca324df18a0e03ec1a581449bd3069c9cd4de78a3e536a6f2c6cd0dae18326f1c52906ee1d226f0c5870879373628c888e9b9737346e584f89bb714442a14dd3a64a05426e7c45309c2150a6e3c521023205426e1d2c3071d36ee28e87250a724c7c428863725264e1405e81529b6314dc6d5d31d0e79364e1ba94c09aeb0cfca714d718a1e051a6b6c65b0d9e1d126b3c14718a31e6c44f873494ef01e49c34a6b80a654724f4c6550ad927663b48152938b0de4328874690b31b3c9fb47b786b60dfa3dac04d043a064a3d7c433086e13e2160c5852c150afe160830f057d1dbe02f901a8ea704f409f88588bff128437645458b0a4f2a27bc5950dee1732279c28902f90fd625e871c876701b45bb432fa5be4b72195c47f05122a42119c07f2ba90686493866113cd00b6628802d1b41067e00780430149047606c81e681eb01042bd817a805b03d4016811d010a068403c80db07b2067a0d0c3d9014a067e4098d6c823b08cc07a802d1e2e0f642be8085023a19dc2d38d75076617dc2f985ff01490476b09802d805a08cc27b832f09da0c941cd8f39023a029403d824509e6114a08ec0d501ea0f64409839b005a3ce411985ab065e13b4192824514ee180c33b84f30cc635c4986874881eb04744ec80f4823b03d406a839b005a3ce408e805f00b6379a08ec39b005a3ce4768813f027a151401581651e7a4e6407a823327fe35a408e86771e1a059411993ff073600b479c8ed11ad200d4044876d0ed64b7c94c832b033e107c9e783ab14d652920cfcd69005a0e6c79c823327fe0594195803501121dac94c8325065e09142d58ed10afa021409f80bb0c56080c4e28ef3079629ac45a81a1033e17c42d182b10dde3a12195c13f1cce0fd41958ef28a8b03d411993ff073600b479c8ed11ad20cbc192813f00b201ec12284f32ba2047482c821d03c202ec20f8ed5006a02243b6876b25be4a641d5854503423aca279c01d0b560e6c2be86030cee198c2b683cf1ace17ca08ec4f3023a3bdc6e780352b8d13ce09f8e811e0200cc779808904061db405d92df27f1047609f866b023a080c05d841f07ea4f348d287b687eb399c74980332bce4f3a08ec77b1cce3bcc74940f59ca635a40168ed101ea029408e83f500b2007400f82330afa370c01780890ed64a6484c80791d2e4f3478e86030cee169c3a9862a823b016400f8f131e7201fc03d811d1db90fd620f80a5010a0fd46e380a500b203d476882331ad2370c6ba802f01121dbc41584f287eb) (ReplayFast.packedGroup 6 0x5c163478c1aae070d0c3ed87e10fde0e242688e7cae0303e41a196fb05161344b5e56ffa5a639f2b7ec26f04815bee1a180f92d075a0c73e56f98d2634dab7bc3732d915a961b896a4adeb4ec49c7529586da4a52b79c27f05bd5bc60d3837528214ff626e93fc915b0d84456566f88f21a229c0c3672c861b1408d9380a98759bca6156ef986229c45f556eda5264a3c96756df86865b7c6ac486f868621bab75c3432dbe3202b6ad6d518fd590e28f9642add31a2c39956e7ad264b2472956e5ab7e39f2b71c16502ce07a2b70c2f1071d5ad6189826d2d6959e60809678ad53154433156779ac259dcb5456df81f24a9ab6ed6932d2a34dab6dc3430a1e5b6662892a6ad6703e4b5956d7ad322f52b6ad69f19015ace1a18d612d664b4c95356d386c20e0ab68c11902695b3e3118858ad9b14846a556cb8fca1fbc15c81f1032a0912b64c2fb071d4e4e1bb9392834b145439b86110c460692b63c36f05de0e3ab62c1010d260a3ab61c5ab0ad95b0618c82e09c13552c8128e08ad7f09bc1208e08ad7b1f7c3ec55d5abaa2e241b38bd6ad77069c127562786ea069c17796270f4a22ac6fc956d0d6a18dcac2562785de0db42918e3f02a202f408796271b255ae61b287e525260ae40a68195017a0912b13c3291bd13ce61bb8f38847f589c3ca409d847e0272b5bc2050fdd5ad616f819504715a7eb4f96948f1b1e343f052eb8b0a4baab59cc831abe09bc34896b181f20a3ab57c2212d571624b5556ad84fa0cd2b55c04703215aa661a92c11abd5a9e949928f25ea0ca496756a583ee5a3c452879f259d5a8e28796971aad48d631e9234ad4303e4a39569f8f36227c960569d8d161c6ab4dd69316915a662878bd32d2f59d496056958a1e39f2adcd5b906fd5a4e1a1850902020512966c50f02024b32b48c7ff27955a3e1a5968d8a1e0342967c36d259d5a2eaab916aad131e4473e4eb386ca3acab43c79302895a160e69232a0a3015482856838f2a1f7c145550f823e148415e950f02a15a063ef87a0acff07c43f7567d84621fbab3dc371071d59e6969828eacef143cb3ac89d071239f2b39c04d00960a92b38d66f1abe1b046a5566f8d7a1b146a3566da6c639aab35d3f91ab559a619d820c9d8f195c76356678bde07bab32d3372c8d598e1aa80172b6659861548051054d597e291836d02a138fe1b68e3eacbb0f3420545d1a5320f642e84f199e3204e294ac383252a4fe2b2dc4150cc2114ab2cc3a1085d595e2c1857f055559561e593f58a564fd2b29c637017a0922ab8d571049159462b1855b0ddd22b6456873eac9f1d8c338564d8a5a1d32b25d50f05715926ab6836d0a46539ab23c2a52c3e063ab22cb1516c229c45ae462d8b1218b2b21c6c50e815906ae7873e9d5f09dc352869d1d5d58fe32c865f0ad958f62be85f52c77156c3165639a51e54c4392836525264a3c71f82b5017a1fbc0f8824aac6f58cc03e8244ac6b0a9c0289336856b0d9c2918df9056a054277dc72d1df558ce12582450b66203a304c3552a85027604e8608ac6317bc33c562f88ee13e2b16c7652c570cec1c256298f42589e3c48134a9eb114c228841929e9038613880e0ac4b224c39a562397ae4fe45c452f58a460db4949928f25e955561bb9554ac3f0a942c682a8ac3b1ad425b561b8e321c7c36c84c0ac33106431956178a161ccab0ac2a70b123c72aedd5db0f41584e4558740ac1f07a40f7807325e158361b28b88ac13039c082560180420412afdd4ff11561e946e355f7a51e37e2af9d025042157ae2c48878abd33f045a455e78da60b82af1c5eb0e3d577e39287231ac151961c292bd1f814a969529464abbb142407d848aaa7f1e443ca928f106a54fc39f55db8f1204caa3ac0fb28e957661e8844cabab0d8c1b58c82aba345ccaae55cf871222aaae6c373071d082e812820aab870dcc98f55bfa57a0e0aaa4c6c1299711bc8dac5211ba545ce32a9548a2b7532c09d4fc18a1256fa7cecf9d22e646d47e04f9d9f3a071c0e6915aab83142419e95bf81f60512adec06f00e609129c8c363272152a606c8fa99f8646dc0df917685270d4c14994a89f3b3e740e08fa8a8bb0d4c0c2945cab77005c0148104ab1b16cc33155518a5e1d2c3a486551d81552632d95b2a90716b4a4152fd8d6a043c97e5545839e070c8df55318c6e55b2784cf090f4154be1a592a6aa4f0f3422854f98ba61c72a79cbd7171229c45e954eb8b5a07baa74c1172099539623a86cb0d3a3c8a9d5c36d0a464eacab654db9ff6072c7d354c398fe1aec63954c187ba3f72a08c36d282152e67db8fc3038a3feaa5bc4c9241952d67e190b9025e447aa56d29327f1359e1a5850f1acd44068808d70a953085c19a54838bea0d4ca4154a580e20492a4dc3cb293314ac22653cf865208829e0d3cf1f6d4dfe9bf93c0a92b065c63e5483830e15fc153547f820a0a92a3ec5b700f206d2a3cc5f5268e16a43a354778b521baaa3ac34b254e1e6ca98533f8c6e4cfa4f4c52f1ada27a43a54de78a420db46f3811f275551ce1a58131254d51be13b86d305bd51b62d793d30dd551760218220a8b31ad43a0544591561e949fc541183ee091496580bd0c6e504471f5441aa1a55fc3a3543d849609142d9942d80e6203aa10c5c124654a469488de0a82f07bc0f4938780e6))))) (q (q (q (ReplayFast.packedGroup 6 0x19c631e82591bc22294454968f0ec635742e086709193080c57288cd11922b8c00696a51511543eb708a3f045e4bdea63950f2ab2097c5af92f72d2e2d72a87c16f2e6e5d7aa63c34314ea2b8c07c976a947f0dbc1178d5b06da148c07c950f298e18a468b850d1cfa1e443ca92930f12371c71f81511a8a02f40878a3f14870d44394816d29fa0134b7d800f042e09b40528334947f0dbc1a8838f0e5208bc56f8a43147e583410c95e50275583611080d91ad20cd413e82c32e565492a63d7331aae03e41a1822f2e7234cc34994c72d25577e0d7865f0491576e0839092aa1f543c6ac83192dc25a8aa87c36f2ec6356417896a2a88b09bc07c80ff01e606fcaed40ff84de0d0c07c93f92d020a2a079c36d022e577a006c63d068655b445288ab0f2622543d28d71254e559471f809701fe03cc05680c1001922260839094845f08bc29783730e921ad4972888916ea0da4a228beb022e306c07d94f3826a1e143c387e50f260af41848fc0a88b4cd4b638c2506a20d3c6e38c33160e4ede9db879e911308bc29783730e921ad4993865b0caa4b94a2294f32a1e59e41a8888906d25832444c6b511125a2613794090fca48d2444c3430d6a26244c28c7f264603e427d814518d61e543498888acf31ad4b448c8117aa0d8ca0496790fda132c3d29330ad135a641b486b50a1e5b54b3cd7072811543e35a837305f6093415796f71e620d3c88a975904aa543c58a54f3a5ca14bcaaa96c706a25b5c99a836929e659ae6a4964b81f258e608c9511ac52371aa79c3690a5e555499a94d98a1e39f43c8879b2526227c6e392c11a8d51165e88369288a31f413794090fce1e4c3ee96df06a2592aa22d3352d8e35141a88dc726c65b7a120c6932cf108be12082ef05f608bcb77540d9bc24b1cab2422f84820bbc17d940d190609bcb8a811706865acc1a8923525261f94998814d057213543f781f1045e2f5c1b896b8a81b090417782fb2a220bec177940d2d36148ca228de129b253cc1a2850f06e258e4b44540d85f60bbc63f83432e2a5b54afd8c730a5653b4066962306e25032b11d69318d5503663f95fb18e6148c39287910f2a4a4c94796ed0ec20544ab68df903e2043c31b86b50fde0924a2a81d303b60f2ca0691ad050e1c02a76c5231712378445288ab0f261e94b758e3f082a02f435684530c2216c433152358f221f6cb254241aed2090491a8c3517d64fe408b87a10f12306c07d8134a46b0d441c7837106b259ac91a8bd7190603e413781172c4609545b086291a3a143473e879125261f94a76814cac4742bcb7a9114a46b0d441c783712cd6148c91a86292c46378445287932d365bae62f850d1cf9588eb118bb50f3e0d0c07c850d2d0d5a6e137835127f21e7c3c987dd2c970d0c07c8e7d051e13ec3458736a46b5db4b25972d2c461e7c3c99234ac972e2407c825525d7041c85c5235ad365cb4b498bbe848359ac1208c3518662fac9fc879f0f263ae2120d2eb062e0cdc18d834f048203341258637246a358464180f904de045c95396b90f21577eb2593f8a46b55b429196ed11561e44b754241abbe575491a8d6117ae320c5b080f904de07cc12092a6a5d7577c1c7835906e24bac6b08bd719060d1407c826f022e4a9c3c8976fa5261f943f7814d045e0ae2975d6db19022f5429192eaadb703e4b6d56eb8f4a4cc4b755235aeda48d4640972d17a95db62918af5162a4baea228de0a46b48d49758b88acd730bc63e966b0f3e1e4cb498d32ae5b18f4291826f06ce1c9412a971303e622943cf972caed74a9c964884aaed35b1c1b78319066e0c6c1a8834f2e1e24060d38900ae1f5d8cb878c3518662dd4291850f1bc25d969638734ae1f5d8c8f697652e1e2d8497a9767a5ee5a22b87c25517ae4bd4b87576597aa09545af57639ab630bcb6f92f50f215d86287967510955cb63e487412e5a08e29c4c10721910806137971280230044009820127115d7e618816f16b95d760fb83350586091291bd23715255d6e2be85850e315d665ba8b892e862f1aa87c26f2a1e2d42798c1171e615c661b2971890f315f443c57058b1a1aaab7cd7052df230cab82c6912e095d5e1bb91a8aeab0bbc17a8282aea7163435857518b12064aa4acbd1292a2b7aba7c4c324191a16959868509f15d3685290c303824252ba5c449080d5d260b58027003a049c173574786e65d162be9478ae8709bca87c3652a1d537ea6f86feae1f224c4255235ae1e48d2ba0c1c7236d5cfe08b8aa0ae7b07047f3564386ce590ab9dc3752d4d5ce656f816f16b548de5708ae30d2248dab9bd69f16bd576e1b38523022e576c0a857358db2049ab99c3512dc30dbcb70573184de59e2b97c235236d536664094d91ab95cb615b8150ae570f4c04157238d965c8ab94c47509f15c9e365847509595c9636586d52a695c8e36a860cae43089415c571f874632b29a6c5b526995c7607e9596ae374fe435e97198f425c5e3f49408ae2b0d941b68c82ae2707cc1a08782a81309bca0457118aa21624b075511985e31f46ab966b04de0db435e81172a2157ee1b695faa5fb0dd40d3836d0a4637a497e82deaddf5bbc61a52eb84de4b345df5237a5d648dab87d39510f1580e1ab9602ae1b0d5c19a570b8b1218aab3cc3432cf25a4ab84c0f902695c1e3f387931cf9) (q (ReplayFast.packedGroup 6 0x49276cc16703cd3b563c98e6a9d73497493783e51fc939162c383b49c1301141564dd3a5da05426bac51d042a0542522c35f1eb10a5e14b8ed494871cac13b905e947f164c2e5498386520c6c15648c9a35e3ee40e391e690df009c00a81048fd70f5c2ae847a8fcf4a4c99847d7a58a3c5c19a47c98aba154435447a382ca05ac3d147c589c211323dec33f25751e8e2b5855920351d5e6ba833f257d13661b4830a892f14740a74473855219fc15d447184a6479215dd61f1ec90abe947929303ee0dd4967428dad264d8c759428786d25dba117ce6b257a58aa0d2c5690aae1aba0cccd6d0a5e18440cc419ba51a37820ccc1a52d9e062e18b8748802302ac704400d845e0034972852f06e61d240088c2f0332062c5834199952630bc5ba825906e60d3c1c7945103320c0499a82d1184a046488f419986e60bc412682af17d63cc40cb910683174b945ba8369152625844b2852f264e196c32a863706e61d241a3818b17d6065c11c87c90f8222544258c3306a24c8caa58515015630420c5c3730e921ad4993863705624cd4612852103e60d1c1b48a930232371c6e987a30f421e9426c847308e21f2c3c4883f062a1d5c11c8139092e20540cc819b010e0f12008c00d25ca08bc1b9828d050e14bc3a486b500220d3c1c78301055e093479882bb2eb2096488f4011802208bc00692e50a5e0a341b987490d6a062c18094412aae5d1c08380f92e99062e1808aa1151248dc1b183512d110046117800d25ca14bc993865506e60a34a2082870e921cac12686b502523cc415d975904b200441c6911480231ad4bac81291e621ad415d8259071e3914883870b002244640c581c121e50aee550974315b10a36006852f2aaa4cd4143822f25ca0dcc3a4828d069e0e3c16882bb2e8e041c07c84c30f7a2f4c6a382590232420237ec3691b8d0a36117800d25ca14bc14395550dfa4cd414695572e8e041c07c84c310de1ef62e090e4851b1ef41b48af517aa0a345e947bda9b259aa37ed33505772a2456c83692c950a1e00692e517a208bc297932706d22b7c1b987490d6a18dc1438c7d292a09bc15d87e70fd61f943c987cb04722d6c1a792352dbd08e61288238850f00349728bd106d24cd4b258d4483a3593c454400d801a0a1c5838c2f186a08bc54981d117d65c5429193f90f4a22ac0798b75019a55049c240f3a7f21e8c3e5863d04b2065c76c80f2850f00346178c35045e2a4c0e88beb2e2a148c9fc87a30f4a1f2c455828716ea0334aa09570850f097c31e9572847307cc11c400d83a208bc143800d15ca320cb8a86fd069e1f1413781170f7a0ae23e2c195032e2f5c1b880cd26a51ef607c83430fce1f943c99235254e358237ecae516c205bc641826f2e2a0d0c3de8371019a03e408b828b2df61f6c26896ca801b1bf4a2287c5045e074414386fd001a18a41a789892dd61e449498e3f017a1f5c1b881f7270a0e3c1228301283e1894b0588972c051f5e0e897150f8a0a1c37e800d0c525bac3c892931b8e31cc29594ec801b51141018983130e320400696a517111f1637e828703a208bca228b1502de097caac47bd8f7a096412f8af48dfb074411786fd069e2a84137834301f24fe43cf92930f2648d49538ae28dfb08bc0e88287154209bcb8a83430e4a1bf4b9f94c706e20334b65835124690a1e0e8822f050d1ef6aea87bd15ca2d845eb8c8302de07cc13797008f7b1bf43de87250c7a1f14a228b148f8b0d0c0b781f30fae08343e283892c451ef6a228b888dfb29d4544972d15410a1e6ad8adf288a31f20e8c22f06de07446178c3515260a1c39483512e6635a41c78c310b8223245ba80cd2bbe291458390572ad50a1e6178c330a460a1cb528b751bc25a3c452428798662c1c425889d07123ae20e8c1d10f7a18a41b78351071e5ccc3948a3f045e42846b48a45050e357c68e8bd701f21704286836904b239f43c8879525261e2441a87611b8e352c2958d39020e1a4c85986fd026a12149e3810f0d6a11b425b428786de07443948351071e1ef41178a3f2e6618a48508d69148a0a1c2e088c914852916066975c948718a41b78351071e1ca449a8939176a0db429195fb0a1a2f1c73e8a430f224a4c9478e3f02a21cfc39e80bd021e18dc35a960d28aa0ca46d982e6850f1c94117836f147e0744b9983510f7a18a48508343071e1ca45248a451a320db429180f90a1a39f452187912526371c71f81511a8e02f4087960d03e207dc3f78bd30c4a041c31e8259212642d414393d30d5e42da850cae515920db4291850d1cfa1e44949928f1c7e378439f80bd151218dc97447bd845e0744aab9733147e0d0c3de886f0b8223345a495e90d2653343ca48cd82de097c8bb48c98c7a09649089097241d21beb998b5d2ebe03e412f95da8f7b555c5728a7515c20db429180f925d61ef408390a08f7b03e43928343040a08240a087910f2a4a3c3f787610e7e0a1c334870083a328fc11781d1069e4bdc1178a3f03a20d3c19b831906de0bc4b8787bd15ca2d840b7825f2d151ef6a6391ed04be5a9cbb34671a98a42ba0e8ca3f06de08bcb70950f119259dc338816d119a5b5c06696a503ee50446ae96ed032a17043c887bd03a221bc04280a101b523362918de1114a1e4cb6e46718a4619c4b6b81f704425bb4050879110dd) (ReplayFast.packedGroup 6 0x5cdc3b6877125be4b7434693ec908f1cb43958f0b10f63c0a346c7290e561a4c347868d0a9e104c42388a52722334417a8c3c8bff166402f944b05621cb43958ebb0ae638cc7668e770b9a13dc37a8ecf1d8a1bac2ff8e391d7d39de01a945e9c671cb4394829f2ea5026e04d8ed28f6b1ed4bb8805f1d7e38e47198ecc9c7315c427b8ecf0b5e3b2c5bb8ec29c67163c39687291bd70a7c35847b5aee2017c43293410f6a3b2c2d894471d7d1ed673b8deb10d61dc402f8089005e03546dc409b80be5dec2cc8ef103764f3404d8f370cda1ed414f829d1ece38cc2b880311b93172ca1d97368f6b017c9e6858f07321664a2582b10e5e13d419984eb09c61cac0b28dc91ed64d3478f85cf2e561ed46ea45cf8ed61dc49a0886b26ea173c24686f50dd9372602f93cd0e5a1ca43da8dd52e561dc443584f70b9e3d9c37a970481375decbb881bb00be3bc439687290b5e026c9e4972b1c724f4427b977f0f6a37246ec866d293e5c12bbfc58f0e5e1ca414f817f1bb210ec31953d1aef606ec778805f27a2026a71cc05f2e56377404480311c720a743da409baee216bc2d88e410e5a1ca46fb8f251e2a4f0c3368e5101361dc443584f70b9e3c8437a94b1853e5c1204dc07700be5cac0448dc50062026ca588e20aefb04bc717577b9de207847b14f3387d23ccabbcd7710b623d5c101805f1d921dec3358f32a7ab1cb439586e90dd6123415893d4ad871aec7b953d5a7aa4dd2aecc72f0e5a0e6cb61505d87ca01849e84eef8e5e13d419984eb09c63c2c77a8ee387364d326d7c02f006236ba6f7d299268241749f24dc1a8d636120efc1df1bde3bbc6e08ee307b24c14a358edb07ba3b5a6e0ceef1bde0f646e0946b2ef53706bbc8def07b213ac27880751b8212c4a4680d72bb13706bbc8eef1bde077c0ea81bb00ea0e6c023833109ea0cb4278816501b2035c04f802b01da5df4bbf8f0b1d2a3aec6e08df30b2a468abbfc3e71dbd5df62c78e46aef337bc1ec81df03aa0c9c1969779286a0b7cbba81df1dc55de67778def2ef25deebbd83e107ce3bd2bbdcf1507ba3be2bbcc3d928d53bbe0f181df1dcd37be0ef81e31dce035c0ea81df1dde3adc94c8e911c8237babbac4a302513bbe0ef8eef1d6d5dce3338ebf0b623b2a777c86503be07540f181bb1dde3b9abb8c72f0e5a05941cc858f0ad93bbe39784f5066613ac27181652ee20e6cbb9858f269a3bbabb9ce911dae1664bb9948eaee35dc4bba8edb1dae15cc7498edeaeef165c2cc8e98aeeb1cbc39681650732163c2b685af1ddd5dce3368ede9ddf3b8c77793c509ee3bb2bb8cedb1dd64064748576f8ae615c478347278b4a06f4393929b01e95db61a88736aed70bdcb3d4e8788ba3a1abb4c57307ba4e82bb3c5a70b6607aa143c35f067209bc1bf82870ff95d8e07d823f1f815d7e31e8dc2aa870d542899542aebb03eca979759a5b63732ba6c3730e915d1e08b962926615cfe038942aae1f499cb879252ae730ac494c93e4ae5700bcb95573780be5cae0e18088a6eb16949ba570f87b649cab83c5212d955c06b9c8c2eadeb147429c931d1bf15bbe0b7916aadd7139c2a156df869a53b41c74dab8a3636aab6ec07303695b5e385870924615b5608b83651ae95b3eb478852ad9754bc9b18150ad7339f49b18dc6ac570984b154ebd9d7a2172a8cc33f04c25464b1556b386f21d1ab53c33907051fe639281f30ff23782b51c5190a6d54f672986972a795a6e1a1814480f301e4ae9415586da0552aa5d54b08a15a661b58db0a8df0bb4a374d7980ce35e2745c1c51d15531619e94c489e700f427955b7868656dab37c2812cdd068e03681a29b770db46dd554d84b25532a8dc33f2a3556662959598ab4b148cad248a18a3e2282ab1c3672ac551a62ed9468912301b44484e878a023a1a9ecd3c727b15a5eb4387feac1b0d9c5bf5237867a58328e9c1cb037a474a879d0f3246d5a2eb4484d912955a261b695089ecb3d9442955098a36542429b5681894655cab00d60101752ad6afd8ab4acf30d841ae835b171d59de7ea83e71fdd59ae1a38146ac9f0c5c17054c5868e5312b11c33f01a1588600c800f01755836adf8146abff13ac22755e9a592213aaf2c35f1b8d4d0e1af934288af14ac22b55db9c2a1142aecc4eb09ea114aaeac52b095d55ce03f83d69ba7374c29c55598b7215b2aa5ce9f07ad55160e681bf23a555062a883d6aa1f0d1c0a24dab9b5614e2a84d50910a153b61908317054d536643e840aa99b3e7414b8ec91afa071c74652eda5da3adaa63c4eb09ea1132a62c34b1655525697181eca8230fac92152f78b0e015a701c3471c054bb66c081cf1dcd3eae29595d891933eac46452cf867a051a95ecfe5228604bc86e4bb189fe13f45d848498b1218ca363c8490d8d4aee2bf8583054d4a9e35e86c5197548be893922f056e46f2946c4ff09fa27ba702c34704ba38123e2c4dd0f8936c628d8db0a46f45c48d981bf1f7d3eaeaa29237038a3eaa91bd5451f99458e0829646a2331554b1050f3a1e63ecc0de8fa2a1e707240e19162837306e42564ed986d235d23b4c1651db1053e28e8769029d42d6b3980baa14302d4015505f8aa257fa10ac51d042a053a359c33d0d653ba61a98ee8a03711d436d84b09ecb1e4c0a34f59994a39ac5944f17804e))) (q (ReplayFast.packedGroup 6 0x2ae42e3886725be427c04d84f509d6138c278880895731bd4709839b0e5e13d419984eb09c605947a585890dee4d347a64a9b80ea011c04d88d291870e6c7a18dfb108e026c39783310e5a0c9c0b28eff1b2a41642c48dd103be15b476484271d4a16c47ab82470456230c5d048d780ea234e1fd8094918b1bdc6cf8d91044a3602461c3fb1e8d2286111822b1b6635ea432c1c300be4cbcb9b48498e5e1ca4424406f9e8637ec461806f0b060a7242dc0cd089d0a7639787290cee18aa037cdfb1032230c04d806f20b2374442d8da9053a026c172886511423a340e780d31af5228614e81c7038a034c6be48659b7207146db485b877e13d42758e5c80df01bc332884710b63d8c2cb85731bad216e2c488c3053a026c42d8eb510ca071c74e48659d6a0a7476981c51b2a1bd414e88470136071477393211c863d6c71c8e2f1cee3d7a42dc3bf09ea13ac45048198e5e1ca4b85406f9bf60efc397872900de3bfc2c18aca878313d4aff406f9df20a74423859700de37cc45f881910d63aec423809b039e07143368ed71b0a3a54990807327de5dbc785876f0b8d01be2cb8ef9053a211c04d8ebb039e07143368ed71b0a3a54037932127de5dbc785876f0b8e21949a083c110b6123487b8e4c917f019ca2348a185ca113a2c6c5a7298d0a7614e8f1088ab11544698b7715cd11562f585d511ae15b214ecf431bf6211c04d8165053a11542c68e130dea2284397872d0e523d1c31585d30bd622fc2b648a1813613d427584e309e239d4404d0591b951156450829d077e211c04d84550b7a101c55c847f1e9511564508dfb108e026c22a429d914237ec423809b1bb20a7422ac455153611fc55c88c501361cbc396872902ca41642c48dd10ada175431544558136109c07d8ac4853b37ec6ec88a10136165c14e8427036e2b14336847f1d990a764508dd9053a1bd42cb80ef108e026c18f8729065a2a6c727847f0dee202456a909126821a44332866d152211549bb82a91d263a3214ec8471cea5da414e8a9a9bb31cb4394858d0d521bd43878f631cea026c82c8dde959f4dbca634a9b813641646ec48a1914238f4a518ede914338f454d88a0959718ac33b94c69537109ca518dbd01364162450ce3d1bf6026c56294a31c7a22846fd809b0e522b344238ab715361a3c56584bd097e2b1cbae8ac8953738f404d94891dd9230e1df94c69143026c6fd8729159a141c3958acf1186211c55b83bf0e5e1cb42758327065a13c40b284070b06504c2b685ad0bb216a416f8acb095a2a6c3478ac706ce2282709c58d1c253a760e18ec89cef39dc77f4e938e5a1cac2db82cf0dd539de7278809268239dc2db93771d4939de396872b0dd21bac24682cf26ea3a92721c051280138e67b186f71edd384e39687290d512dde2ec856c908f0f645bb8e1325fe211c71c83e307be3be271ccd8d07b63612423cb7707b2384c97f88471b123bd41f48f149c270f64a358dfb813613d4271905908792dde5bb806f09d6211c27a844e96ef0f6404d90fa908f0f644238b771b83026c9dc4847908e1df41ec8dc128d63bfa6f5c77d02ca163c0ef8ea5013638c476481c32ef1370642383d907da37023b7c6f50dee3b5c3b78f069bbb51ac7814dc1a8d63be25bbc84707b23702423c84707ce0fac1ec809b27723632423c09b0efa3ccc6ca83d927711df60b285832bb10a769688e4e83bf1cbc396839b2ab1057e33686671d95026e04d81d31de1026e0ef81bb1de25dec04d8e8d1af61df474a88471d320a7443392df02bd0a762b98e931d39057e04d977b03be35ec3be8e9507d63bc40dd8ea102be3ab414e886a908f0fac750815f1d5a089475884f710ce21ac96f829d8ee20a72112c72d0e561c34112429d806a393c7098051053a042407195fd1c851df60ef809b1af63bc4746977b03761df474c8e9d10275dc42d88ea90cd213ac1cc81650b1e138c39784f506664d3475883ed1d42057c1f98ead25fe13dc20f91a510d11df602a81df013635ec7788e8d2ef607840dd83bf00c21ee42068e9d0cda1df23dcce9d02be3ab42b883e500c25dc402a8b771d263aa4432886b0b5e4d043b88eb110b602247218031285e384a3b7c72d0e5252c2316c66d1b19026e0ef809b1b4908962da84a10dd1026ebbd809b044a0f9402f934e88ab1cbc3948ddd043a18b2112c09b253221943dc87712ef6166477881bb0e5a1ca411284550b1e37ac2e6d7710b1e0e640b285ff0ae23d2a22ace3308a9089604d929910ca1ee43b8977b0b323bc40dd816502be17341cc858f2ee208942ff468d9e421bdc792422580be15c41128ecd1e420fb4b9583f3102637622ffc5ff07da172c33697728bff1cbc27a833309d6138c7618f151e764d342d88f3f1e6e1bdc33485c88b9b3bc40af809b253221943dc87712ef606ec22ad76f08aa0fb41f58ef888ab16642e584551d7619b477c445580be00d4044409b80be5dec0dd809b07da0f947618e41279a3cdc78a84491bf508962b88f3a82bf1cb4394829f0e265c1204dcef11c6606ec778977b013617fc0af886b0ee2089402f81bb1de25dec04d85ff10ca4f347208f031be6112422a8ef4844b00d4b9b415faede06ec02f93cd0b32512c15885cb0b9a19b437a8f3b09ee211c01a83910ede096c11281bb00be4f342cc944b02be) (q (ReplayFast.packedGroup 6 0x3d0c95949a5892e49ca4cdc79f118b0d34461c27705d237d2448d6cf0a752196b6784970a75205e2048817080d211e1cd839d0edd206605e8e8290271e4c429853a8d1b0e6c1cc95c8892f125c1a5850f102622443dc88190d1a230c42388649187143c1a588130f7220644628a18903312f425f8a3111862862346c68d0f72204c40c88c51432284c4cd81571349266e3cf95e4918b204c3dc88190696143ca3a8a37118711bc7e080fb11671e5441a8482903312e440c48a190a62122448c50f0efa1eec4328a1911035b3c42448658bfe27ba424c51d0a6d211e40984bf0bfe51d44ff481390260e6c1cc840901ae414a409c3990736101c40985eb0f72206652494751431205e04985f490271ee440488130bff14442ff48138e6215942ab862a901328643ddc7771be11ee628e96cf0f6b143c29b468d869618b644a9564892f5a3c34689d70c5a0e6c1ce839f0f3e214c6e689d30a565754227810f017a125a3bec4271acd1dde96494fa8edf193c226468d939a0d2c0ab899b06be56fc6f846738d1603bc8af462d8c5a19cc4e3868d0a1e1c8c01480170732273423781051be203ec3c890d50eee438a383c72b0a524aca316c68d0a1e274c383862c8d1b14844e9868d0e0f12ec4e6947513bd19ce33985ff0a221a3628e89d68ce7143c2ff85110c5b275cb6785368bff0e741cc843d0b9f02846b342c7858e4d722e6c5510ab618ba2e3c0fb152116ee039942a8b33016c1f680888b1b01840198e8e89c70d24280873484cf109c13344658396478a22ac6032d5218aa1e0c3c115c2355c2e18cf487830f0456f85bf15790f062e085c519e50eb612c8672866701041d6415f8a265db204dc055005e38d4a49402f805e3d0a037c34b00bf4afca7d402f805e017c06b83c080bf01bc1fb8dc0805f01bc2c7809b005e1154721846500be37ac03797710b22211c78d8e210b4e16b40188ebf1e3e1eec74c405f88ca026c037858f08aa390c828829f005e5dc42c88e3104060e64423872f0e5a059402f8f211c4215c40188ebf039e19b40db85ff1d3221a49b787d31e3e0994aeb812f044637dc72882cd2aed017e0b2806f0b1e077c2de846508aa026c828833300be204c746405f80de5dc42d8815f0136414423281650b1e077c2de833308aa0a7c01785911c62080c1d0884700be1c1c044877110d617342e583f30ae237743bd8ecc88cb026c037905108aa0a7c0178e3104065dc42c7884702ca36246cd877d03be16c46be8d951af6057c6cc88c5038a22848c244559b0200bc037977108aa16e476d4455805e026c82c8edb00de5dc42c888470b62171c75b8eeb0f763a42017c3bf0e5e01bc1cc872d0b1e2b3c0379771005e11546be862d0cd636542d38d9888ab00bc423809b1da619b433584551d52138c82c91ab0edd11560379771108e026c2d38ea520b246ac6e8402f80de211c2cc802f1d923a349bb881710561194762841f08a900be423806f2ee216642c68591013600bc2d38ea520b2070c2e39356805f018403797710b22211c0178ea51d520f1440b882b1cde107c750845587fe4bfa017c06f2ee2163c04d8e31108e1cbc3968165038640647ab90590b521dbc7b5802f1122115497f8621157d16361df858d1b29166642385990b7635f46bd8d99038a40622ddc5bd077e01bcbb885bb01364144423872b00c20ccc34685cf011200bc82c876e8b9f1dacb9c85ce8edf36e480c8dd48d1b026c7549059116636da2ccc5bd00de026c828859906661a347468ea10f723a42346c09b00de41442de833300c20efc42387070d1a3adcae387b48d1b0184423868d2e6d1c1e04d90590b8d1a3642393c88b8f01bc2c7809b005e36bc7218dbc8b3301bcbb885af013641444238d7d1af6367c0e28d81053e366c4e784f689c73b2c0e18ea8866702141988333064e4bb40e794cc836f071c2cc866d1b9101be2e384e30efa0e6c0db8f431bf6211c04d872d02ca41642c48819109254d40ef85b100de109c6e88dd51b7236dc2b9870680df0594271858903be1df40db806f108e3bfc4048eef1d763a543b7805f1101171e2718dfb01360cc419381650d1a20242c4863703be3aec2e382471d2a08ac541468d89c61df41cd81b71bf6211c3968165006a1a342c48819109254d40ef8ec90b2216c47528f570f7708ac432468d836e00d42718f431bf6211c2b9933d25be219c2e388191536199451f45c78b8e138c3be81b702ca3b240e3858903be3a322e3c4e30efa0e6c0db8dfb0e5a05940e781c31d4a206442485b92a69138e0db80851e8637ec037884701363bd42e38f1b081641646e28ebf084e073c55b41b780de138c0db45c780de138e3be8f2a836f01bc2718d8900de3c6c0378ef50ae63d0c6fd88470136416440c88491b8a3afc33282030076109c84f880d25be1de443395f11bee06dc1728f1f0b26171c76d8e330f761a320dbce992eee06da271cf431bf6026c0b288c309c6361482c858910322a6c6b581df1afa19942c981b71af5138e271880915370e6c7a18dfb01361cbc396816520b2162440c81df0ada19942c885b11baa3b2c75481b7838a06da404c39b0e5e1cb40b28f030b1216c42b644e39e8637ec037884702ca199c27185891092077c7778ebb04063a543b781c504564612271c5931e86199c42385731536) (ReplayFast.packedGroup 6 0xd1c00849cd81f643a240bc49714d10e7e1a8838e834328b42af855707360e6440b863713c205246cc851d139a2144947839f2ada0da40d049cd9b3227840a4853709fa27321cfd28f252627840a4839b073a0e7c28e815102a655b408780bd2baa113c2978dc7147928b64f081490c6e15942af84930cc627840a4849307360e74066844f0a56140c424885110a64a4c94787932ada28f45168dc7060e3f02707cdc713e135ae3c995b68a6b140c29a498185e6562a4afc33d2ec5124e24990f0923b0d0cbb14493a5ca3ce424983651239124e28e852f2e9a1ad41b9824d1ad61e8494987e9107e21446e4895f0232124c266853692bf2604a04895e9b930d344674d6ba662371c4c04945892e2512679c51d06d2276252bc39b0732295c92283dd07ca3f4a52bc39b073248ec6b5925e949f0df40ac4a499f8203ec8ad4a1d823235d2147c3d9051d0ee61bc83b8943300b4a1449f59daa214a232c465245126be18d95cc9313140427f8a04923b0da448e45358a6a4b6cadb496586ee0bc43698939ad825b82484c3692d71233e17b838e9013046cbb147e185d236da3b7c39b073a14bc3b747dba5860e3a3ccc02f0f311216b49950509091346043813a851f13246cc428382761e244008382834b579408c9628829305244d7833d2b8a1ffc3c98149135e0cf4679414994ae38640148017020620241418e1912ca06944c4826f029106964b28a1d0abe155c00f801705de0bc44678191036a292450c81a5216e42b40de909c8293202414189391c3225941a18a1d0abe007c00b8149051e0a2c50c8a4905f60bc446781b51312065c85181c903963df485585eb012905264048283127238644b28557002e1f841c484d114920bec1788191131205241b181f12e0513463ef88991c32259450c84d11c3225941a1861f253e293a0a4c4d1069e38644b28343143a088430f80a1149e143c0a444d190120a0c49c8e1912ca0d0c50e85570052005c484819303e627d417d82ef020629244c4826f06c6372450c828f0fb61f843f7838909a2385c104814894331a4c50c4dc99c1e5af414549f58aae005c0c989091272259450e8029119e05bc1288103212520264048a4f13ea187c52bce19001927d670c8909001a0a0c49c81f31012293c1a88e1912ca0d0c30e95cd071e27d452b835906de39ac39296fd131128c6a7d92c72ad90a0e14192e514ad0ee6328824a85070dc470c89650506148c1b683b905f60bc4467944513110ee670c8965143a0e3c18c8351149e143cb6596b9021e045c51883b913110a0e6e48a490e721c941b88e1912ca0d0c50e855f005215a439483511d2a233cb63898905061bac727826f06ce1af471b83352cfe48d274ace1912ca28742ab8029002e00940dd8191001a18744fa861f121202ec0b780ab0206401a727c029002e040a70cce19119e0bd41a68a1d0052007c00b96c71312049408b81052105373e0f982551b9d386e17a8db69c33386417b834d0052005c0828dc91cba0c841c74e198052005c0828e1905d2157c0dd801f101e262450e8029024a045c83f9081211607140e184c9211a10147bd4e1983762874014801f1c32262409281172105386650e8e191c360d342ab80170ad209dc1b78e4f28920a9410b96469d23540c3804e8f87360e642054e7785d2460273ac427224939be1a68e4e9cbb1a8c1aa82a89ca309dc1bb95e68f7b1a3c3de4e4f84ee0ba41544e4d84ee0ba4721c36f05b938ce4e380ab11ed276e4e3845d13b51ec6871839921aa0e6c28a8513073a2b3c21387b120212b3e27d839b13ea2b3c44b4a1d81f628624f7c0fb13dd211e27d839b073a117407d8a1d112e1f14aa38847017a18dcb454e2f817a13644a24e2186d65422709cf1107b63d0a6fdc37728dd14ce98e853291bb237424b8a690c3e245c12e835f045e18745054df783c606424f0c5271b320e6c1ce8399089e150c06b840913c137ce28696b89bd713b42a14ddd8a263766294854293c3144c24b89e09baf1ac438f4dd584de4b326e8c1cb037a47624dec4971379372e1b893529b93125c5274dc58a26370629285429b7b03648184db98a5a13e26dbc34d2b9936be28a87369b5314741b28dd29683149c5a04497892e2a6c6c4cd8907360e741cf8d99139e14fc2a083db1e4e3cac27c4d9987360e64b874d8987360e64b878b77873214fc2a08f111e1a4aca54dca9b092e0e6c5bb8d8907d21df41ed8fe307ce0f6c1cd8d9903c649aa6ccc3db1b5236641cd91fe9b530e6c8cd4d9981ae03641f383db03760e6c020857b1b3207948379033012e082499d91a09b330e6c9124d89912220226c2c3df1fd935ae1f594c096ef0e645bb924a99e73f0450c4b7787360e649208a9b0376125c1cc83e307c23f6c92b80d903ba035c81791c923ee41b42d291a295bf03542284acf819a02f426c892c957303648164a9b892e0f6400f8017012a125c54d8fed07362ae4565c3db1fc52ae61cc8fda9537125c1cd839915365a3c429853b156f0fa41f192409537125c04388ce95070d4c0bf939b257128fe3bb952e946f09dc1a9952a942757a473549df869e5bda4ebc16102c61e0a4e9c8530f2637c24d2c34d2ed5219612d93068ff7143c3fd94fa892f21944d28a1901f6125c0148017020a438a4d2c497134a273e29f85411e82)))) (q (q (ReplayFast.packedGroup 6 0x523c75a886b1c2a1dc4251808900ba39924e1c32b1e223d0c7698267805e3a2413389c286573c441958f6307ce3d0a195cf11065636941f48f42865716ac7888f531de200bc744831f065a01d40f2942b277a38f4156832b1edd089677882251ea5271e396872b28ed270e06c8dde9327154437449819da606ec0178e89039206f46d285bb1d6925c607d814292970dccb26494586520c6c1524933839608246d3492dadae17ea493d1892339083e0b7820e922f005c05890a08b8f03e42e34817802e1624b054753802e1d4c052477f80264eba383c67f2de517fe19e93ca892f09dc97a44938ffa5712014d32b029d005e0148b41002d115e07d950e802f005c0ac439d8db226021cdc5290e89053e19e96d282930ddc3a54017925a245c24b81490e0e147429c8851251e124c00b814f102e37846dd8944829f1ca44968917092e0524383851d0a7221449479293092600a41cd839d029e249c1b48de102a2054c08c80bd08ae28f20a7c92d122e125c0a487070a3a14e4429879310a24a4c00b834f00520dc49c281f70efe36ec05e814f02a64cc4adb810f060e264c4b881450bfe0b5409780d71b15249e949839b073a252c1b695a51b8e14ac499470780525572249c917092e0524383851d125a005c1a780290a72270c42a8a5f0ec2124c52d8927264e137439b81a10d161ad437d4917892e245a4e1c70706da125c0a4851d125a00a41cd853910a24a4c947815302a237e405e810f0d6a51546e38a32925b1c1c24b814900520e6c1ce844d08a214bc29580bd125a297c5198e3f0a064a4c42896a2925b125c0a4845d073600a422880cd017a0e74226852f0a2e005c4e386291416270c49649c7902e25144e1d2911c7d26f61b785fe91ef0ba498448f186d65d7a1cfc373073d1fe6834972f24211dfe1b892ca8edf17b433c4747822e36a2299c53329ad1c1e24b81490e0e1dbc014839b102e146c281853710a24a4c22880bd1c7d1c1e30f80168d1b0d1c7e045ff85d24d9a2b2c36d1b8d157e9e081bf039a47722abd4bb14ba072c0de91be889717ac38e439986d61fe2147c3512d9106861b98746803f03341244017802e00a41cd8399003e1dfa012c5eb0cf1007e014839b15bd005e24b8149005215942af85570736007c1ce81a1002e11343e2954b0a5e14ac05e80250bfe18cc1a88737051e366447b89c713ce59b471f428f8e1e131a012c44b13b5005e24b85650aae18bc34680250bda06841478016804b068434685650aae18cc00b8d9906a200a42af839b277a1f1439b4017802e009405d8e33206d1a362b285570bfe18ba0d0c39b0052114405e839d089a14bc28b949b092e0524281853710a24a4c71f81a08bff00a433c449780522d020d0ce83147900a6014868d092e0524310861d07320e74288843d005a1c1c05086370bfe289c28481a091bb07240de81cb1f691a36346849702ae0522346c68d11e2143c46e8a0491e31434346c0290c9e1a344e18029139e23c430f89bc939f125c0a48791252638fc05e89e08d1b1a344e749e187360e749b4468d94ae1a3246ec4970292278429f85410052007c00b80250e52187c95980bb01491a3624b81490052278431b8d8916ee2a6c34688dd2ada22943c98a2d084e27bc9444a9b93ce271c213833d2ada573c0a34a69a2ba45ac0e18f9e94bb46bc0e091e694af193c014442188de03ec21087f4945b0d8491b49cf892e05244e789e0892f28b428d84970c6e0e6c1ce956d06da22ac3d28153017a113c295950909fe383a516c0290ede125c50584ff0ca6252c1b4839b073a0c2c6ba80bd0232113c2958a3c9433492c6c2926293ff48a490b83dd244127e690191f107ba47e24f8c34d1ced24f68bb8913a35a07148b44813902656da423cfdb127a3f8a3d8c0bd2c9119bebb2956c892f140c014861d0ede27c20d0c8172ada125c45289130f2659aa014c0290e5619bc0d08515143106863378029034205241cd8503092e14bc3308e2f0d5919be01481a1029219bc3d88a9b13f11ec60a4852f0e56007c1ce839b089e035405292b32b762b3c42387b093f3281422e8a5c933f0d7cb1548f191e239ac4cf493d87ba3fea493c49714b919be0148661005206840a48493127a18dc2af855707360e74297844f017a19bc2f980d714ae249c4c4c50309b119be0a4853b0a5e0e741cd844f0cde035c747466f90ae1d8c2de866e8ceb096433a493d83420524014852f0cc224f4281839b073a113c05e8cf2834300a40d08529073a0e6c227801f01aa1504052870690b702dc97d40298052157c2b286630c6e216a48bc5030291216e1cd839d0732033444b844f087a14ac29380a1016e052442d8a3d122e37341a385031ec9216e1b685032a1100a62af85650cc60e6c1ce80290a4e216a014c029029226244f8c6372d12205a2b4d24b24c60f7493b444b88be11644fc42c3ab42567a014c5650abe28b42938149089614ac28b84ed09ba198c0d086370aca155c01489f105860d5c31742c38e6e1c149468a6880531ca42b2855f0aae00a400f856906e20d4431781f7066a0e3c12282c32eaa203a4f8c55f0ad21ba453484ff141627fcafd89f094d30e6c29b885125264a3cab68a5f141629a422e926294d3297c4e18a0b147a14f422e848f24f528b62af85650cc60e741cd885a8023) (q (ReplayFast.packedGroup 6 0x36405284f9082214244e8895b129e11bcae0852102321e4470587f493a30d0c524495192a2274407e8157034a265a76dcedb1dbe435c1f490ca9dbf0f7c1f190cc9db73e047bf83db1f05386671784bb141e2564290811902ae268407c8e189d973b1c76d8027002a040c00e8125022e3b2c8414edb81f2009c00a8ec70206432276bd69313413b3e1a196e49d9b227c40296a69d9703ec4ac4ec7802a009c0b5816528fd3b162b081670ad605ac16e82e306ee1ba2761c0f911cd3b0629495889d7f1b94a1c4ebbae6a0b7a758c9e1261d3abe3708e389d5b069c984407780ee01fc44b4eaba24a42fc0978fc8938f092c4e382449d5315b46c085a7080d3a961b8834d071d3a8629583cb0d5936d611f952e89af36d40a8442b8a1a03ec4b883a30f2e1e5441088350856135c2414e9d84a608ba74dc7932b813a661d1850509153a569fa8451021e3a4e31b93aa9d1f15fc9704e8d9b321d22740c6e10db615b23b2c36129fe1d940a74e778a4e12c426f854287030cfc1c04de5ab2e37946e34e7387965752738c1f725d2091440b822098db0e8c6364e4f867a5a5c0a74e3d874610a271cc52d0e8938de1b08e338672143cb724e2f8a26509a70cc35f1c2f58a40a84e1386aa1cda707c5290a261d246cc874a9bfb0cf4adf8fc0890b142408084849bef0464a654de5906a1e826efc65b0caa15b214ec3e90539086e10b821b06691a1e2d486870ad9374e39b84dd09ca1d2496288589b53510c9d44da787c211849ac94469b4b580c31286130ad936662d786030ee136263698de29b0b169ca504d818c0616c42b64cf3897e17ac38b4be789fa14da5bbc52315bd2d0644994fa95bf0db4949928f1c7e1cfc05e86371ccd2b3e28e8dd2953714bc20c865508a5297e3778a430dd1005e00b8ee894bb005c96a47d7802e1f5a0ccc0170331296e00b972294af005cb924a3d802e3aba519c0172c7d28b600b8ec6944f005c8b94a0b802e53d2322c0170c8927a600b89e8940b005cae849ef802e5542067c017019d279e00b8f0493c3005c76049db802e54da42cc01710b1273e00b8de4938f005cb0542c1802e0b024e1c0172a69260600b8e9a917f005c75548bd802e56d2306c0170c19219e00b95b2902b005ca92480b802e542a3edc01728d11dee00b93788863005c2184771802e4c8a2b6c0170ad900ae00b802a8edb0d343ed458b8a5a1b443a2456f87c251ec45f44f7808e37da27ac5072a7913c602483b689d7408417081b0876722741c495b686671544a0c43319b0200bc0e48e70865b15f4315432b80e60774a15429d9ce6202ca314289805e072c0e78d7684cf128c2624225805e0cc418f8dfc83bf036411041a3837a07246bd405d805e3a3473681bf1af900f67a9803d1ec63bc438a81a300ba00bc7448ed3037a3ad40ef84c4834700f47b18ef10512068c01e8f6300ba3cac77884eb09e2099c2d489c7044a0b44257832b1d02384a133c1a300ba3cac27584f104ce12b425b832b1c26515c14e432b80ba3cac0d1803d1ec63bc40f2829d9b4a0f8c7a14267898a3d4a112c72d0e5616a437441a3802e3bc401e8f6303460a24397872d0e5608947b685a70afa15b413389e285131c547a94267891a1cb439586e92d862772112c05d0c6e531a0d1c05d0346531a0efc4eb09e2099a0d1c01703be00f47b1805d1e563bc40178e890e5e1cb4275872909e2169c0d188bd15824eec2b68f6f0ade16047888225102a4dd475a8267a62a12dcb6b8e92844b010496f92d706661a5c0be41a3805e068c74441df807a3d8c02e8f2b1de200bc7448abb0347076c0f28eb51b4a3b4c9ba803310361dccb9b403d9ea6017479582891de200f43868e931d6a077c0178e890aea017479593d50b5e3db41d98f42807b0174795803d1b4a0f940178e891ee6077c2ba85bd20ba4e8437a8e390e5a1ca42c286a8807b3dcc0ef8ef1044a00f40ec82cd27624efa01ec05d1e563ad477881df1da60a7401e8f1104ce3d0a01ec071005e3a242ba85bd278a3dbc71c84f70346219c07192d7007a38f214ec05d05123caa112cf7300ba3cac27584f11cca12dc24782251d6a2184144c3e11e85089602e8f2b1de207640398abb012a0f740248f1083bf00bc1128e8880bb00bc744805d03be3d8c112c1cb1da5077e02e89811c7a06ec1128f731de200bc74484f5063e13ac193872b065a16ac9dd8f6f055a0a240ef8f1108fe308c7a993b30e2a17ec60f86bd17ce0b9c04095472ba5077e7408f5280bb3bc47a9805d03be3d8c2d593b327c23a047328e3d03ca04bc6d241df80ba3d4c1128f731de200bc74485bd0aea16540ef829d1c7a00f496b88671e860fb46d293c51c7217243368ed2853b01741958f5283bf00bc744857500ba3d4c1128f731de20a7473281df007a38f4195c5871c8d077e3d492d72532219c9e184f71d6a3dbc0b3858b03bd00f60178e89007a1cb4394817d09e60a147b7871327390a767a9805d044a3dcc778802f1d125a042518551289a391c7b78e3d09ee4c04279405d93863694195802f1d123c442bd80411ea63b4c3b88f632766399402e80890eda4b7c1d5841f1ea63bc438a85ab0e5e1ca42be85f30de20a7431986651d6a3db4101877a8ee3270c6d28f431da60cac0178e891e2215ec0208f53044a3dcc2ca81b70cda) (ReplayFast.packedGroup 6 0x42e08588e1123e098449d410b821623b412d890a8217094c12a89b0804708141b78023026e0c5c17b8ecb021504de0858023040a0dc41b7837306b20c5c2b0801d004e15ac375815b122a252409b812502ce115c17a86c711b504de0f9816702d6059412888db05ea1da41528085040203bc08b910921ea44b472481370566081c3c487d882b715ac102837306de1584375810b00460dc41ac8167003a009c0ad82f5024a18fc2918695116a235435e8117222208a4115955e8d2b059c0b286950d7a045c88181bd22211a564868251127d18fe0b386950c7e1af449f86c7832e045c883469591aa1af431fc1172239115e8f59115056e46ba100c01d1e2d056e0118165040a0c5c0b5815a8217008c102836f062e05ac0b288eb021622e417a815b90de0a92085c36f06e2246c128810b05ee47b2085c36f06e2246c128831702d605940ad810b07160a9a0adc16522ed042e1b7898b0ad60dcc2b086eb06e2246c12881bb1322059c00e802702ca042c0e08fa923da484c90786bb277604944bf83fd080a12ca085c167236d008e011820506e60dbc31f89908047008c1028371021623841b7837112362464392801d004e049408b815b0f3e597a0adc36f06e2246c137834106b21f743c18e9707164452085c523040a0dbc085815b040225340ab8e0113090806013836f003a04942b583730ac21bac1ac820112d21af408b838b22590806392826f2e265c6c486415b82161e4c102836f02b604243c9820112c25a4c50a42018f261c9410283591102115c100895888af13f422b415b929a5a4c4bd410b8a4608141ac8167114a1e7c0a980bd06b224d439f4023840a0dc41b7837306b2008c085890f14ca25ac4c688a71281042e085820506e20dbc1b983590e4614740ad896f122a26444a4834503e609bc3c1879f2661056e102815b06de0dc448d863f803a009c0928117071644ba0adc10b0a3a140439086f5040a0dbc1ac815b003a009c45b873d2ada19f42cd863f120a1a540928967115e211450e86c692cf059c4b391b7056e447a4b3c1670456255608b9112926b18dc3fc822d04564192482c10b0a0208141b796d5129922de085820506de22ac3d288b727f2253245bcd6b11491e8e0f9934482171c84084820506e20dbc1b98359120a294c4c28935114e2582011c68b002a008c10283170e6e145405d84fb004e042c1b8836f06e60d6444087a312de26444a48a0714520d0413781f329a202ac08087911b5a1fba3d1c027002a042c45b894d12aa02ac3d1966a916f0d0439288b7125e25ec4f581f32d7d22de1a0872502ca22dc48d897903e6534405581010f22535480348b786821c940b2826f114e24a4b49810101561e4480396b72011229e13787252e261e7c9fc4881840a0dbc1b9891511ce23ac47d96930f4752b43c847218d1608141b7837306b2259c0af8721122a239c48688eb120a1af4a6b9717114d1c864b3820506e60dbc1b883590e4225a4531898b127e0d04392826f03e61fbc3c88e6b2e5a27f430e8a588e431a2c0af837106de0dcc1ac83170f461cdc27d88810a361c844a686bd1b611c861a08693125e1c844bd488192de1a4c51447a394a6261449a89610682148c390c1f32ac5081644087a3040a15642b587290d56259c7b7420591023aec17d82051d6a22c2102c8810f46042475d82fb05e23ad439087290e56059445b88d911b6232c45c83450a0209bc1b38e891da608143f796249d77220418f838e8f47220418f88cf11020c7c3948ebb05ea1e8a75dc881063e1ca43d188811d76220475ac16702ca3b4c75a81bd1d113aee1748eba9dcf0a9c33982a49d77235445c856b0e56158437588db0d7a3dca440c16902d622041a88eba9d8715642b586ae94c3045c0cb910893a33e9c0e1916892cf259c530896b0d26288a4b3c9d112b21a3c4b44881805a2204962493d82ce059449e4881869a059c00a801d02ca22040dd838d0aae259c77380d7012a101420183fd004e005408181671dd205bc76190bb208242bc852872721793ba60b2917c9dcf0d34440838d12ce0e341a6816702ca3b9c5348fb9037e46ba773c16702ca29a401380150206059c0b781bd03923b0c7be496782ca059c47389671f5205940b385570376005400e8095080a47924b3c16502ce155c0b4825104be24644b38677048d27463488697143d22064e8834d11013b7e28796750e652206042888102ae3b7c525850301f2456c73e4edfadb622064b581570a1e22044b049d182ce059476f88d90a1e0d3445b838d02ae232c73e851d0f221e6c949889f26624b0445c89d111a93b7e1c681e69d9b05a40b5834f1d7700b419a4e4382ce05aca0e49d182ce0074013816b06de3aec4e84e19ad1e5a424e8c16702d6390a4adc36112a33b347294109821203ec08486b181f22562084c1570d6204244ac89a106be3b3c2878a228d63009c00a810302ce007401386b1129e0cf4ae0835f0f221e4c94987ff12a22534092811727f241fc0a6837f12de08a4972891892a336240a7896e8d6304241a196930f261ffc35886972b8a26e2358c5590ad6042435890ec821338bc25d84bf1c32254400e856107ae156400a9419004e04244ad808501f63b6a4adc951003a15841eb8559002a50642b5802708f6042428987290a7e055c09380fb1db6))) (q (ReplayFast.packedGroup 6 0x33a14bc02f052d246e1bb89ee922b14b47408748921b14b4453c35106e61fb2424c27f0d111fb674693268eef0dcc12646c79d7a14da2b3c1672e91087e36385670ac2059c0b4816b02ca1ddc10f834f044200b442487ed0c3e2404331838b06de229c06a890b926a41ec11491de914f0d3c765891a8fdb05a40b2834f0442028448587ed1ace25023f6c34f02d2059411080a11ace1fb2424c16902d61cac1b983348fdb05a40b2834f0442028405b8a010a1a24340a38143060e0c2407788a705ea0ba446c89150fda208c4244915931a065c08b82b89217242c4b5834302d205941a78221014202dc500850d028e24363c98853109321240ab8a4a921705a40b288fb869e173c110421f8eee1b1c0b48165043e242c18b83590442028447d863f0c52252449f8928921700b40b4816b0c7e2406394970c87670ecca7d48fb8c3e18fa10fc7770d8e23ec050821f1ace26e210fc21f005a187c06a816902d61ca419a8359123e00740138901129a0ddc4b9812529d124060b4816b0e520cd448f85670ac2059c114822d1202198c8ef490182ce0074013837712e604944aa48fb8d8e05a40b2822106ae0d4c4dc96db129d1dde47d86c702ce05a40b28777069e23fe4708dca8eef24044dc877711fd24060b4816b0e520d5c016833506ea0de44b989bf02b229c447989b491ff143c0b481651ae239f405092b7129d23ee3638167067a0d7c39e863f02d205ac0b2872906ae18a411080a1005a24fc19a8379140d23ae1ba890091c3035411046c7804623b403288b104c6095c48586c711c11cf639e95c48f63059c0b487b08d8f008c476810b06be24540b3816911d6243436383750f63091c12286370f6123ae4a888ff0a46059c0b5833d252a135c475810f0db223ea4a8c33d1eb905ee71f822d2ad900e601c933b02f525364d889bf0a46539cab7494984b627dc49fc50d246d24f60b3893d127724bc8db81c1241d24be0de81cb23b91da62b085592dc61da404985f292473b34011485f84b6217a48cc3711d99243e0b38165295124161e58da891f70dd417348f3aa860422473cfaf03823f8245bc33d0a1a051242fc52310be3782457c63d275507460e8956c914f05ac0b28353054922061af8dfc8c7f18fc382c35f00dd18fe1af863e831714a4382818b11011c1600a802702ca041438248819d8e0054013816b02ca1c4c7b8487b855a1c4c15247058e1a1c14155484585d63ab23ecc1452bee1e423dac5291bb51cf63fe9293251e1baa14dc33f2b89056e4a8830f259904de28e933080cb04dc03280230536056c4da8ec305d6262c50f872186b637f2238d2a507050a6e09b85590ad61bd414d86a886f7045caa4429b88e21ca437a813700ca3b0c175829b005a4b14013801d024a0d7c011837b06f237f44bd892f11f6045c129911e86f70d7c0b3837b067a0e0c3fe87ff25264a3c3c986eb2b8228a2375ce3f2ca655b2363c8eb14e22452238c13700ca008c47683470dea15642b586af05d611c2358cff5229e04bc874469596ee1ff231fcdfd1445081628e87b4826f18fc09b8015004e05ac0b28105055a0cdc1aa820488d7045cbb14205ab8a1ffc3c988952b8253ec5114137826e18fc102835f05060214ae287ff0f261ff4949835f028202840a284cb08d6054a31fc15b00ca008c00a8027136a23b487889ab068e18fc175894f020603e44d08ed70482142452486930f2a0c3c8738de5106a269caee90e109720fa44cb463f868e11c64b981172ec6268222bc235045a46c2159c6b50dfd056e03282f902b5081619c833b11cd080608b8134826f03ec358410b86f2059c0b48d8680cb1da4011813700ca024c4cb4065840a042c09b82010ed25b8c0dd85610ab2059c04980d901ae17cc4ee806504a6248c1248e430ca225d453889e280cb059c8d7902720ce025c33b806523d10816085813704021da4b7185610ab2059c04980d70be608144918253235e419c11a867723d108160b381690ad609246c9865110f508063b4809311e504de0858769010a5b8c2de80230ac215640b3816907b217cc06b813711da243410286b5067a08041ac835d048a2382102c20502721e14949965f274e2452102c167021e045c17188ea826f04dc102833b021e1da400e80d7010a059c0b4802702d6049c0928d9305660b7c25286e506be11c422b42b386ee0d6419d82b304a6115e4a4852309ad0ace1ac833b1e320dfa102c137021e1da400e83d901ae02140b38169004e05ac09381251b26247c10282df06ee26fc103cf092cbd08161b4810f0d6a50d437289bf0a46597c3d288ab26ca114209bc76901b20214b71816702ca04dc17182b302ce0b8c2de816506760814103816506be045c1c18283100203bc3b087010d160aac07c894c840b059c171816508ad04de3b480d701b25b8c2de816702d205ac35a82051b260b7476286e506b218fc34a8a63026e24fa34ac33b040308041c1463f8d6a16f44da89bf29be37e2102c6b502ca0814159c2b312e508160b2820508af262c159c117040d081619d8204840f445487a82092029081637f888d100a5712100d5030dfd04de129962d1bf1042eb7185ed0ed2008c0b3816902ca035c10091ed02160914a7681368403035c011816702d21c3c0ad8ec7062e091408591e482b7008c09bc10902b1) (q (ReplayFast.packedGroup 6 0x12e441e88430996248c2848a10908712e425f8391072e210c29185211476284451a8955147212063478481106a2264a704955929a01a441c89a9129f1e6cae04843907a0e5c1ca8923142228d44218a39129a20c441c87f50f361c9451d80692b8226a24a6c391072e24f607d848290870e441cb83950e461a3ca6e884292470e5c1c981190921122e1a69372890f121c266848a923f0d54351935e9237374487e49198b56114248bc91724ae0f7c935491787d60f9492049159a723584b738c34921f12ec6e0490da5264a3c0bd48fb82fe505a479c34f2d9123b61ca83970fe1238e19c80f92b7e0502411c611005513d672984f5113a134c4118be691b7144c389870d0e6e0c5ca4b48d980f6228a46ad6f9186234d434b8d5c91a301d40f283fd2855232e024840327bd231e1ba82ef2b0d1fb61b983510a2a1fb214cc5270531230607c80fb180507560ea8990917f1614302802a802b00544c547ed802a1fb2453c015114d22f600a890c9177005448a48b9802a3ac245ac0151b0122c600a8dde90df00547404867802a3aa242cc0151b31205600a8da49017005470747db802a245a3d8c0152bb11a1600a8684833300540cc4771802a3b8a3b4c01514b51cfe00a8a568e7b00544aa46ab802a28ca322c015145918fe00a8a268c1b00544a6456d802a19122b5c01513d1159e00a8a048ac3005448d4559802a278229ec01513b510c600a896085b3005442c425d802a273a122c015138508ee00a8980843f005445f418f802a37b20c5c015117905a600a860c82cf00544334165802a205208ec0151015040e00a87da80d300542184065802a1dc2015c0150ad9009e00a802a8047086c0c7401d80d24f9a00bc2d90e6d005600b8561002a009c0dd8559127a17d4479806502b1005600a80170c3e008c12e88ed004e0074128823b023a040a00ed20d002a0594013893d004e06ec2b0855911c500560b280270376005400e80950bd624f20b2c02702ce05947d4802702ce05a40de816b83923eda0b4c02702ce05944e8410b83863e9a084c0d50489005e00b80658046080c5218027043e243a00bc065002e040e013816702ca460c0de91c2802f0194013853d04ba26e400b89ab0a02087c12f89b1021626fcb6a810312e5005e12e853d02d2019401385610ab215ac0b581090ace1cac08583791362062c12f897b002e23b22b3c25d02d2042417689b912e626fc1b381170a465b2c07d89a084bb019412e80268a7b0194013853d04bb097410f453d80ca009c48f8251043d05a603281690477009c0dd85610ab2087c49e825d04a217d4085891e82d30194013821f04ba094408ec9bf123e009c0dd830302070dd43d84065804e24f48f680650e2a4832032c02702ce05947d4893d037615842ac85f9080a4832013c0270a7a290c39e816702ca3b4c491838b0239009e0ac81030a26509c00e853d00ca040c0b2816906ae088401388f30c3e1da42b0855902ce03640f585f30a261cdc76182eb024a08ec1ec83f922161cf429e8065040605947e191771de647da081c1570ab215ac39f81090d561cf431f89b9129e159c00a8027020603e485b473f82d614f4032835302ca21bc156868b02d21cfc17a92b9014218fc88089b88e7f14f40b480652572059c0b2811c8e7b14f40328203043d1ace1b592968acf26d4348894e8a7b2364394853d1176008c49189190c52187c1ac8373116a055c46088d111b6232c27f845d2ebd14f60b3833d0a7a236c2b3821f04a61cf445a45678a7a236c291833d06be059c1c287fd25264a3c71f86eb0e7e02f449a88b48a7b236419e835f02ce22c41c287fd25261acc4798567119646dc45c853d056e3acc90986d1118d1ace35988b1843e094c4e488b502162342359c8b11196140c35948b191aa15842ac88b111a217d447d89c984c2087a47dc35f11b2483c2df833d1eba37f44e48ddc916323641be861f021622c445a833b04a63d748f688c7266a0c0a2b3c3770acd236646c863f1175236646c816902ca23ec0114a4382d20594a0d80228acf4cd43698566947b0c94276874a945302ac87f8e6a8073025c01c42c3ab3e0b0c93b83eb1fd9288e8e19183037e3f4250fc50b0701157e2af93c122d2071c8d64a158a4a12ec6ed4a0f86a6290a4e4ca0f09722722505c10f2c39281e3c988950e662d7c7358d1a94035434abf874493fb180c33c49f7830a297216bc1ed008e07a2169c2d705a60cd23bdc165005607f43bd9063036927be0318097290927ae13e957a93c7158c31744f789ee387c2c18165295616ac1fe85f70bf253944e149dd87c64d5a4d3c6cd04fe0b824cbc29f231904ae009800f02552646023905a931b5d64adb446588ca46724c5c37503ee09140d6872906ae262c40a813d2d59262e1ab872906ea07dc016930b1ce12616860812f1f95255617689548317062c084421b805e086a1bdc36506f525fe19c8f5c92e314244b8497b89ca37aa343c16b0d0d21e633b887892f30d3cb3d48f786de23da195c405065525d61768e508b7707642dd41558a46055227bc58309ed25be0178e6892d700bc6bb4969805e39fa4b3c02f1cd92586394932481e70d8c0794959861e5ad23dbc3090f6d25561ba8a3c929b14ac505494986ca5c6a4a0c57d2e2124a600a9662852700bc14940cf8ac2) (ReplayFast.packedGroup 6 0x1e4c0ac84c90eee3f045154865800a293a24ac6291c890e5e0868503109a14741888397143a04342818393092a28d430487f71e523d441f9887e872f043428186f5109a00142618f50872b043428d8503072e0e543929174907b195445d47678da65554273883d0ece4cb241ec27f1afd1256508849512b92096394860906aa1a8c26f84dd0c2e182c6e982d906421a243a287678c92062a24ac10d2d2604043ca883511dd122641e879689031b54365802a87230d846fe410d800a285c07d850907220e5c086883109050436002810d11ea2952086c0050902293424a89ad06e60d440868a47119e001424a88fd135904360028495135a285c284810d145e0e441cb876712c603ec2418831107612244f889868ecf0e5c2424495800a22cc50b44898d820e5c1c9811b092910c623a8f22821b043429680050e9238e4190831706e60de44d68937086200142408a4d0e6e137c28a868913e600142408a4d1452241c31288b08863001450b810d266a261c71c8481149a1a2cb98863f12c510be395874b147a0c5c218860509f1043600286e5130e1b445238481149a0e441ca8a170a12219432a886f0912258c1aa862510b2241c28a834713e602ac217810d10491226284834304de1a4c08087670911243e137824090cb00142969327135a285c3728721130d12060028481135a0d7c4328a470eae285a432c005090226b44878521145e5644ac78a41126e21943ff87932a5e001407d8a16921f001424089ad0a1e0e541cb951a8903143c3918005072e0e542408a470eee28bc29087f10f3e00143bb8a2f1e72243a244c391072e04042444481800a120450b492387961054a4c490f9d66261a47ac397072a1c9447a48fdab86003247cd5a71d3d23be1c8839709fa120a44cc6e511324e4a453c6491d5d226621f84b6909b0e5c1ca851d22e920de324858a8fef0e441cb83951e1e45d23dbc7b705791fd629787ec8e8714bc45344298e261cda192c197057d01a607e8324800b055c2148069000a26a41c883970a1203ec241883110724a4c3cd8145060e371a214c00502ae268a1f7c0ef1cdd01a60ab8005085212ec4db89a300d212044dd406987de00144d1806913320e441cb850901f6120c41c879b0d1a23bc30f86291366116c4ce43ef800a10a44d184bb136e12044dd800500d226641c883970726142407d8483106e20e440e879b07de1a342df88ef0c3e26ca240c391072e141c2404429800a055c21489c1134600141c8839701f6142424188390f3637c46ee89ba88530014034815713320e5c1ca87250e8626743fa8157000a1d0c4ce872507220e5c1ca850d0a461fdc41084288feb116c4d9850d0a461fd43c888931cd623bc30f89bb069655923a1c00502ae0e441cb852315be268c4188898864b1a4c2434005800a0c92056c6b50735001605688f9000a1d0c382861d12991a565bb8b4087031a544cf400587020014382833d06be22cc1c187fd16ee28ac6ee8a2487030e0445988fc87030e0437a86650b7e243c1c88393053249ac92085a71099243e20a80690722243c92b89118afa16ac2f9490f8a8201a401e93f11ec2558247ec0ad13d90e0649e80ad11f2144448783809083148442048f9916627b2249c50d1d9d02b61c080ad0e86124c459852514564cd4ac4897d12620d6c0378a250c3e3a7447e48f58a461fd2401c3b7076a003caa047f3a32e120a3a1c8b31435124e2918725072e0e543a1438192f622cc50840ad815a0c9603488b3139502b620f800508b622cc4bd8a1100d20e4425d8a210b7e49dc98c924a800f098477e8e6a800b0e04003800480170c9418e880a800f001c4a685231bba25ca003c0071bba2894491833d06be267c1c2891104b654b44a14007800e1c944b940078a1a0cf41cb8395092500161af83810016001c0028397072a280c19e88f511f2377450487250fe61fd43f888ab10061e443cf8de1133e051c0a99431015923e62918ddd141123d628489ec8ff70de440543818a1e01a41af9519072e0e54a8d83810a46096c47a87fb141224aca9688f88ff70e441ca845b0ff523d649289e52a5a23d24a6c8b3144924f64598a20890b1a4c24248b387220e5c28480fb11665702491ce9b0ffd20f6410842e8f4f2ddc26dc7fd029d01a626d851300d2509a3a1c14f0a1a560a26dc4db107a0e441cb87431422141c3d347438e46143c4b044db80d220f439185250a86137c27d83cb2baa043c3a1836d0a46136a3a1c0690e86248c51547438a4a150c1e5889709be4ea4270949b0caa1d0c06b88bb26521604206492380d214942a184fb107a0e441cb87a781f622cc6f844db872e0e5426d87a702a120f60348391072e20f451c85250a8613ec2888a25140603ec0ab89bb116622da41ec069284e148427d8923129a20f243ac93d017a054c43a87a50d6a22aca9883cb281e526a4bdc5212bca1e8441f892292e70d7c6fe8a2a89af0d7c26b44938fea124a4b0c397072a14843f8883d1245255636893a8927b0f2c74a4841823e124442087a71d65210e3608365023e46d2034c391072e210c41980691133142449e406992aa12e442188331132148449188410f4e579408c89a300d2597c51549558972210c4198899129a14242878a24929b148449188410f4e23b41888dc691332844284894c9087)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdb47834f119992331ca3a8cae9e1f03e4b654f0b840a18b61a5862d10a528861b58531144128d62958a34944354241858d752d3218dc05e810f14413bf61858d75017a043c77e4f09a9ca182430b818b09c215b47d54f07879614ac949928f02a6054405e810f261a510c31b9459096d3aee1859509017a3aea782c35502ce1cda781c6a329ca1c5c36a818a9dff02f444c4efd8a560f2c986944310b212da77cc3a300d1288635a8a20874b0e9c1d2854e9ddb39ac59646a78d4e1a7c2b6860c91330f2c84c889888af02f422892e308ae3bb277ac0df00093bc628e84ff0a72214c3c98851252625c47e080a9060e27640a8811100093bbe6fe8bc29ddb41cc902845104524b8c8ea4d3d9bfa34f2775cb2d142632a2774d07523ae08a49034ee781f603e45f94ee38ada4ff2299c51b0a653b5ea768ecda9ca1a940154ecb899223e2763d2e325e2192c2284ec5a72a22d257ec34315f906e697181b92ba93b0e11591d69d7b16ac2564ebb8c6e4c3275ac047008a2514a2e4eb1a41a476c0de91a69d5f0d2c7434eada3da470c0e18fd09d5336cca2882cd09653a760e691769d3706c42958db328a20b3425b41c18382467274bd46d096d3a5608783949d1b18f471041b9a5c606e2744c4c924e535de1e59099079614ac9868dd7288635da740c1cf0386477273fc1cf039246b2144c2891af939762f48e5c9217190c45d47f992161fe261dc813187539c633c84510afa0f2c1e885f897d31b7c3738be89cdb180c2d386770cc507068e981c09cd316141564e5d881621f40f54e53a1c6451c0978fec91770dcc45d41c1a3620704901483d86e620f2551d5b1154539460d782449c930a5c1104be9858a2fa247bc6e511ed36e63958db89c872b5cad88a9c9c7314b49c94e0fadaa319a6f6c52b2baa12c41e886df0489374e23a8dd29bd70fe41fd9494913314ac6eb8451089e510c25b88990dce35da6efcd6b0c55375e1e5889693d704844f54dd38dbe212248dc91b22e246cc0e092089ba3180c3064a4b9496482a6e0d1b7241e07048bb4dad87a2169ca4c49f393e644ba6d4c55120c136963028e9e9b3305fc79a92b89b0f14ac25e85eb079619e4b93864b048906c697195772a1a06c4abf93f689eb14ec42892930a3a4cc45b48b8509ea2e326c0d4711bad0a261448d949aff3ef47d881c51fcd35de30386629adb169c2ae860c8c4f137c31392ef095935ae2c482209a6b26e430a4c29a7a618525f4d2af00552d0613796b091f70be447d4adf8cb63aba4e9c9d317cd2b6e35196351cb9299e33c8a658ba60912531c6a50bbe1c7a52fd3b1266d296e0c388b094b321bc71c4a578cb6185252ac0fb1a19294e2969554949b30f4b498d42949742cc23f91f2948f323cb498bf094874a4c9478e3f262e55b2520c43f28a528ee09e962e94731054226857911611f1632787c493b314744ec4a35a88612da519c2812af522662968898945f048c0908026945b28ac5fd8ccd0d2e32c2515d3a317fa1a3c5f9462789be459a173c27705cd185631386150055289e535843c922f0d841b5960c89eb03f427a4847922e211a512c4750d1128862288a1ba78e23e250bc1f7044128460cb82b882d705ac8b449e3ab6e30a2163c55513c5091e16389b90476091a504c64b0cf128162ac89c494070dcc2b549f5898648c24f9c12f219127be18292f493db3bf4ae049e99bfa2d1a4f2c6930e01278630284528d931b244e249dba74e1b266b686c90315274631282d88d9f045c62e46458c4a2054b0186450d9e5aca4e7c6c90c89272e31286130055272665f92a71885270e54f8adb0d7a2b72438c55528cd1d6642593a510e1153e3ac854e93831a3469749bf9bfa34ba3dbc35f022e05343d092930fd21ff43db49bb8bda1c624dcc72d2615223e447948c9287250ca0c4005800a27ba3aec0050eb91d3e002874e8a9f00142a74751800a1d423acc0050eb126de2df86fe936b547497d49b3897e578a4d8c34f2dc126b607c80fb183126ae01e844693531a74352856c93470d9408b89a181f65b2a4cfc4bf1bb12676a3a8caa933339149214991897e509a4c7c2f51d45262e77d8a5e930f56dc6134973930e214c4b949878f2637c469540d18692034442948ed85d223b24c0ce7d17d125f607782e904ee0aa4b0f92e1137925ee08786b5137a2dca4b9cbe71a5525b608b8c7692c70ba4b9d88508f071e7c3d087830fd25c824b0c357101523ee2f688fb0e3915ae297856a92bb5c64998494d8c4a15aa4a1c01308f515ae3a486c90ad524f61a9817f04ee3b9a49bc673054d066e1b0825b033524c618282e29257538c96c8be6924b17ac4514907a74e1b246b6824491fb018c05f88f58f2622543ba48ef8ffa0e0a3bac0050696143ca9781472aca037c01b8774856b0db43929293251e0ad43f748ed869a09dc6fa8396919f1a8cb6f48b384ee0bac97e488f803611ea432c31b2dc1213635a89bc8fef27d470643978f3e22946fc965f07271ad408789bc86230dbc1748496821b224cab24005821a140c28e80050726213429b8723062221444298d7525261e4c08788651376046473e9331147225b44c783958dca26f21c9c005021a14741ca850314ce1c8c4768853111d00161cb810d0a3a0e5428180050726213429b87f71ea20c34794885307e6) (q (ReplayFast.packedGroup 6 0x13d422b807908b213fc1b68f0b1d762eb227ac4f508ae117403c84ff0c5a3c2c6b296d5266a321a316c4f508ae117422c807909fe0dac24a8ebb19f513d622b845900f243c427a87770c5a201c6808d8716cd201e3bb88070a3a274c5a748078eee116427f89b11b0e2482316d0f100f2115c22c84f509fe0dac24a862d1d762cea316c9b11b0e315c08b88a127561e4c31b95b714ce539460444f588b213fc78584f52b8614745c08e0113e230f227ac36b09ea56c428d853710a61e4cb4c86b506d63aec76c8c57021e56dc4de8c0889eb3aec67f44958a3613fc316853688af115c27f851d0a72214c44a8079092a13d22c6c3cb141513d627f94fb18d9125622b807921e227c4427445789fe147429c8851252612541b489d902a202f40878457097a595222bd0f1092a115c40384f50a5a147427f853910a24a4c1b48151021e276405e885307962a6c98694430cb6498c25b88bb1dd206cc2f48ed5270e1634a6c960e900f147427f853910a24a4c1b48151021e3bfc4ec44f58a3a13fc29c885125260da40a8810f13b202f444c852b07964c34a218e9688af125403c90f108ae147427a8807266a3b0a403c4ff0a72251c42944f588ae13fc44884ff0a3a14e4428928f1bf21ad4949965f021e115c42989bd13e5115e22b84bd24e5115e27f836913b202f477e84570a5a4c9c4858ee9266a280455382f51281115e77e84ff08ae147429c885313e222543c98c3b149a201ca708c22892b43c403c8f3f092a13d2427c4ff0a3a316429c44f58eee13fc28e853910a2214c949889509ea2f8c427933115f226c45c744f589fe147429c88511756214c63684f5069a3c2617b8dc9064237d25d5c36f05e25b8418c92f4892b125478490f11e7e1ddc03c853b10a613fc5d584ff11e214ec42984ff2daa5a3c6434495a1e23cfc784853b10a61ddc03c84ff092a2eaa784cf3f21e21b64178836f09fe0e3c18c82e1021e3b62761c53b10a613fcb478c6c88af13fc22b8aa706d2276405e8ee903620bd49154aa7ab8614ec4298895154d22464488c6dadaa2e3262cc85313e72254a7d89f297575a3c5c0d6d519152a9eb6a8c3b1916201c5f7445789fe0da44ec95090c6e115a4f9c81316f5251eb478be291f327cc7e8458d8376074c0ed81d9233a49dc7f6857507ca163246fc07d0249225e2d98f68852f04fc85a80a4852b0d44351861f1b920bdc190961480f343c403c8297112e0a5427f88df08b20d44b7088f912435b5462c48f986a20db46d895090d6a18dc33c85d30316539434d81071182289487483210e2a0e3a46fc07921e20a5c14a88f91242187c46f492186a25b8427f849586d6542431b8495240e566c11592f123ad23e627f8f3706a25b8429d885125263c2408390e301f63cea03cd0f1052e225c14a84ff1e86116447c84ff00f25b5428e8c591c0227c4605407986a213fc298836b2a1218dc33c84c9241a01e4116822b2d8e175c83b91db01964bc247ccbaf1756146cad88b8113e238045b644958c6e19e4acd92070bae574c7614297a1e2225c14a84ff052e116422e8f4b19c62ea428d8be72d320dac42986b52daa35d407d879318aa043cb4d89bd180d0a5e87888f9112e0a541a884ff052e251c24a96e12daa322224ac4ff11be5b541a896e1092a316463883a3102610ac8fb8bef0142096435182f71b322a9a46fc53b10a61e4c27f96d52e662c7214bc8df09fe23c41a896e11242125414b83512dc213fc478853b10a213fc48696d518da47da490c53b10a61e4c27f96d515e5237e490853b10a24a4c1a896e11e76237c24a83a32495237e29d88530f262144949965f1c7e044446f48f9912e13fc7a688f908b211745108ba895e739ac58b48f9912e14c426484ff1e9a146c29b8851251e4a4c295956d0c6e5bd478c8e3f1c221ad447c48df9cd62bcc46f80a9000924865d189211de123e625380bd11f13d3614a88971e963d0a58ece6b16393d2e22c845d19f93d0e44b8f3f8a623a2244bd0f109fe0a541e588970a3614dc5058850912f13fc44b8e5d0a3a27c47008b7c912f13fc44b4a0ba51e4a4c29595a52cbe282c6fc4f198a3614e442892930a565694b7a965f141713bc5054efd8a3613fc78c8538912f0d441e583691dfa0c2c05e8896928f251c7788bc480f34834116822b20ee01e48ed4f3ba7f22e12579c97115e53cde72e89f110262df272ed6d5171d0a5627f90f10a621ddc99a82950992570c939845908ba0a5eb6a8c54852b43c404ec8bd1bae0f2c41e80c7019614b49938777266a0dcc3a485af0db652744e5809d117a13941a8839f01ae035414a8e5d06010a5639482970fae0a5497b4f33a1e222f42969335264e0f2c1ec8dd724c6527406b80d523ae481c7f691ab206d008e2c480229bdf01ac6f74ec5a7a63b12754cea927e520f641e955c96830d0c5a048cf85ee233a4a6c52f1299122e1b7848a92ab12f44aa4f2b83ee364a747c7031d1d21161ba884489ef078c27b4471867a11c2433c60310cd0eb61b583ac9bdf16946f741b787da06da68fccdd08be34825dbcba108be2eda66dccdb08be347a794cdfd1a0d3c966fe8cd29aef37f46864905a61a35dc2d789049e4337f46744f1f9bfa338a78dc60b1e0a059c26f8617031621bc7914f199e0e214278bc0c7004d3c56a3a8c9c9e0f) (ReplayFast.packedGroup 6 0x14cc3a38a7118c2140c22f880718991d1e068851b024201e43a3845f0a0621944b1853690cb146c09085031c02201c60047478a36140c700853712c6304a299c12119b6140c403429784460db4432874714e214ec4bb88530a061e4c6dd8d75061614ccb358111052d1d1e63185030e8d2196111853b10a2214c949973b055e1e4cb2f8e3f05d2044440989531602140cb358297814e0012102c3712b2621943b540d180f203443b580d100f25ccc4d888e881a304840688079149a251a068c20500f2048414b80d0840b288403c40d18a062c2c58780d11a4629c463240d181a20812587cb4514e22c3a585c1f70a06146c1b896ed17752bee9988b0e8a672d142998b0e845f09841174af3868209bcb624183830607ba553c09301b5286e2f18632938f0bd4b3d48f786ea4dca3b5c6530ede1daa474c52b0ca6551c33c84190bbe18ca3b5c0cd2ae11d3e3a7876a91cb069ca538d9290bb4a3c6fc86b52ada18dc949965f021e38fc05e8a1b1415048609090f0908b0bb48c548058a3a2144429885d2526201499893432d1e312232ed68f19a114d6330813f819a4c32090c1211e1601e432e8777027e14741b884ff108a5ccc6e4853517060d947068c88908b13fc6b28e0d10a626943c98e7d187904fe1b8813f2e660a3c6e4884525264a3c71f965f2ada37e437580bd021e18dc35a941f28a9211628e84ff0f22214473e8e0d17ce307209fc51d06e2211494996ed26620ca40fb8bb7027d211628e84ff0f22214473e8e0d134a30da32ec1210cba01e23bdc0cd0ca655c232ec51d134a1ddc27f865d03ee14dc4298ed5154d19761b89592852f0d44b3d80cd0ca60a5c12481db0cf1122e428885325261e4c9988b1c852f03343298e70847b18dc00f41218a3a2f6c785807906e213fc472865d024208f414b8e012daa14dc42988550f261d847358b1d15e62bec296839f05ea1d2453686b52a250a5e27f8c571cd65b5458c423d8a3a13fcb6a813f96361fdc64341218a3a13fc11e872906a24cd414b853710a621543c987611cd62ec45b1827705d20484245813f216a0294091953882430ba413b933506a207f40ff877b1bd2211409181210dce24a4013477b85d209dc1b88a7b0b821bfc38086b50d164c244de8f352cc206b4090877a852f2d943fb8d62847b147427f8b170a6e214c3c98e6b16ce2c2c3958e39072a23dc1a6827705d201f411e829705a5197628e807906e213fc1a781f711d22e0439485370cba2e0c75288bba2ca18940168edd1df6059406489c68cbb0dc429693270e92197445d4c578a3a1e443c9929310a64cc47068c84970301e447484ff2a5a2e0258bc51d1c0123a64fd88e91613033400a48e98a3a3afc7008c3c91cb14741b884ff044630ec428885325264a3cb7687932662597c6fc81f71cfa39ac08786b511ca26f458b88e908ba3bc458848e59612239422e8ef1160530ee28e8c3897b701e452684ff0a3a27cc5ed8c3910a2214c949879326622fbc58e4c3989fe14da5f7c9f117612f6e03c851d06e214c45ed9293251e5bb471f965f0dd637e405e810f047a1ad47838eca97b7147427f8bbb90a214da5dbc2f125e904361a5810c976339f47358b0c971f045c1b28f0e9707214442992930f264cc473e8bee96df3a4c0124acf8636564a553c85110a64a4c3c993311cfa2c345d58afa94cf5a7c1a58a1309fe147410296d51d0e214c58488c5162d2936296958894430334329959d1ce127ee1748ea493e70dc40fb9592848f07dc50b802d1ad600bc123423986c6065c11c46db8a5a0dcc3a486e10db6062a4ecc1171c2d24e629683730e921b8445dc6db13951b5630484dd09be0bdca7286a306a2272c6e486d506421c6456d85ab096d14d628e853508ba30e464480f92e8d14d628e8acf0a6a045c5f748919cd602acaf9484f86921c8c73580ab0f221e5c88087ef0f86534a04ec4bd01391dd607c810f2d9513661b786d909b118b635194e505ee0a540c585ed0daa1c6226cc2f11271115e0b7909285674b6c346409d8db2115a03cc09d176201e404e82b317765b5499a8b82856701e4878809d0c5a0db44038bb71b5614ec56796d50d6a214c0878b830f2626f4adb8b6e813b140c878809d0eee1474448862d00f2136476c8e0f017a043c1b782f10db222649b38d1f0a6a305a04ed0f100f218b4448884f0a3a5b5426c8ed9017a043c3ba82b308be22ec6338c65013a313245dc899266a347a159c89100f214c41598c6718ca3ccc74442b3a1e201e444888bb021e18b444c933519ba16fc29b88550ec2043c7008c17056626f245dcd25266a318a3bac51d0a6e214c76c84d9018202fc44a84e30f2601e44ec88bb12ee1dd245dc8952afa138c3c9810f112201e487888bb0dca26f44a9877493b3138c03c89fb0ee9213e69096d5266a3182316c07921e2570c4ec8bbb109e140c316484f8a36213c5dc49d9a1e2570c03c8891128f140c28e8e0f124327c47008c1691772254abe88c5182d224628190f11122140c510489186d6146c26c95090a6e02f431b8851126a11445d592e2909f29c45c189f11c022dba316c62d2daa2e0a316cbab13e21e4427ace7d16dd115e178844a80f301e427f8ed5114101e622b845d00f213d43168f0b17b5201e1b68eba8c5b13d403c90f10c5a570c7858be28c5b))) (q (ReplayFast.packedGroup 6 0x7cc4484805869e57323fbc5a90cf11b261cf83510c1656243648651138a137418080650bae19e2374c60b0c2e28121dcc3b9111626ba32ec11b0d8a4ac2210c8350841159e1aa86a305da09dc30b860b2c2a087c4dd44ff843e1c6214ad733134a1a8c17b88cf052a21f42f6871f098237acae5445d8f4a22acb214015824200521e3c2e9207d00568788015078e197403c845d0a6204641b98495229e37242614495869a04a43bf827705d25b1cb32445d878e197400a849509fe01e4ae18567123e0bdc374845d2455159e00a8495069a0dcc03c853109863d3c297856723521d2432d8655131618bc1948ef70b120ba41534495802a01e4ae188e90a5e555424a851d0fee2d5c5338b548ec703340d39594878f197400a80790ec613fc28c853710a620cc3c988511cd60f1c73e8b028ec714bc08389ad0ec6555428e88548ec714c440c467586c6284232ec8050ec643c403c81290cba00541b985311b92130c08c914e8cbb0054972801509fe01e4ae196d506e62e1c63a851d0cba1174706852f129a0e7c63b82f50cea2a7a3b1c80500f2201c27f87630a3214dc42987932daa56dc5f2476389fe310c3b18791252604da403c857100d215627f8c3910a2214c949879326622602403c80509fe01e400a88070a3214dc42a87890a665b54b6880f916d1201e61d88f12b8614c44298793130e11741b9894d100d23c6ae188e98a3a1972432c9fb02b1201687888050fc20052402c80510af54b400a4805802a01e44024819898643a21e3c46f1f8225c407d83c68e9f1d3c0444805900a13fc50e83070a6613fc28c853710a61e4c73e8fc116e1201661d84ff10a61e4c3b1851d100a15842aa85511395201627f95c3130e3abc73e8c2a8ec739f45fa467590aa1d8442b87630b8219d499f86fe802b048400a474796ae274c5a346e9adaa31d21e3c483061a0f1a212c6a32c29083e2128482821b097c1074015821a14c43a3801502b114d607d8cb4802b01e427f851d0a6a14dc42892930a620054374880508ba2e0c4d28807898649ca402ceb319111ba627f89210a69005627f851d0a6a14dc42987931cfa39ac44a86e9044653ec4028015143a0c1c7e08b4e802b13fc29b88512526206400a46e989fe147429a853710a61e4c3748a1d060e3f045e246e989fe14ca29ac51d09fe354470687f710a2214c5ac92930f2622549988e7d29f631ec6168d5506de27ec17482772e662f3c29a83691aea043c72682e10b6e1ba42aa869f1cf62b742fa94f68e8f043403c853102b213fc29c851b0e8e219428d84ff0a6e2144429973b055e1e4c5d5880690cb146c27f886508ba3834478885110a64a4c3c996f52cbe39f44bd486589fe21945e448c5aada09b4b3e48658a3614dc76c969910a6043c35a8793137a261a402cc3d13f62f8a3a3c4ff0a6e2144947836d2daa0c2cab68c75017a18dc22e88f10fee2e1c9c28b128cbb13fcb6a8c791d5e31d224acd4f14262d4a245d2a70d76311a22cc0cb011a036a086c07908b2122c102810d092a3734428885325261e4c2b28eec892b56b45918e6b0f26214c24a410d8c3e04346e6885110a62014157865c821b32fc65e810d25260abc9fc8c428917116429881590a3a13fc3a38dcd10a61e4c43288c50c3e2fbc24548c590a61e4c73584ff13e62ec45b388c50915219627f85388e8f01e428e84ff0e8e380440989fb18591d1e03c851d09fe1d1c1a8861f2cf656a4403c4ff1cfa39ac5aa8b052b620ba458947478a3a13fc4f9853710a61e4c73587b916ad14e61b68a1c88b323a403c8458892b2f9c655445989fe147424a84590a725ccc4324539973e14cc65f44598d8e1d1c27f880717ce14e46348459022e2dbc66f480790a2214c949879327f239ac30f8b128e8f14c4b998158892b147427f84950e8e201c490c5331cb9201e28e8c7b100e35523a3c4ff0e8e373442987931cfa28742998359173e37245be4747997e26c43a344958d8e248427f853710a24a4c998849518f1248627f853710a2214c5d5968f197923a603c84ff0a3a24844a3853710a22194ad895fb0a6223a45c349478a6a1b1cb6a8c769243147427f85311c0224844a389530a662e7a4a9c4ff13e214cc5be4947928e32fa490c51d12423804afd853102b2251e4f884c31832041c4e649218a6a1b1c2988bcb197627c44f1879111d32434ba748659cba14cc409d6d518f5201e998929302191d1e6aa8a1316b11b1e6e688512526159229acbe11aa614ce1b48a1c852f0d7c7724121867a140c28e835f0d8d034663385032da901e68788121052e01e43bb851d01a22f9c68640d18a3a214442992930f264cc4adb8c67182e5ccc178834d04ee37d4693407980f204841b88297019a140c06885330a6a117c4508793112a5a2431b92e9027e55c4597828f10961a3468545358a660db4281851b06e214e478c8dbb1b862144429863725262254124933115f6507c425828f18c914ce281851b05e25cec5dd40d1852e146c03c80d1024214cc4288be71a0d14ce1b892932dda4cc41948bb718c10a5e09082970a0601e4068851d2daa14cc3a3845f100e383c29a8c4c900f3afc49047478a065b5428e874718c114ce090850300f214cc9728e0e8a6727c429947479c0227c4609453390264cd460b429780f2048414b80d10242) (q (ReplayFast.packedGroup 6 0x5a4c969956881e7293c0ce81ff164a2d841a8821106520bdc5a48393162a4fe43cf879312e259ec5278b2507262c5408b86090a2a17345a18b4901f61a8c17b8b610a461c941a88af5273e18f40798a75051e233c190887d15b61fc489c847d22a50e4e17b836f04ee1092194c21116c2148c1b68a4f164a2d74b22836f04ee0ba497a88870652589c53a85c1169203ec70b83930dfd0ca61b78b5d04ee0ba497a88872bf62d4457a863d2ade4eac455810f0f4a26f471f86b5017a22644db8b348423293c0068b2483ff05645a283a506e237240ac83a5168a06742169715123e07fc1088c7f27f21e7c3d2879311561a346f38b0f1a8d084629195fb14e231cc066901f18d618dcb20868c83ff07fc9fc879f0f2629c47358d1883ff0dc41a88c5f18fe0d1c73580ab2bf61e443cb821118e65bb450587c304be07c419481ff07a2084c550816702da4e2a1d2cb45033a10b41d286090a2a1acc35c8413a7f2104c3cf46b397ae004468e43a5833a10b448f83a513f6148c63f8b892bf609540f9863d18e62c0435949fba7f21e944558a712ade2f4a48fc19d085a1afe6418117068e5d8c69c43a5874a29c435cca0518bd10b60ac89f1168910961a8828f0849104e3c982bf8d1a39ac6824211868e39ac448879103e25bb20face6b159106765278b45033a2c941b98b4901f607d458a8365022e08445a8852d0e921ad4a794211822e0d94a8841f5923e0ba499a84c316a2125408c9126833b067410881f50a5a1fb497282be874b104c68c42bf868e0afc0088a0508d62efa15fcc5f08d634120fac19d0fea06741088b4506e637241b9852f2aba1d2432a8ef70c5d06761088a4f033a2e5c0fa8a67194107d65278c4506ca39ac3c89293085a371c65b419d949e08446228b45033a06645268cc313f632da0ceca4f00223282070c505022e0d9470b8135033a134c3c287870d721afc94981f51066053424180bf018203841d2419d8a0a045c1b28e17026a134c3c287870f1e4a4c3f281f5106622340a682bd057e120cad780bf018209c40ce83a493f70dec6564211968a0844174839e8ec7006c0079162842308445278b4514ce29345cb8cb706d2371c3cf87930d1a32b2108ca4f1942293c4fd83471cd600443cb8b970f861d8c1088aae968b00340ac4b1d8232133258cc7930d1a34ca589c415203e13e423a86aa961f033480f86372ada34e2585c5232d992c0605e8afb8a56407c76286ac88631a7c2184a4d8a5a14543948415153e28ec06587db0af218445268a58953f14b428a8729082a50143568a3b15360f4c3ed8579116221bc23a92f31b71299e29789d7819a596a4e8c6110c4615623f3c45b1c7913563fe84d50fcd241625e890491ef21643a448e586ea239245cc5231159229e1bd8b488c93229c78d412d8c9204b437188b8916b032c01347f18a1a20cc107c20f0fe108466b4825f0e52043447b8210829f0cf41b08725029e1ffc4eb88b4939b0cf44e648b58a460cf42868361029e48dc26b8e4f0ffa02a406f9293000a054a3a6c63d04b64842259c8b50965195e1bb930926ce225c3a6464586f2191426e889b0e92195c4e84a5586961a5cb4992c92c2d24de0c389372c3d10b659289fb1cd600443cb8b971042198409f8c9308b65c7c2164a4d8caa18fc458886f086128460fc953a940b2c540088b88882700445e941f5882618e40fa860093f702ac592416388de12120b0c16102c61fba47bcbf703e20d5447b466f8c7a19ba405c355101527d6094911e928b2364229445d88ba3aca29ec53d1bc519ce0bf92b91b3219cc4a2490d86c21e443c9890d1b0527ce2ac8de293c71a7c0c549e18a263c124e6d44f2d25082e055820b1cd5271613b82ac93771cdc2c2862f0c0627824d7c4b92651262e06686ab2ae1261e3349278930347dc814897b884e481a4bbd1e123c6109c8134975a43e40ac213922a92c7160c1564953a9920ca473444718d2211c24a6c4bb0da239da4a3c6d107351e763ce94fa9033095cadc83248fef182c1a895890ca2271426e87f700c9133640c8e7c8053133495140158a0600a400a80792daa140c62e8c5b2d4603ec50e8853060e5a1a478c1070d9e423a324c60b1e0a154432448b98dba062a367c0f901f63032014c6cf0a6213d40ac8029123e01e429882e913e9192632488b889eb140c014801500f223c4b5188530f2614cc97284f491e314744784921ab8600a2478ce01181d1b3e878850300f2005436788f104ee0ba41a696a310a61e4c00a8df5143a0c1c7e08d0a91e3140c03c80150d9e5a8c42988950f2628741838e7d0e6a30521dcc65107711b3e689851d0d9d23a66fe8d028fe74d8c34640d1ae762eca014c50300f2005406887f32d46214c3c9928b005229523f9cd150a36340c0148be68d9f274c68140d18d9e005428188e90fe614e406847f3802a140c4f887f291d314e465447f3ad46214c3c988512526159473e8c168d9f01e428e80151a2a140c64f8079002a1fcc68886cf1a265cccb6a8c5c8d9f1b3c60789f1069a0bdc6e48c5d0642404c09b46cf86da56dc07c87912d962eac36747f386da56c47008db11aea31741c98c0e8847012cb004421884225c421384230fe510863c884210f29222e9728b9c90af4cb46fd889712e921561b98dc8903303e411f48078696) (ReplayFast.packedGroup 6 0x3b3401585df0e2d125e20a949907a218520e8c63d03a112561a4866e885b140c1b4851d1aea0c2c29b8063017e214c44a884b11e9104e54f8afa873f14acabc42b38c3a248209bc137073e2dcc09b82b316e213f429c96d516fa3ce45b442b3826e2de428e839f16e60acc5bd8501143a0c1c21642b3826e57ec5be84f50fea0aca1cfc1370a3a0e7c35c8b7a873f04dc27a82b30a2a22f45be836d0a060c42159c13702422daa09bc2b321e20054189885505ee1ee428e8be3073e4a4c09b8b8d06de125a159c2b321e10c46b4492a906150ace159850308262f8428e96d50a6e2e2c188885088270054281851d069a14c4b6a8537092a2e2c42988c317bd0ace20982b313e2140cb6a86d517190ace00a86290a3a0acc1b7827705d2140c29b885110a64bd43c98af90d1a2f12159c51d0a065b5429b86b305662e12209c0150a62125428e84130a6e214cb4786c88dab51d45c246c98a3a104c29b88530f265b545e18b8d1f820c1c50e8d751d2a2f3224ac5150c5222f424a84c3229e046408b8b8713a226f21cfc851073d104e28084128d7f13ac72646b993a62dc2359caf915ee56c457746a38aae408c46442d783d20b5cba8465d84b24822316c6a51161182629894b68acf122c4e444ed8f262254276854f9a861a345b344ed8a0636fa272cdfd1839133e12d825715cd115e8ed82292e9d10b64958b70882713f45e1439f97ce2f0a189c5150c11089e08b8783029a08a41139552857f194426742418a461c941b481f3068239ac3c89293251e1fbcb2f8e3f04da043c17086b50e8208b4120420ba2da4bd20a3c3410a1a082c18996fa821b0434812814684235ba438b412dacee3f92079c091011a009a070c0f30c52084407983570e52056407081f71d4a0dc445d40e181e6056422b8211025a038430f88cf0daa0bdc43e821d02523cc48909015222a39d420940e18422115c0ac82bf01e604b430f80e0857f03cc096862506ae0e7c1b989390c3e0afca2094790526130c216891b15c22b441bd8ad8885b130c48d8aa0825b0d5c0bf82f5071e5b7c191869f257213944e540e181c231fc0968c8281c303844fd842c81c3357c6ad8bd714a2347469c80fb01c1139606c94eb2a4511f62d7802a88af0844212c9f102b1104e68b8bb504b22b2215fc4e509da23dc51e4295821e1332108c0f302b2187c00641f5819a1aac124412d98fa2e24550863d04b217040e840f381e618740fa80f3042204b45a489f1162a03ec15f829516b90afe08b836506f6385c5a885230c922d82096c21103ea03cc592812d0d46159c412860b0c2e2c5419e8b61169257043c8883b051a2d44a7284810316174c7818719097a0be45248b35010e29d2096c2111692084407981f5164a04b41c88b60825b2d740968649162a229c5a8421183ea03cc1088159052b18b414a428d8a3e1972108c1f502b20afc3c889f10422217439c94c302523cc426186ed229908460fa815901e627c410886490d7d08460fa815913e204a479884c30422320c37696712299084607981f502b227c479887f7051a0afc1088363068e1e44bb192931b8e34a2180c36d0d7637da0bdc8a50f3e05ea146cbd317ae2e243248bc706f62efa00fc653003d09060f983411121030606080bf0a9d084e51d87da83eb084c0fa8b15022e2c1c48e8b48842703cc0ac861d03ea0904109828d0602104c61a4315a6c6597a180c0f303ea05641208213051a18742098d39022e2472146c10706a25bdc3bb9557022e04a4146834708ad0a3607c907d02de2b441468ad884270904079815903ea18741808413042630d2180c1070c3a1b2436d811702520d1c15f8457071209bc21280f903e60d8c7058314848303cc0ac861d03ea317c5f5824118d603f40838e6b01561e4494989db190615946398205252638fc05e852318d6317c5c48f0718a639141d190b1201a08a4b108ec7214d090630e8c5f1cd61e5441a8c7f17d60d04635824100d23be41808a490742314c04285ef27b2103a22bcc1b10123092212cbd3121e2efa120c0f9020e0d0463f8c6b0d265a4c120819d149243043ca8329010a13243ef85ef1d4e0a42109cd391abe320c07e811715e61e3409a41f581e60564b99861d03ea1ba41098b0716862d84286836d2d7228845a842138dd21874b998213182230d4735836d0f224a4c6e38a211849084e212816f06821874b9980f9057e1e5c3ca87c30fbe0a2c1898213015634640ce8d04884b1ba41a896c72e662b9407c836d2c72288456c41f581e605641a8861d2d8e555c0fa8b0715ea29d45a1850d01f239f448487910f2a2d443c4933516c2148c78384d1166907d61a896c70c3a07d45498b75182207cc1288347112107d6b9981f5020e10941288bd3033a2efa0fac3512d8e1874b998ae115122b240fa836901f21e443ca9639106a2b6499a8ae50a463c1c55e8ef915a1109607c845687270db4949928f1c7e597c05e810f2b3a4db4472402981f204d401484cc81e703cc1c98d5b16b6109463e93f916321e7a216ca711aad109621280f30726356c5278cc116b62c641cb442581e6293c0068cc0874b0464bb1439381e62d6c1a38d332ec6045c08c8c7d266a3512194ca9304de2a82147c0cd0a562c4a108cc6b068e5d8a0ffcbd71906065c572402980521e120cec6930202)))) (q (q (ReplayFast.packedGroup 6 0x2a5a09bc6cd1091048629384f881ef0b1c23d40798d0211ea00ac417042a048403c80152d4a146c4e9834b0a062c5c03c82230a2a314407b80f11ae21b2444984e31605005610a80150a0604da00ac503042a14e428d8015162e01e41118c2b0c522c1436a8be71831085658b830b0a3a22441858b17002a30f43148b0d068e140c3f780fb1845048658b82150a06005458b812106da14e41888bf4842b0c2c0908bfe826f0db41888014820307dc1ba89b9047607dc1ba89b91ca24b2a03cc079162e04da03cc0790202085400a851d13a6140429c83b3183214ac5218bba842b040403c851d13a60d2c280830b0e6a308a080c101072a01e410a80150a3a221c58b8c2b05ba30821cac50300f20e5420988a10f2639f47468c368827005403c84130a0626b42988e8d184d14c628183430fdd040603c85310616221c080453180f20e5418585310a66040661e81011a8514ce00a8413882602f44c44531861630b40808d3085bb2f9c29582dc88bf28bc258430ba1e20c2c5338014885b07dc1a7802d1a690c2e18587f500290c2e03c8b17026e140c1858777085a14cc28e89d3183110b62998c2a86170054ae1830b085a307c28e89d2885b51d44ab842c8617140c2988c370a660da4615830b017a041c6108ea101f63024264845e8e6b03e43f744ff85e613fa363c5ad05c51b064f3857d0cf104361a180ab021914de18c964e8327583c16b89410326146600792f08917122c66786c118950ace329801f019a576a10ac519042a140429b8853112a28741838734842b0acc443898d0232105c28181212daa14cc10a8bfd17da04dc05e83b88567263428c82b3082e1b1c448c9d318451b1e28085388567263420b889105661b1c61e4891931a105c09086c717fd221e30e801490cb57ec658485d922e2e7c1b18c4a8fcf4ce4b3747398f7a22d2351c1bb0d45159e39c85668a0b14143f3485186ea5612427c35f1c09122e246848a909b0ce4aa740838192020a11bc363046d20ee31095568fc30d7c3f0466f816619ba1cfc0cb073d20de28e8b0a902704dc5ba4079850a01e23dec0af14210b2e1658be88c4f1374313452f8a5e28e227ec5070f7910be2178744802f1cb400b4101868613f408087ef8a3a1fbc29b47f1ae76224a3f0c36d06d22e7a3dcd0f91d8a510a36ac8512526597c42987930a060d1c36a966b014e037c364d2930e4a0db40b086c88ddb07cc427411f997a047c62446e9882a551a364d65f000a38fa304cfd12d0a460a2a7ceed1951105e00a8531050a01e420b815906a607dc1b88ea5016e00b47244417882e005229dc1af05cd105e87887b9082e187429d87e10d9114ee20b861d050a01e429d82e90a3a140c29b885110a65cec3c9854e8a77105c30e86c8882f14c40ac828500f2269420b45158a020d2cb6c4417802a0a1403c853110ca14c40ac828500f2299c20b86ed0dd214c42618129229e0a1403c974f069a1b6c28a80cd2ae2197c29d881310f249f229dc1191385145614280790a2a1cdc311869f1315105e142807914ce0a1403c86db0a62105c26486090bf649f43f885510a0614ec409c1c5039e476ca168ff48fe30a1403c86db0a061fc429dc53b0cda204a3f8c1cb039e469ca598ff4882f0a143f8807883fb07f406284170162027a412c0d91191204e5748aa315cd1fde3ed80a48fe3033475041a99b82244c4978dc08107022c0d480828fdf5a1c42947ed87da0f8c93247cd8e1e0aaa3c6c78d1cfe536a3c6d20f1d3a3f0a3c1c0471c111d1ea5c8e812e82483a0c1c08f03051d0e95d8f1c8dff0364a8f85b7816a16da374c53109864a0236ac3470a0605122f4c5dd0bd200aa0d5c1ab0bba07b229dc53b10a61e4c28186d48db70d344e346d58daa03ec7218ad28dab05141a38a7914da56c453d466f83ee0d4cb0345b7809210f2276c5550aa21bca03cc079072a04da22bc72b0a5e50ca1f7c5f103dd0e56281853286270f8c9f142dd9486214203cc13721e201e416e82b32b860da428e85030a6e214c44a94fb1aea043c6aa96d51b62213463c42dd826e43c403c82dd062614741ca801508ae140c4f883ee88af140c1b4853106e6215418580bd1b6e0ba417a94410a5e1ab49e38456862718a400a42dd826e43c403c851d002a0b741898746872b25cc6a743138a06147429b88530f26225427189c085bb140c28a82dd16a63a343a18b5885bb1454189850306d214741a383950a6e5b544288c7506de09dc174874325ea0b721cac3130a2a140c3a1839505d20fbe7468812872b0d1c28183691d1a0b76281851d0a6e35d4b6a8853021e31ec3c9836f04ee0b744de81450b6e50941f74079a1e20e5409b836909da01e430e85030a56147418585371aea02f4428810f14861884337851d0a0614dc42987932daa1b52337c2f70cdd1b562a7834d13a654bc4be8c7089db01e429693270c32242a1cac137072a01e4295851d131202f4209901f0d5a140c31b83d10a6e38844298c2909d90e563dc80790a561fb4281877706d214c41858d75017a043c80f8ea1072a1324364901b14ad1b2628e85030a6e214c3c996d518de1a3458d466fa9ca14ac80f86ad0cde15b222fc45f21b91ae632786788d67284c590466f8bbe3c4c2508a62846f07cc128823684731f3411c44f5a9ca1b4441b858b0c86) (q (ReplayFast.packedGroup 6 0xfc600a89d4876f005466b4395802a33d2135c0151809080600a8ba682ef148c43a4135826a072c0e68d7c826b36540e48ec88203433486f83dd21ad02d608389eb098902c630d802d020102a600a8cc50152080465e8cb3016a142407d8501193212ec66680b1199216fc09a8cd114e231240bb87850f22134473e8ab317fa0bacb7882771cf62e743e495ed0c7a4e7c9414177802a04d46688cc50152080465e84bb199a02c46648a711892148c05a928f055e37845ce40b5802a140464c8cc50152080465e84bb199a02c466485bf026a33446598b2b0a4629c407d868d18921e443ca928f0f121d846f084d113ca14545ce40b1826a33441b680b1156632cc2808c990a1203ec09a8cd10a46276462480b502ee1e4473e868d17fa2cac13b82eb0c4239ec653868b1d3105de00a8cc5016a02a41008cbd1966140464c80fb026a334425d8ccd0a4a4a4c9478e3f017a05dcaee8e990742329c288839f082a4bec35687db07a2186408f8a3a82ef1a2c515956d04ee0bac31b8e7b1d3e407c33c8419143502d6659850901f604d4668883110724a4c3cd8e3f028602f405080db011e05da058c015198a02a41008cbd1966140464c80fb026a334425d8ccd010e13445248785298a4a4c3108ca70746148cb2f80b1021e02d209ac88b002a33141008cbd196603ec28493351892045c2668533026a5d8c5fe86b50f0a1e1c18494c5292e1f943c983230cea25c455980a1257105de00a8cc5040232f428089b502ed080608c85210a023264100879f0f4220cc3c4883f04d632cc237850901f6120c1ef813284d712442378cb28403159437e84e2815302a41008cb2815302a408c8cbc840300546628527015232f407d8201072a4f5c1358e29082a10846534395802a02a4662850101f608042938cbd072a395c72c908b1cb610846538511082a289c27c80e70fb50e5600a80fb198a149c65e9397024e38ac7138e2901d61084a1b8ca684d74f5c065908b00fe113a100d1430a3643720bbcca70a020edc1008c9919660e8c0bb8b2b015640ba100ccb30a0232641d18cc908b6492a0bbc501194e0edc00a8cc5015212ec2808c9919660e8c07d82010f7a05da100c107145a18d48694177802a331425d8ccd193202c49d38cd10a460db44ec8c49145e09dc05a8ab325720bac19182e0816b021c2e2813b0f0a1e2c949881d02a60fc405e83bf146902c630d860f10de3344291836d13b2312436f86e7048902a600a8cc50a4a140464c8395196603ec05880b5194e0e8c81690cf015602a40838b2b02ee4cdcb049135095e12c408b85b518921b7c921824508b633220bbc2850a0232646598ca7074601140288fd5230e021c0bb87ad0fa647cc135845b133102d600a80b1198a0e5497d40b1996603ec2808c990a120e5405080d912e21e443ca8789106a10ac05a80b1040211b4b04848321ba0fa47c24201802a33142928e1119a2117c1008c4888bf1b9422f442b996602844b88795106a1e4494980fb0a12329c21583a308b6433c2418cc927ba012c23684d3020a4cc40108c491bda02ea1caccb3002a33142928501193203eca358395007a14e42b58e2721ba403c84d90b304123914a8e84330f5e2cac2db84750c2a125c7c283d10b4e1fb22b5c75500a626d229cc0d9290e013c21a9419147616049b890e521ba0fb47c245318dc24c6a280c015198a14c425c85251bb6140400a8cb301f614c466284b921d114ce07d836929e5140600a8cc50a6212e428083cb1ce6595423b80d726e21022280c015020e331429884b90a024f7499b943f0122014420786310afa0d4ca644531996632f428ec11901f658e41839762884303ec284846f0a42108228dd3d7272d14565fe88b31565140600a8cc50a4e14042709547173a32cc26f854106d203ecb1c8cbd1bae0f2c739949b275202f43e2810f0c6e1ad40a68cd10a071e9429196128a0300546629427132212e46598ccd197a0dec1808c4927fe3342271c88b19a10e5600a8cc50a220f6472242d98afa4aaa14bc5130a85047e396872f0055046e2f585e50bb217c425f8d89072a06cca13856b1bba137c1ac837312aa140414b811b05b2138c08f8c49032e04a488644e3825229846208c43074b03ec08c970685b3046c14b85f10bca17ac25f942709be14046ee8d890bb20e540d9825709be25542f2856b06b213ec1d282d918f2105e19e8ee085b30cfc1bf87ff112a0b621d2c2571e910b66b6b969d2731046e14b85f10bca17ac25f942709be14042b583731bba36242ec8395036614a408d84171531046e4aa85e50ad60dcc2f8812905b2046c55642d9822e0b64884865515361d1489580bd0d6a08ac3db411b8236449a14bc5f10bca17ac25f942709be14044aa856b06e637741ca8d89074a2a3453f8a7d150e148414b43a592aa04a42ec85f10366138c1d245018ad60c84801871107361a2445843a5971a2dfc5c28b87067e0e92271c2d91536035c08b8441a21244540e18f8e85b3179416c922e852f0cfc14b43b3867a51921cac3950765105e54e8aa529f64b24ae044138a2620521d9c379292d0e564e79580862301d41eb430b8882514a16ec58303c617da0dbc0350ae606da163c75d105d08ee2d38850825b04b411d926f07d2493211dc3ed2821085610a8ad50d222a4210ac68f0d26) (ReplayFast.packedGroup 6 0x143c0b58899163a20720b5c16b0fde205408c80ab202905ae07c8e7d02de5a0c3c8830f2526054a058c37102121b8c36e872b058a02c4328838d147a1b02058c0e102120b3c05886d3035a27c416780e10d9a05ac81181a90bf6101475842d584be207439692c10d22170437c41ad85de0dc40d6838e848f143c4e141ad863623aa014c0e1035a1a3c4f887ad02121ad4b1384af0dca221c08c8028835b03844f88109048e06b405883310e6902c60848371069e07dc6e592cb01aa16bc6b5842d01624aaa0d6c02f035a1d4c1988735069e07dc16a43318376080caab424793e203843d680f90212091c16783310e6a05bc444433182120b3c1a781f7044200b416a80d906623ada123c0e1048e1cd41a788c783ee23fa123c9f101c21eb412388cd1241091e4f880e10f5a05bc123855714d2035c33b8248848f27c407087ad05e2091c48f467192de259c0e1896a8213055c4f8800d02ae19c417888c705de27c408480e10f5a038448f868f0e6a091e0ce88a682130e341b881f712e604241234a938a2603824dcc087040d25ce0d7837503ee0d3c01689b9048905ae3a394bf021705ac7d481bd0215252e4f8800c918f1cc433882f113e2041c31a815711aa231c3fa80f921d9231e17889f10e62235431a810701f643b23f8c731042a2b4c34b8a948ce327c40ab80e10ce21eb43f894390f1519c654c815701c22a4c4f894ef0ce11fc63f894fa8ce3231c1ba8671124225cc28796952df61e44136830f25260b846e3810f1116597c4a584d28ce303e446386712d2a1e443cd889f10965cec0d0842a8ce31a3c39a825f0ce25bba54ec4af15375a7c24b4a9986ea2b3c1c74a9393e2194c5494a97944a59bc0934a9382ae0032090c511082a0482366c68f0d9a5d8436f4a91872e1e4c546c68d114d2a26b4988a6950f3c94646429da25e489490f902b23063f44035829c94fb03e41944a7b85ea0a9250cc7d714322b2c7ed4a7998aa3254671835b076529de0f581ef059e29da53aca7514f249d41ed925494f30f841ee924894eb498491f83e724d129b690b922107be3f22503d2292252488c90d91bf22fe0f6c50380f494c751d43fa4a6181f61fd2392c7250e4612ba0b5c16b236d208e311882294af1e4c6f8872e92a70d4c4a94a5186a606144a9c953044128de1758a36916714e4a3a88b293cf37c43cd889f069651d4ab28ca4806f0d2c4f38036949b32743908bf31be632aa51cc52709760a5a0e8c1d11969053e42f814e945b0d741d948fd8c7a55bc9d5964911fa229201bc5230e4a00da515c7d30bf5289e3dd8cb084f745447fd812f21d5071e1a9827b0d3a0a9a0dfc1c7239a06fc8ca41c7839a071c8b04a1d87c23fba500c1491401286e8ce95452e7a3ec22acc55905bd2846915923307da3f42503cdef0f5124c61bb855905ce24c24e2c353138928163bf93be93f732944408d08879f0f4c1e784c493ef12841f98e0693cf148ca0649e5a28a44fc1ed913693b73dfc7c183e71f0d2766a3a80a893ab514c3f5487b854a21ec181472186d22e4a20ec9511a5502be30494831445027e0fc80af013e10746ef45338a661c840ab8ca28e431c8469083611e511c8668389d5266a1c8463049d592a2343a26bc0e1124100a601484cb09990cd656f89ca85370cfc14d84d7066a1ffa4e9c5131c2515fe25d94e5128e1b4438e871b0afe22c22b3c25904aa1b32245c567091632fa4e8cdfd1179273e0c294c89393038439a49c7967a159459949c386da5ae226ac4b902ed0a1e08b838709aa0a1a07ec0fd03491b26396816f0f6d03c62c282a6814f212c6b38a3f1126029c07886c893831a345bb8790931b1544b1d47d7810a2adc50c47d18fa2388a19ac4cb2a010a2e13780f9051505861a983350fae27dc05986e6806f0d2ca7d8a3f1ace224c01b929302c2054477a815293171f249dd47d38bea4d1ca9346e786324f3a29dc4e30746229a272c3750dce14ea194c32917f20d7c272432982ae1f4a00ac015065107fe00a81fe81c3005407048d5802a235248ac0151229262600a8a0692fb00546d3456f802a15ba1e0c015078125ce00a970092af0054798400d802a00324aac0151af11e0600a8780927300546394903802a240a497c01515e924ae00a8bd488c700542314921802a356248fc0151ab9247600a8d1a922f005468c4469802a11a2489c0151711242e00a8bea91ef005462f48f5802a314a472c01518fd233e00a8c809187005464148bd802a338245dc01518d522d600a8cac916700545df48a7802a34da450c0151a71226600a8b5091230054675488b802a3512443c0151a9121d600a8d4a90a700546494851802a3302424c0151985207600a8b06902b005460847f5802a306a3f7c01518491f9600a8bf68fa7005461747b7802a30c23d6c01518651e2e00a8c348ebb005458a4735802a2d7a397c01516911cb600a8b5c8dc3005456c46df802a2a4a36ac01515111b3600a8a748d270054550468f802a2b8a33ac01515c9195600a8ad08bcb005455e45d9802a2b82233c01508cd118600a84608b8b00545e345b7802a2f4229cc01517a514ce00a8d168a3700546994515802a31f2280c0151aad138e00a8cf689a700546ad44d1802a3472257c0151ac1125e00a8d5e88bf00545eb442b802a2d82210c01519f1))) (q (ReplayFast.packedGroup 6 0x38402f84e2854b57ec648424f95be208a0d7c395035e055c64b41af910233920cac2490cf206bc8c7410d821a055c647410d8a1204340ca81571722242451c8c90832b550c0ca410daa8604340cac15717e1043628485132d261e443ca9293106a0434a8b86250826580c0ab86450d16326c0ca971d1c7e597c1c68c91017a043c36b81af097612cc127410d82ae01f464a8c8d163e043455492e519361594b2f93f91922043c1ce838c85173004b498cd284ff2cdc59c807d167504c607d81311f8109be678826f12a2326a137c1570841017e19f836100bd089eb4787fe8317137cb7540fd93b603f486683ed21a103f61f583e921bd01f6398866500fa056c289942701fa062c38a867883171cc4332807d02b6144c07e818b0e6e1c3c33c41b3aa86041a0c5c0fd0cf21cc4332807d02b6550c083835106360cdc18b84bf147204a430f80fd0bbe174c2f694bf0c3a0ed478081b303165884113897704de09fc2e3900b084e42ea13fc27f17ba046408b80870516310a113c1ad222a43d484182272211062e398866500fa056c38483190e1e174c0c5868909ce13bc07e8a39124a113213fd0f5037a4422137d0bf233a46ec113c1bd0b8d01f630b860b043e03842898205044e174c387871503161cdc13f831705be0b8403e8a96844f03f433c410184de0402102ce2f01c1072e6d982e305be01fc074812681fb03f407041b781f2298207ec513284e19dc25f8a390c3e550c28982270c3a057c39b8107066e06dcaab82050396230415280fd021e143411f8144854b12fc30f95430cca03f428681450f221e549498789054a421c846907d1cf204ca152cbdd0ece04644e38c91109e2aea102d48d00ea588453741cb836e12fc30e8e451472211c50281b7097e187472295430c3e555c4938107147208140e5826f023226b20e5c20513f227fc3868a750202171c4d681cb091e497a0dbc653036d09be13790d907b64342137c3e10549081610283c6836f089c30b860b09fe12fc30e8e452a86041c51c861f04de0fd442388c117ba06dca4e85b325e2588406d41b7908e06ec0f582d72ea21c34095842d21024224842908d036e41fa216cf811ef63df44308f8887eb3854a4681eb001e5d42137c2270c2e182c27f85130e6e0cdc30e954302be28e430f8637010a152416b88db04de0a2c5248c408517292462d8b1114522e12137c26f051629246068b0314522dc2145cbf510122fca137c26f14920a2c65a938119550a2e52480f902761e1c3c487930fba20040a088b705160e1c1048b3e878f451489983dd22790a961f390ca81fb32346698c0101fa3352113c69b0d4215b20dccd89071a0d7411185291bba0cf473083c704a6096c12b8cfb157e2cdc3918117044e09b4137832905f205fc1a992ad054a53240778ce3016651cc1d29609010a33b40dc9522878f3774730835d0766339c50f8cd287731a2c0ca97310a1a334a1c6c38d187e0d7c6fe8c4e871b055c47a4331987e29c464b4325992e323ca3a8c98859b14b4166837305ea21dc2989490861b47b4915866d24650c2613b836f0d7d0b6e1a683c6857b19944d8815a8573143c24a88fc841f143441987931f8203ec237830d041d05860168160828f24ac39a891d0d1e09440b78146832b5bfc5a0415b82a6056407088cf02b61eb4137811706ca570c25793f912921e8448f87e90572065415e94450d1d0af617d85ed03d205b407f415b81c2233c15e868f02b60c94070811706ca148c9fc87a511560c2435a86bd0d8a247c44382f707ea0b6a184c7410c6e19e20adc0e106120bdc0ad8325ab8612ba0adc0e102b50c3e23588a68613038446782bd0d1e0d3408b967b2b9a24ac25793f90f421fa419286bd123e17ac16d42bd869a0384467811706ca0bd470d838f095e0c8c9fc879f0f421e4c3f4830f123e1af407088cf057a0c247e088a6861f03842f6830f0e6a3a8c06c92b8861f038454642db9372138a0b5c4af02b7233c538891e82a7056426b81530a2a10b41b2834b02b61e7c9fc8dc709a61ddc445415bad1a135a0a9c15b0652054c1c6885082a705ac2698523005216dc1b4815b09ae0ca43ba815282d7135c0ad850f005216dc19483b90a021ddc484888a82b705640ad834d02120384b6382db10ae14020adc4d311da135a0a9c4d70e4603841878329068a056c1b7810905b616dc280969506d225943c884d302d64a4c94785230db2054c46282e082b7135c194815b10a10c3e28b84d706620c3c28043318a2e214419884d709a60bb4194895b0a350cc619888510a2f0bc4216c5010773038416d438d89ae056e0ad851a8663135c19f8f5d266a222a187c85106be1d5c28d42db924251d428d42d583ca17ea162ceb90fda28747ef42bf83de54a40f34215842a1fc45754247a1aa438c1f390ea840b27941f383e1226106b608b811918b904260ab8028816315544c94029929608144f881ad0f6e00a44f881090d6a02c43c58df9114a2254a7087f4835b02c40148a9b02121ad46fc88a50f265a54014416b89a60ca4123888a816306b401480e102121ad44f886d30dca02c44bc816b0d9a143c15f82d523d90afe1948b1d111505ae0588371071e0cdc4bc81090dca1b8c36e81ad005227c415f8651264e0ee416d81690a2e02f406a850f02d61b7c58e86e082d7) (q (ReplayFast.packedGroup 6 0xab20d2c029033604341924195833600a405f8c9b032a043464c94fb1426224c58f92932a5a1bf45c841958052066c0ca8c8c8147028c3a74195833600a40868c990696323c7e08791252600a40cd8853017e326c29486fd13ae2e42086c195033600a44298c8f03722fc40d2810d035d06e60cd8029032a323442980bf1936274c34f880b2a860de41bb81af17220e341bd8c910c9232540088335163d06960cd8029017e326c4878163071a4cd46484195833600a442980bf1936002c289852908ae10540cc846d035e323c2428bf113a6188c31f839b053218443b840bf833600a405f838d06ce065464886c51bee323a0cac1a5032a06ba0d2c0290336323c29180bf071a06944d18c98834b00a40cd8a3910a506560cd8029017e1bd419840bf833600a40d28325034a06bc014819b054a066c0148853191e02fc31489c1163d02fe014819b10a6323c0d281af132a32340dc861f163e0d1c34687910f2a4a4c41a965f1c7e018c08880bd032a2e4405f820117e206740348a49074e1d3a100c6a713a50656014819b252638fc05e88530c3e2c7c0d281af0a460e4c5548195033a193432389e117e106e60cd8029191a214c29281b9191e03ec2848513034a32541008b1f068e1a3400887d90f222e4435a928f14160dd4066956d094626ec31b96bb06320d544f74201833600a44298c8f01f614241b6852316120d5c5c895151bc218f431286130d162294b24953f106602f452389712bba1a7c0b384270c1a16cc77441b9833600a414b8852834b00a40cd8853034a3264aa18a470f224a4cb2f810f0aca324436c84bb1ced0696014819b06da148c42981a519221b6425d8e77021e268464741a5833600a41d28c8e8053055c01481b90f3e08044f8838d27f20692100c26b01f228fc07084e2837300a43c9820104d603e4b4a969b09c614340dc4201805219941a689f102b6080478481ae840300a44f8838d14e20692014c029071a0d9408b80e109c6054c1f8821108420ae45388523040206bc78783711b9209aa108c029071a0d9407084e306e608441268891074a22f2108c37301c2138c0d7969f04d60d341c78029071a045c07084e3035e5a7c13582272762084417a82cd277e17942fd8746844f44bc17a83c10bf64542108c129098e453a014c0e109c6143c0a983f1005208041b482b908424cd444896b91b8e266c13541b98c3a0eda0d2d5c30841066e113837d049e066c1af8a86833706e4108862903360e741af81a515e22db45d18261139906961af819b04b606941d98c02834b066c12d835f06b60a1c1d981a5071a4cd466f424f844e03ec66988c103730d6c108831b1bba550c4e9869f0371089e19e819b073a089c0038af106be096c1c287ff0f2622dc07d8b30844f08441ab841f06360d6c4b083231bfe5454345811d071a14340cd82270ffe1e4c3ee92cf014208840b6884d049e096c4bd91f6849f084418d83572a2a066c332839d16da550c0bf829f035e17eca108a80844f08441ad831b023a17fc1c64211867a08441ae819b04b60e143ff87932d1e3f046734211873a1c145d641b9849e13120cdc22704220e7418d819b04a62ea40dc8211044e066c1298ce3063636241c6833d1011094e1ce831b1b124a8419e959107663b8466f419b84220e740cd8252844f08441ce819b044e094e5d78a2d19d1089e113821106360d7c6ee84c5266a0cf41c6837f0ffe1e4c1298649085a39ac30e828a84a70df453c422784a64ad4108835f044e0ecc67342278422089c1c24253835e08441ce819b04a609bc5d78d0119d20d7427e426f84fe27b46734253835e08441ce8ba919f60d7427e8ce284230e741dc8211035e09bc5d48cfb06ba094c12b833f166e0d4455f426f84de0e745d681af06be1d5c5d1427f873a0c6c037853d254109be137835d04a6095c0378b3b15821ae418d860f0a7a0e349d386b50bc6175c015886f0d0e19fc6778eb32e861e84604878906a605fca0a8f5484df06bc1ce819b175e34041ae825304ae0cfc59e8ac308e20f1c605421187720e740cd831b07ea09fc1378baf1a02149425d825304ae0cfc6ed8ce9167a2b0c19b95c10bda1e6c39f889f042109fe18d83f507720e746c4833d071a09fc5d68ba31baa20245b684b3174909fe18d8d89071a0fd419e86f504a6241c13f8b311baa202457f8b33096712ec27a43f5877233ec19f8ce30636066c67e8d89071a0e745d48809037333b425d81b887730e740cd831b07ea01f4aa18ba919fa0ca41298d89166e18a41c683b92a2d0fd61ce819b06360fd430f84b3071a134c59e8253175d134e6ee9335098912ce1ce842d0676094c2358ba2885b187c19e846b16610fd61ce819b06362ea467e8253166e04741c6811712be338a1a8c351078f0abc70c838c873b4b941ad43958f261ffc9a1435b83360d7c790435199f611c460343378a0e142c66942af85d624f20cdc33706a20d6c0cd814f165d066e19e819b252a0e320cdc19b067a0d8415788ee83370cdc19e852303360d6c0a78ba086b71e9c18d4351866e0d84003837d150e0c6c1c08337866e0d4430f836106fa0e445988e030c3a2a1a1a8c05f06c237f4673433786c23c7a18dc0e109c60cfc19b88bd06a20c6c21080e109c6294c1af8757035d0d461c6835b13a10cde7ae88908637) (ReplayFast.packedGroup 6 0x35c39c802d066a2a4c3948279021a111c23b8479052a0f344e5429580521314096427981ae0cd407082790b560a544d78280852b0d5c54980e1040a1cdc345852704f216a414a87450b5a156c2ae85bd028618a406b80cd02ae187c26285e9059a0b14169829f082e133c54542d3956a2ac2166c10b132e3ab2162cac7155a053c56e42c3997e2ffc65487e11be50a0650c802884f315f42de8143052a038406b8739019a0cd4293861f1526272c2f9856308f20a044d78f05085e041c076810f06ae2a4c39b868b01c2055c3148279149a0a7c6a0874d17810a7e748934284f3142413c895f099a2fd41808bfe84f31424bb184cd067a2fea0a1c0e101ae032c19a85270c3e09e40a1429581ae1ce4016833501c2149c54987290892110c08684f90b4e11e44e54279aa8628e414b84bf020e29f407e414381c2035c39c80bd002e00b419a852702ae2a4c1ab87290a861cdc30982c3047e26bc1858143021a3c1413c82a10b520b14abd423f8c52038430f853302ae0d5c2868295099a0ca414f82210646202c16480fb047e06ca164ccaf1a5634fc3b28d3a852b038430f8291022e046463a811d052a354494984da858718a430f8533002e0cd44ba4295823238fc6a84291823232e210cc0e102ae18a430f82190f2606cc07d821d883a32ba10cc61f0f3e1ffc9a18e83197107ae3f09638836714cc28688b7028a069665c83072c71033e94d801c810724fc7734017802e1894309833501c2149c54983570e6e036406a8107266e3c1434f835d036618341e888590599005e10e80cf04320cd406c80d5002e020a0b2c5a7123105861618028802f006c070835715261cdc2938543002e0584aa1870f0e2612ec25f810d03de03f470a88c90b8d058631280e102ae0d5cad58161098a0cdcb2e416184f215744f5860d2ece21ea00bc0e106ae2a4c39b85270a8600b431286130c3e272c78284130d021a0c00b80ed02c212e41bc84a302190586340868301da00b4070861f06ae1ca42628129066e047458482d305924f4c0f588c90b8e0cbc82090c3217642bc74590be81072a4c07080d501b20d5c39b85270a8618943de861f02ca0a440b08413010505861ea835108a1020e309835715261cdc0b080e10a4e150c31281570c3e0f3cad58451021a17d4041939f023a0bfc09488f881073cac094808282c303842938a930a86550c78284c5079e0d6a0a1c029098a02d418582ff0349033e0b080a1066a03842938a9306ae0a540b285430e6e036406784130e1e0f5408640cf81c21ef419a86250e72149c549854306ae1cdc30981431e0a1a7c1e780cf08a204344588e6c85230cc41e983790219050e070861f06520d5c54987370d16149c2a180590c5214cc31282030a1a03e41a18e7d0f2a1e243ef83cf2b56113c0868edb0bea10440dd813b05223bcc0a1429582c20cd414a40fd805203f44518eda86cb183422893b514650a560168219043a189430980e10a4e187c54983570a861cdc06c80d5052a00a41b28379021a03f41e88f0514f90de66b695ec86cb006c30f8365114657b41b3c5a708a10d96014801b0c3e043407e948d21f20d9413c8a7c86cb187c1ab80ed120204a4164903f14f90a5607085271526150c1ab87370c52187c2998613135e26442868337021a0f344e58f050d021a0c194829501d90cde312861301c2187c1fc87d3288611442f4868301da04a408e8b091cd90586309833501c22a4c0b080d901aa0cdc0838f0506bb0f341add52706a3169c08643378a4e06ce2a181b3098905860778219066a038429387bd15261ca4083810527ae058451d835908220384314861f0a6602840ab8351066e0e8c06c89af00510d4649f8cae866f18a430f85330142050a19ac6290c4a0ef20a1c50d0912050a197d1bf238219a48d742ad81c2149c3148013001e049c9d882ad023a2c24722804909720654a078e6d08990ab607087bd0026003c19282ad0c3e2a4c37a83572762047458487370c4a1abcad593d30be6114406b810c864b0cc409342ad86ae02cc0c2822106461894373861f021e1bd40148325010a1e0c34581390f1e22349a480e10c3e0d5c059818504420c8c007801302ae049c405810f065e0ab2192c029108e0c942f9433181e626ba197c3570166061411083230862272c30f810f0dea0c940428206864b00a442393b10bf616b41759308863718a472280e102ae149416282cd946a12dc23b8738858b10c44e580290c3e2864087808515be081c156cccb12be34fa152c2a5055a32149fc8d62855b0ab4692885f19490ab622d8ee8854b2f645e0850517710a2e2c39350850f0da4787427f93461952000c46112fa20a4000832e84df5a7c495426b8a1e143430f891c84a7298c3db424f81f203ec5814227a17a41042b790c2842b0d7c14141ab812606aa108c5270dd1080631a85c7042a431a0d7c619035e05a20dccfc7224604bc85e41af823e5ca20d2ca6d2b463f141f1921483370bb439e82aa810f021c0144195881a0b14014410d8816211c01440bf874600a203bc5230c7a55bc1cc825511521f2c4ac4029833600a442980bf1936065464881a5049a0c5c190958f172236242c586d10976323c0868c9906963f043cd889f0c9e39844a68c951bb2323452f807714aa0044b0b812517e22c7c345966f14b6))))) (q (q (q (ReplayFast.packedGroup 6 0x9e017858f00aa38d404d946b03a621f4079843707e612d40408447018e009c073806881e721f401780551c6a047421b80f2823b01540408f168203129c25487ae81e703ac22340c38a820c2a059c10d089219e2047c30b07ad01b603695f88117023c04580268037004c00d809480d3261489340578b7216b408640519f9e44ac09790c4808b04b42078028802f2a4c07083570a4e005c0228181011e150c02884130852176c0f7405180d21ca45498017002602cc00780a50196011404780db01c2149c0c0854300a21a2c1ab8221064625843128a170c2618a40ab861f01e612e402b83a1018604e407d8487129e20e2061ccb101f6030a034c7291526005c00980b3001e02940658045011e036c07085270302150c02880bd0c4a184c314861f0dea03cc25c805707fe07bc11f80e106ae005c0598045030208841918961142e187c30985271526032c2a18629011e189437a80f30e52004c00780a501b6014402b83ff03de29dc02983a109721dfc345815700d2040424582eb1dce293416184870d7620cca5a817b1729040680090ef025e456202bc057021a041c2ee816681e7391415f940300ad01a63948a93002e004c059800f014a032c022808f01b6038429381810a8601441ab82210646258450b86130c520d7c03484b90052391450c40698dea023c3bf84c500d203cc0b385dd2ece060c15094b504f619b44c340f3820e52d412d8b730eca2df2034c77f050a0ce4b5381070ffe015ca5a88330742096c0348f5d1779032e1ab80af95261cda03cd117228619ac8a54051888e0c2c03c404581c203cc08380450542274a022c0e1002e02cc079861f02ae032c37a8051020e014c02286130dce003c00987bd125204c41e68325245602bc14e40f381c2005c30f815701961bd402880f300920404182811c828729f477382630b8d0476864918323da3f440e485c68203005c05980f30092036c05e80e10c3e055c31480cb0dea01441ab8221001e0294009852715261ca44c18e450d3e150c1ff84b90efe086423d94b504f613e43368669088649e2079c0e106ae005c059861f02ae032c37a805104420c8c4b086250c261b9c08e800f014a149c5498057012204c418283030f06059c2a180d7098a1ee416583d11d360ab417340518f7a061402380510312015418280f3028600a42fd812c81e7003c00988f91fa20c943bf84a30fae00a2065c357002e047431480e10166149c0ab861f152603cc0808185008e01540bc82970852032c4ba86ce82f30c140bc80290bf628420bcc9af183e32c44bf8d2c82030d5c00b811d01e618a407080b302ae187c110832312c2040409c4143881e4d2c2fa4131805217ec09841399a763504658814f13f504c6915921f07ce48ca080c357002e040408ec0b30cde07dcb578a8e81e7038400b852715260d5c079804700a2047451c829708521dfc47c411d802e03cc028862910fa061407080b302ae27ec18280fb217642fc213900a82030d5c00b80b304420c8c37380e1001e149c54995432a2e28e414b842901961c3c3bf84eb0aae171a079c0e106ae005c059822106462584314852702ae187c54980fb1102032c4fd8cc715622e6c66780c30fc2135429183ad01db116c01440cbaa860a5c2149388818707ac65d401781c238bc00b80cb01b6040404987bd01e603840ab861f15260d5c25f84b907f61cdca2184510c26216406189cb1e0a1a0c083918d060a03b4110812903ee0474ac6946081870d5c54980e1002e032c39b810101b60fec2289443080a12e425f80930f7a03cc0468629010a055c30f95ab0b66196c52e8131280e4c8407680c3021e04e43c2878725261e4c0a182c901f606ca0a1c93b058a5794169413186ae2a4c070801701961cdc08084bf2b560a1406d83fb08a2196c2d985910a4e113c20888590c6e101425c80930c52021419a81570c3e080c09880ef05464cdc1108557018607c40ae8a07027615d43c2878702f218043c987a90ea206cc16281430d6e48e2098c0e10c3e055c00b80cb01b6040425f84b9080a0fec228865b02620b2407d8227217d04c63de80170196036c080808d06ae2a4c0708737097e56ac52e83fb288603cc076810f0c52055c19a809309721014228865f0cb6021412382c505a60cf420b813104b62a12123d421028725d44fd4101802e032c06d80e10a4e187c5498357020215f42a1873706f257b4a558366820303842938297048e2a4c00b80cb0c4a00a406d802d066a1ef4314861f0e521314acc8101020e09e408381428203040400b802d15261ca406580e1048e1314acc84ef08220d5c39b868b0c4a184c014862901b6021429381570f7a187c782869f07a22b7c30686ab10b20b0425b810f145e04e43c287870f1e4a4c40f888d26920a92080c017005a2a4c39480cb048e1314acc83570c4a184c39b80db066a1ef430f81011e0a1a7c1e8860d10b20c6a080c029020e29f4080827980ea10fc1b28026848f038400b80cb005218a406d83350c3e104caa18591020e050c03a85b9012a06ec13c8a7d048d09e613c845b0d9e091a13cd03720ea475c8d19206828704043678a7d08b615a2065c02d066a0384293862915260d5c39480cb0e72035c0a182792a86545c51c8297097e10a4083870f005203f408686cf088e116c0758eaa84f3) (q (ReplayFast.packedGroup 6 0x196305806484a3094436f444d84a2201a225c9130a7229c422f44438daa244c409944508bd07ee0fd821f28c110ee2608d808873117c07f8912841f14ec48e41d3916a51d442441338a1203ec237851f02320db42b296b91bee37943cf87a10d861e4c4198789107e25c424181330922083c2bb803b03a60a7c3ad86988347235426181a2886f570c0ac44318d2611ac32a442f91760b64349442d885619d40b7878a884339040e285d0883b10e410943af80820eba1c0c3812cf50cde2d18336882f490c7f281d324b9104e24e93fa881f2904262440b995602a434b8bf487eb045c62143f18126599a1f7cb771a610fae17981288113060c1f5405b80b602221f6cf1501510fae872812f22910fa679681831e890f9e6cb8e2c87cb492c7f6824d24ed0f8e7c381eb1f010f861f183e1048e08fc7e643e3a42e3f24126922887c33f140c1921a87bf3f4490f824724550f768a28247226d0f6e04380291fcd0a3e2bc828e87b357045428ac5145229ca1eac7150f990f360668e66878f5d8c65a43c5878a062410c8fda878b3f8c1239240877308fc1268fe8875b494c93982471fe905e60bc84250a8248c20bcca93084a14442a083b905da0bac1d683c500ea53c4a1580d924e6494c8d3920d207643a411f8209084e49f4af7817913890f1602283c38b56463a1e0c4e109ba551c75443b9884a144472243b7a3e648041238fbe875b137426f83ac85a34ea41688e72875b4dec25642e1a5260b821d5c353126d0e9e5229342863f1f94b4f884885c324ac37e8886816722cc495409d8bda5b8418f831d063226c403e836f013a1b6429582e105be5d6c38e87190cf227f416093b5093618cc35687af01ae02ca1d1c117074603ec45d43a381c228fc1cec117119d0e662e7867280673a8c2be8ea502fe06ec3328203050a0384467892b022e00cc4ef88af095d00ce2f990f51f1e00cc3d5808887274eb446f437981c206dc1bc88d5020e18d4876437981c206dc1c983990f5a242c6f8879125260de49fc87ef013624521ccc1b701c20e4cb7388cf068620247e088870f22026c94993f9095d0e4e51f88a6834718d40db810721cd017633881a300b9059e1b98dc902cd0e36049804486ff09441bf438583e61d621c0c31728150dfe0b7917686fb167433583548403041c10042bf8bd600944d9871d0c3627f415f43799d66242a1b3d46b27be14640f3411b93c6046a1b2c9f30c860522137c53904de204a1b1c18b0a4a1ebc722435586aa0a721aec82b05450a560338335052901b62d2806c86b716a433f94bd2eae1bba1aad35905410d460848158866f007415b8884866b4d64151433195da2b5c1d28adc865f065c0438f8c864b1c642768f1c846b08d4192822d0452443a192d0470456412a11ad107223608d4824402384ee0d4c01681f70cde0dd40118220861738c482c87e2828f051c3d643098bb219d45388692838f0c2c6e482f706424ab430781c70bd60cba0e3c2f7134a37241a783230c420c2c4d888fb02ae0af41ac8321100a37fc19288c30a460cc418481c701de0884b65948912ae1cfc38d43319b9226c44d2860f061623ec17b8321255a0cc2192c2f7134a37241a78323061626c447d860f02ae0af419092ad06b22014192833181ae3ad404a807506520cbe38f871d057e19e2194c67708a10c9631081171bfe23ec18480ef038e0884a44871b0e7e20dcb6541c7a0b2071c532804486170d3c6e48157057a0bdc1908805136226941858679061626a4154871901de1cfc18dc9572a5e1e4494982c3acbe0b0a185c70f0e12174c1549661048a58247914309855201a434e81290e7e53e41224307804a12fc4d98603057e112a16cc08714910b3625c8dc484e7098485c4271868e55d211bc5b12ae5030611b827104e60302165d56f0ce90b2607088a70e5e22842878494858b373c48188fd08550b0e43a86fd08bd0afe33f847c855b0c8cb57408987b20222152c3d90b950a8e1ec846285430f64234429f87b20eaa14ec3d907890a561ec83c284f30f6423040298b8600a2126c3eb0051091e1f48028847f0f9c014422787ca00a210cc3e3005107ae1f0802883a70f7c01441b387ba00a20c4c3db0051060e1f68028830316fc014400187c200020bdc2e9061105e6388898a82eb0ddc2ac4167ab86003209dc34d14f504e644d8a00815b0bec05641318cee0b62096d67910b9047e5498f04823b18fc08dc9d301c10456aa180e082230d8c40c40f3823e1a12056c09307dd028e00b835f1bfa2d1c1af8dfd067a5714400876101e628343c487ff0f82098408d8bbd03e659a40568c19135a238cb84816f02ea04ec08a8111014502b64e9868b0c7e02b437d411b82360d543fd411b935a4baa079c5bf136e1c0435a868b292e0c5ca8a40079a9a32ec5aa8d5307022d540038d10818f1dfc9c7409b818e251c25d852d01e6150c28895912a66026a079c0c70976377204dc0c7049a0c844a384bb1b12026c3bb86d10e361c5c51288b10bce0bf2073c34b0e461e8c425409b8136031e3bb815881371b4425d809b1b1214b4313854281371b4425d84f5049a0c8418b894729ca031c04d811b0b4e17dc3528962818f0be42bf409b8c5a1c5a02ac0f9022e13342659746805f125cb4f878a804f01542c783bd004e163c25a843b01b5) (ReplayFast.packedGroup 6 0x27421740c7803200bc04e80c7021e045c26c8692818f027433a852306da038434780c704fe1a4a063c09d01c205543474019802a02740708019018e051c1b481230d1e1a4c08c883702ab27c478786de8247005400c8119018e051c1b480e1024612bc46189f102dd048e0178015004a048a0a3c02f002a009400c820f013a1b5422f81190245031e0178015004a083c04e8117018e1b5422f8123810e081a063c02f002a19e4107809d0562533c0948117003208d405e80c70cea05543d0883f051a1952063c19722121c548864019805e19e42ef8025041e027437085c50032255c09494cf12720cbc06b82348033083c2e2809d0dc200bc4d889f1031a22641bf87ee802b00bc107809d0cca18dc091801902b6255c06382f7002a110c1b4816f028e1fbca228938828f147c0a38f0f1215051e0cb814682df1e2c41b8f0e828f4dfcb2140158d2619d400a93810dc1031e01781230032031c0e3834d1b920c8433b809d005e068c19240c7841e027400c950d0cca056c1098677047100660178123041e02741b789b12dc20bc44f881470032413c087877f018e53f40c982310e1205ba118c20f013a0384351868f0dc21b5436f850f1211064e10780e10e6a24bc40e8837050d05be8f2809d01c2064c07c9095085a05bc1b688372d961a3a0c9c20f013a0944409401986de5b8417881470dae26c499996dd28fa006400780db04ba02ea0a3c3190a6e225c16f4123841e0274017814706de5b8417886d9063214dc16f81232665051e31b802f0cee051c3b4823105ee068c38c41478c0600bc0708147038e0bdc6e4863320be162476b4147813a18dc0c99557028d08e62ab96ab1191064e04e802f0cca056c109834b0e7e19dc0c98717097a0b640e841938cca056c1a5850f032508c604e883b0c42051e332815b041e0274109814708561d74a22881c828f08c4409890b0472051a118c37f02de10e2109c6930cea118436f420f813a0d443bd41d191762284a2287f4815b1724434882b08cd02765278159005e02b417c8665013a056c2f68e1b069a26946e489410cf227f419089a90e320aa424080ef0635068e4d4802e815b199404e815b005e17b40ac82fb0696143c21b80ad0e32064e34587331126227494983892d2a051a056c02f0bda27f433c82fb0cca056c2d780ad005616240f78085036e456ca9741478f164fe448540ad805e1b2c0c9802f12ae1ad421b866502b617b433c863711e60d6441b8f0f03a2242c22e87ee813b03840a3809d034600bc17985ed13620b5c33c881705820fc4b0d409d828e00bc17985ed01c21554107836f136202744d3843b0efe5d44056420f81c2068e14780a8828f051c1a68158828f00bc07096e101520cd451f402f886e051c01784970cca068c0ad4147805e19940ad814711ca1e749fc41478cca056c5389475117500be070802f086e05640a3820f095e2a444e4420f82b2051c174834d04ee37d41cb843703a7125c0d1d4751141051e21b80e102b20424137836906de00bc0e981a3041e084c4e4891d04820bbc0a3421381c2084cb4f86ed0e59083e1b480e1095e10ac37684d08347074c0708437153a03840d181d301c214ac46a80e1148606dc3c8915f1511074e07082530f5906d607087ad0d1e0dfc4e4402f886e00bc13b80e10576074c1b782e9036a05fc1578e7b0c420fc425788a70d16083c97a88312bb906d6070826b27ae00b4174836f04ee0d4c0bd82312cc2186c35487c9036a1c1a135c2e906de09dc1a9826a83a7293c07081d28577293c070810903a7074c054426b9cde0aec2398a370f921c1c7b489bc84634cdc174836f04ee0d4c73782db057628dcb0f87c90f321c1a105cdd30ad900be18f80e1021209bc1b48725041600bc257420b81c2188431a80e1021209bc135820b0f5a1edcafd87ef1ba608c431b8a30846319e412294fb0b56282c449420b86de0d0c73e879125264a3c71f956d017a08c431b845104160bbc6d98934863f293c070831f01510d8619f8361070622b43ff84cb2c45092e79a824a835f105429581ae870b1054769836b223e14ac1cf8a3b02490dae4ab89f486833ab4184433581f622d2147ca3f01f21f920c9c5ed05f619e4329864b0325084e48e969f122d07463c5895d1185050619a829c823b22d428885270282028405b80d504262c84a029311196a1984327872b172632bc7308255070a3b446598a41023a32aa0a0c8b503a232ac1478cb50d2a0504659428f916a074465581190a2200b42bc92fb0ac2115c7308c41025211b49a888431082451c7cd8cb1133e08620e8c8b50a2200b420a81d10e5636e4730847528a614ba0e8c8b50a2200b465a836d0d2a1354659861d007a005c51c8caf051e2c846588b93030209540e84213916a1a546598729082a144429380d5280a18dc9d5811919560e7c1094141916a398420a80171642144c1b58b930aca57ec3cf8cb10f2612fc08a8bf3068203e437f814101422a3a1b5c36b10c9047608e848d0e4229342388199196111c6b2595fb17e6047465a446f94e231021b5c8b5097632ac08c836b115e32ba1b5c8b5097632ac1b5807d19661e746e3446b88d21b1c2f944698afa17f21f4c3e91b1d118e1b6803688c3148c5c744038a22100c202854301b213a43f1439985ea0e6222dc1dd2be9))) (q (ReplayFast.packedGroup 6 0x4a429693b100aa0dcc014800d005e00540708749094a12ac0ca80d9294a4efc0718407107a163c4a9407793e200540a983a3228e447c3368076814f0964883409f805200341a9801501c21b9c07894c880ab2154014800d005e0054070898f05ea03642a28d98805300341a980b700524ae4191815905ea0e3a014c1590066038404f8855031a00cc014836906da117a014c09f05ee1054006802f014e00a429594e50c2a0f44a4c844f05ca0152014c01502a600a4019802f01c202cc260865d1255029e04f800d016e00cc22c80a7016605a407f810f02f502ce41b8033002a054cb4788a50f3e371c43a8de10b89029e0178ea1079612f406b840c813f005404f89f100664fa4006802f02a605a41d1844b024609643a381a9070a447c1b580d7030a375c9df409f93e200cc9f4800d005a0d4c01783732aba027c0538557030e22c410b8efa814f27c4006809f06e600cc9f4802d005e0a4c0d4409f81c21a3c1a5843080ef00bc8a840598f7a003202ac0d7119100ce0068353002a038401981fd018a027a019c1591d4a0bd4006952d02b2269408483a306e207dc0178033019256f4b1b8f9b223e45440e78308806700340ac8371021219bc0fb8353005a2974b19821b11c1003602a801500b200cc066807701b605641a8815b06e200341a594fb147e1b6c44980fb287a07c445082b5117501de05083511ace056a02cc03302d6056202ac033002a038453386308067038403b80b300ee0164017801502a6038401980552ad6247a02ac059002a054c42588930f8e00cc6e7817102e605741a3802f06d2039caa68a3f0c7218ec07780c12ad605b40ac80770d920b6c472403382b201dc02c80e100aa247c0b785d901de03e401987b680ab01640ac80552d3e51d451f80ef0fea00cc32a4055814e00540a9805904aa056403b802f01c21a3c02a813b03021324904413b802a054c070805904aa07cc1a3802f012607b40f7816d10e2205c106892305c21efa053c01501c218c203bc15900b2038403b892b0276117c1a480a68277038449583731b925b6c409407782ce01641a3801502a601dc51f80fb059101de00a815301c205a425780ff06de0bc408c80770db2221a02cc92f06d2240c0708735002a054c47e842b01c21cd402c879f1b8e226404d872d28ea1cba02cc0e114ae1cd2019c01502a60da40738dcf04da05b409d402f805e051c1bc402f82b2051c017815503ae07740ed85ad002a054c1a6839302ea3a949788059073200ca0bac17501de28fc4e48347028e038418788ce82eb00bc0aa81d703b61db20b7c0e1147e247a0aac01502b2252c0aa8159005e533c0b5c37102d5055601785ad002a415a04ec35d101901e62be85f2805f056403c8193005e02741a780d902aa0884191838e82ab027427b802f01ae372c1a7838f06e639b42284079813a15f406b8079002a28aa03cc07902aa00bc4ef815882ab01e404e81e303ca15f4017808502de05641a780d9118e05a41d1867302a905be0fd8159069e077a03cc09d012607942be801501c217cc2d38079036a0684212826f01ae1fe203cc57d002a027404985f30b4e156c0f28a59098e01e40d1819702e901e600a815312ae04a403c402f813a0054070816f005e15f4049898d0be506d60ac80d707021fe4225402f82de00ba0d1c0150afa0794049846a8343027400a857d03ca024c2f984690475051e0a3815882df00540b7894b02b105be0ac809d02de07942be8e1f01ae0e04501807303421a2cb6f41a182d201cc8af80ef0ed9065e13e948a82ab5a840aa416f82de05648f6819385e20bdc1bc416f82b25b5c070816f10f206820b7c01502a6159c0c9825f085624bc08483a302dd064e070868f0daa19d411e8a30831b048c347409d813a05620b7c23d2755055600a81530f1622bc40940ff802a054c0708154813b027407f816a82470054091815282d700546e4800c81ff0c8418b838b06e20dcc1b78ead02d203fc0b5845f122624bc9db93f882d700540a982c502da05740f382b90ce905a600a815301c20e740aac4af115e24aa07fc0151d5a054c07f816d03ce048eb4781230da903fe75681550daa117c489952301fe204a0aac0151d5a054c0068df52a46048e45282ca813b005404e812306e20dcc1b7815b0682079c0b681552a4600320adc0e102d5055600a8153058a112a0a3c0151295048e04e8015071e0d34006409d802a0e2c04e81bb0216160c9a394790246252c0634123802a06ec2c19347259600ba063c44b037600540a98259236e484431e81fe813b0e2c00a807305ea0ba4ba2830880e70054006405581c21a3c07082ef05ea233c02a87ac805f0054070963c803301cc999401582b2570c017809d0cca038400a8679004a177c2e980190246031ca7281c705ee0d346e489f1005605a4190835902b618141a5850f0e861a2c4c487630f3e4df4aa540c7805e005401280c7010e048c0a382bd13625a843c5890b0a46268c0e841478246083c07081471256117c409836d02a9051e01780150cf2177c04e818d018e048c0da8369028e10ac40e81558a463c3a0a3c1b506d20dfc3c58523036e5b2a091c665005e006408784d902b6031c00a86790ba6083c08b8913024653940e381690eba113447b4123805e006426c8015004a242c332815b068a) (q (ReplayFast.packedGroup 6 0x3fc433580ed1c2a236404440ed800a01ec6c88d8f03e502267d9946b045609ba03dc0ed000a04040c1808900f60496ab9877f066501ee06a807b014a001425381250b021ec40909318824b035403d80a5000a3d1c43f84468113040406a8005031a0224082c1552631040607680050b0e04041dd92bc8203035403d80a5000a3cbc1d089992a3a04043bf40eda4ce086493940e58cd64d5206fca8f1cd9001600283ad01ae41da002c207029a037c03c83ad000a52ac0d080bd02d205540984005875a053406f82dd000a07fc0729187247a06f42d291a3157103960ff83ad029a037c16e9273000a06240fd81bd007236f206fc0bd02c9015e43c8158808319f419b4005829a07f400291d11c2a16e40208045041e01e2020c5b9029a0784103400583fa02f40f7823f048e015c07291d903aa467c020922d03aa467c0ae85b900ea16ec0ec945b21ca0254b6e91490086088c06f8005207103960a680bd03fa07bc123805700ea16ac03c84f72956026c07281e511a21c2c10b85f7003642a40b481550362154c9ca8125033603b2072c1fd017a07bc12380570b5605340f091bc807315ec104803880af053402280db1f66015c6c88d8f00f23854084821701ca129c9ee81211f0a03b4a7296570c1a00ac355860702f24b8a072c0690096041407281072c12008409084b1017624b43818e7a83df07f40a691c71c2a083402281ef041f083c10bd3150e1606c2106c5b91c2a47cc0a681d5230e0834926866d042e4b8c06c8015205a24cc1168221249e4cd49ca4217a3e6493433681d5230e088c4998ab8841b05340f041fd829a07f41088217041a471a10bc217042207f40a68189041a472a10bc21103fa05348e8820d8b5a07860ee83a8829b053406c8217051d05360aa8287040e199410883b701b60a342d5814d114655cc70a82b32c424f5c10180690526091c7bb8fb31f2e3e1411481e12776083423f8119177907860dd81e11f4603d66ce80f48527433c7ea812f22690a3e1098210851b081c10885ab029a228cab993d72579085e1038217050e036c0a694aa850f081c06b8211029a2362105c33d1171081e93e9253047e49ca0a6c207028e06d42d5807301ce1384143828d051e177c14983c10e1606c4087807f2a8e082c14b82450ada05a43f080bd029a1e7c3c9829921e6555cab3817927610a661ec80a91be22aaa14bd66f1ba60492105c0d700364ff410594a48527177c0a380e70e36083c36580d71dc50a3e14383c2851b16ac04d918e850f48c40f283ac840f051c0da85ab0d163a3c03980e70362043c9d382870bda18d40bc820701520d2c6da97630a6a11bc6584207a74e06c4087895f036a0a34103808507590a3614d8d42850f4eec918427f8b4e01e2137cf751f4624cc7f7426d85e604aa135d13b0312451a12cc0851ca6060c13d425580f6220c2234253a1a2060c7bf4251a3e247d40f591ee847308e486f42419f2a3e4411f8f98847b3fdc1dc8fd6847747e40d991f0811f01ec04740ed94fa03b43674239a1ae06cc8664039884e00e2118c231060508d682f86330c0a552a118ca8305fd088603a80d701920f5c11080170c5e158c6e842218c564aac6d2421b81ae05ca10bc0e1087a13a4073421381ae06da108c41704223f540c48fde8423105c10c8247247907be0f7807909de36b20f7c14700f211a475e41ed83da009c0f7420fa44e48641238fca841b49c47f9824724a107fe8fd9201031247ca0fec1fd248648f40f5924c83fb07f492e81b324dd07f60c4823f24c907ee8ce818923250036201800c83ef0fbc00641f386c600320f3c2bf0019078e185800c83bf0d9400641db859a00320ebc3070019074e108800c800f001c00640c3818600320e8ca150019028e051800c838f27cc00641b7a0a600320c5c18b001906d66e2800c836339dc0064121824200320d1c4d50019068651c800c832f216c0064193852e00320c6c56b001906164d9800c830326d4006417b87360032005c00b001905d614c800c82e74c4400641719d8200320b7c7b5001905b6679800c82d7509c00641698a9600320b3cb770019057e6ee800c82b7057c00641599cce00320abcddb00190556730800c82a74e0c00641478a4a003209dc4bb0019048e25c800c8213149c00640ff897e0032078c5290019039e2a1800c81c7150400640e18a220032064c5cd002e36a2063c00d0292180c4f940c5aca21d12060c53f001902ce00685270d561dc43f340a781b2011204fc3cd001901de0068415019a399c9b485a707f2361403c95ed09761c541eb94ab1c2a541c54781e71b5e02dcaf5407382ae003202cc59d0281015602a80591fd608fc7fc4059849a091c93a4055a4aa3f640c1924880670f2c203402f8afa1ec2014c9910019005697d800d82b201cc0ac89f100aa00cc1d181690f3a0b0c02a803302d2003400a815307460e6409180290362597c22f81ff014d00a602a8033005e043c03b80ff024602ccb47879f058600a4aad8825013d00a60148059001a0d4c00a80e104ee28bc1d59673139d027e006809f030a0054087803301fe5a3c3cf8123005e04a4aad88c92cbe035c9df890503a502ce02a803300ee043c07f81230052005407082f705d2392c22a80c680ef01640068353005e05fc4c782f5275a022a02ac07713e2) (ReplayFast.packedGroup 6 0x15c411e8183248d03a62ca80e901d600740e28d7f047e3eea00ec5950b924d6c00e40eb9f6208fc7d640e9830609348f8906b238a070c4368862819f006401b871524ae02e409d80370e2a03fc02b804101d200dc38a9276808301d40f94019806e03fc38a828b020203ac00c80ff006e1c5414587130e1a04ec09280411006033c0c180c101fa0f9c03f40fdaefa397a067ce15019e04244018da100fd033e6cd8d731af635bc4b58d9f019e13ca075c0ff006e1c54145813b28d6021c11140cb91ce3e8203fc0e10f5e54740118013001e2752023c219037d010607f813b1c8e15449eb83d6803303fc1458a6b006e1c5407f813b0032011c7128e2301c60564401401981fe547400c807f00821f446c5407f9b1a04bc72a404181fe547400c800f0026391443f8023006e1c3438a813b008226b403f89d50241006601b871501fe04ec136801880ff057407e812f040d010607f951d001e004c722887f0b0e008ca3580370e261c3438a813b05f201fc00c80c10f5e250c4ea855d02ba03f4407812f1f623fa47f38fdd020a286c02040b9806e1c5407f813b01721ca45498429022a03ac18e814d1c8a54742c3935102b229f406583db0b8e0bcc0958e5282b3547400780130b0e4d440118047018227543d740cb806e1c4c07580cb022a056c38a80ff0382060c0ac827a829b00dc38980b901d6032c08a815b0e2a03fc09d81970332067c0bc81e10299067e18881cb0b9906660cc819f038307847e14199810a091c0c1825303c247d20cbc0370e2602e407580cb022a056c87181e1240d02e602b8199006e04ec07f80b92a3a065c38a83e4833303fc09d8057017254740cb80370e2a066412380d08333066407f813b00ae065c01b87151ff5066607f813b00ae02e4a8e8197006e1c5411f80d0832f0c440e58da882b300dc38a80ff02760fac00c40b981fe04ec009800f0fd60f5ca4685510ab626346d481590172038497c822504a903f610b80fc81d3091c07440d19fb6060c92b4057806e03fc38a8101051602fa01bc03701fe04ec06881970cee015c0cc80771cd9015e06880370382015a0cbc415021225140ba4057802a065c06a805681a303fc0e080d107c1072e03a948d01ae0562068c0d90382005401b40bf841e07fa01bc0bf01fe07041f080ff027600dc06880c90621040e08c811718e9034605f80ff027600dc0e080d081d308fc7fd40d183f60f8205fc0ff027600dc05f80ff006e4ecc00c813b046e1dbc0649680817f228ca5593d711f102be8a3823f22a100de0e080ff01d206440e5870901d2070407f813b006e02bc05f8281010a0344171833d243a46e452482b718d1034607f81c102760a040ea832b07aa26b408140bf8e12070410d40af8276046401b81cb0e121c3c07480ff04523ce429b80af067a08ac05f8d152b821e4448680d08457340c697877d245508a60d680bf022e31a210dd21d091e485201bc11903961c2438780e900e603fc09d83f5193e32ac79c82e30a6e02fc07d8cbf015e0db465e8df1006e1e5414888350bda121c2059521108a4f5cae941cb838203fc0ff81c101fe083a081d0bf2176062485e40eb822a041a074c1c101fe0a0409d80ff01ae2814a45813d01d603a407180c1038203fc0e58103041d072e07180c1038203fc0ff81038206181c22841c181fe39140e080ff0396086c08040fd81fa3e4a10bc217227e060c89e41f5820e29f486441cb81fe07040e588cb0e1203040ba9287019a169c33b8d850cc63cf41b341cb82e607060e580ff038204ec07f880301c20f5ca46855d0aa205644a189aa839704ec07f8803039652344418158839703fc0e5800f253a4f7c38c41cb81fe27dc0e0c00f2a39067e7bf823f1f0d0646135914082cb30840998c3c8287051c09180e6820b123c07ecf9903d63e52023c165008e436410c90de80ff0bb4155404782ca04140c190d6804710cc72240198032515c080801b8946049200cc019021a128ca1a9573276a01fc70a82330aa24dac0fa801b00464e5c3bf80fd008e45bc17881911412050c7ce85c6808f072c193812114120322011c01904ce043200dc0192eea043200cc229140a04ec251849b01c6083c502801b294a4efcb9f804701ae05e40e085c7266a051c0cf804308a2181c00c8a210046577c0fec11f0c6100662288047233a0534021801903fa032433141fd8cca07f493b422981c24efc02192f8841f083c0c4823f24d507fe92581ff24ed07060e095e108c905e60bc8238844f09041ee824d030644ca10bc219044e4512080c2290202085c10c8ffa845349dc93182271fd9088e2af8ffb1fda385410bc1eb0201083e925820da48207ac92b414d829a09440c4823f23f9081e2478fdc83f701d40fd41ff8366498a0fed0371dd224ca0fdd4ab03e7523433c41ef80ea2904a4641e19dce29f4130824e833719b4b0240418dee01020c6c49902410126024948082f305e40f5823f219505e686c818921a105961f18f8282bb4a1493681eb24f5053611d9202820b089c0f58f82820349ac0c18fe281db15946674089860a0b9c181404f867a0a0a002c04f000a01ee02484f101b20602027c00500f6036c01e804f290e50649ef817302b215541f48121111e10d408483d3083901ee002807b020a065203dc07b1f7e3f9406a80050892)))) (q (q (ReplayFast.packedGroup 6 0xffc07cd1510b2e05048a340e581e21cac98281ef0e89032e00c8005012617c406540b1823202c2067c7f32cbd032e02281ed032902de0a3812302ad02ce08c8bf480db01b49f2406580ca006400f800481633d6418a8cce814f08744af976301f6069204fc88113b202c2040ccab1a5e017c6984077800a01a600c84c480bb04641fa4047abf632d2017c07527d5009e6b481bb02aa0064013802f02ea01dc84b805d051651ac50d80cb008e07ac7d288dd00d101de0aa802f02ea006401381bb212e0174200874680bb05cc07092f901a60432017c1550376009c20a802f0026017406c80b703c6042a02ec01507e60602017c019079e009c08487db002a0a2c1f9805d00fd009e0dd80f90102009c09e87f6804f06ec07c80a701024fac6d9841501c2009c04f8a8f0fb6001432c83b10165009e0dd80f90102029c9f5802f00ee009c6d9841501c20fcc0729453019d029e0dd80f901c200bc03b92f9014e06ec07c802f00ee009c088801311ae1e32088c1bb01c24be407c80810fb5039609a828922ee073c4b4407782aa15f4989402f837603e42dc80e101ca00bc2c080ff02d500be0dd80e501f200bc6b48077024103fe00c930280ef15f407092f901f236cc2dc808103a6027c3ed85f700ee11e443340e58376009c30480e101f202049f592f90086234c053402781f2009c07240f982e60b940ba40e986be0ce407c82852b8a1ff494980e902461b3c083821501fe02f471f8d7681ff021406d948721c6091c86a40e986be03e4002817701fe03e469281b501d103fe07c80190342026c07f835f020a38cc693410586be05dc00240ff994e5b9c64e40f981fe00641428111020a327c65480f90a4204641b696cb040a329a088cf39035a04a4478410592fe006468a8e37040a344a07fc0ff020a327c0b18c9c820b0ce41af8f5d11d103fe652897f1a2103f60849287065a0432075c409042103a6b4f8d2681cb416400a40cf9c2a05cc12181748173582409040b19aa60e4465d407d803211d42624069a8d63e72032c4c50009015600b942280a34a4c9478dc72ada32fa014cd3f1bfa332a00dc3f30035009601295c301e2007c35c85d50bde19dc182817b0e9604e418b805500521884aab800d14460802014c01f01e20094ae186b90bc217bc18285d50cee05ec3a5831700aa041c02884e101c6526c18b80f103be04a4014806901b20ab2028c0f10d7217bc33b8139004a007cae183050bc2077c08386650286039c094840507f2014475581b9221616741aa405595260192014c0f103be446482f938d0dde05ea012c07d0246570c0b8801f0c9e4c7c9d393ff06420c5c0948029004a02c4181957f224a1ae405c84050e86080c02a40b18bde1ae2014c07d02464ffc094801f274e02c498f83170642193cae181710d7200a4b1894cf017210141818f1d0406045c02a912480534c7c1ac831706424ffc327807d0246570c00f86b92c62175405c830302360aa4077802880fb570c0788171003e05bc0af80e709c2193c98f93a727fe1f14a4d93fd06420c5c1ac80b125c24b8c094965101ae58c4319830304060aa491380ef00aa009408b802880ab44248958f8f222a11040724029ac72310c634875718f1009608c896c803f007c2f586b8803f015407e82f300aa00640c582d1003e1a2c02a82ed01fe01f4012802901522ffc1a58ede8053009400f868b00aa0bb419e8029185a033caf2850f22f500a619e807d00520d7c07440299dbe3552012c01f0d16015417680250c6e03fc03e820b005103a600c96b909f605aa067c07d0dea059461540298152143c1a587331126227494983892d2a15945fa401f80aa0bb401286370bd627f407f8019031601f437a866502da04dc35a86d90dae097410f82cf048a161c2c4974b020e007c01484fb15fa033c4d681450f224a3c0748cbf1a2a2d645148bce81d30db439d40cf819e046429087e101d603a47878c2281ff0bc407ec1850b0a075a075c36d0a06159202ac0550bd600640758587006503ae01281d100fa03fc9c6405582120152074cd551bee350a02ac01902ae03ac03e80730c36009431b805501fe03a405480fd1aaa0cf44048d4281fb0cf49fc845d0f3e1e4c7e08d2e81d3186c07f8055004a18dc039807d01fa0d84291845d01d103f630d80ff00e6143c07e8cbf02320d2c1e340fd86be186c07f80fd00a903fe00c81e70bd618844fe802500e6062c39f816d203a06c42d893b11d9a0ef41c682fc81fb045c266801903ce03f461682f915ba1dac6988bcf04ae0eca07ec117099a0cfc00c81e700fa57941d2879f112a1ccc345816d0d6a308c17c833102221dac5e240558032009431b807300fa03f402a8c4b06be361c63d83a518e101561b0836d0a4603fc949928f0aca054439d8055188503fe3c88df1188103f600c80a919160d7c19e80fd0f223f0463740fd8a464a4c947856502a21cec02a8c7881d701f4012905f22324e34379858502d903a60548cab1346310a067ca4b019e246c2e340cfa15243942109042819706fc06540b181624ffc77b40b9a74e193c1ad4057a4da49ec10c900080ab043c35a81b0808300640c94037a4c649ac11f9240803300dc38a80b90cf2006401b8715027603fc05c8057008208dc11386f50cca38543868055019e112438980e90ae6) (q (ReplayFast.packedGroup 6 0x101400180090312466498a91ff239e466c0de80d7003900be0ca80eb0b0200147fa927324ce4834030837d24fe19dc0b58a9301c24aaa00ac1b700060ff41fb80d9002900ae213809d213d0056939925324fa48340cd903a801348940c4921e8007000c06b800301b2000c00a8075000a4c14042803d014a038c060807301ca07bc03b9453001219e42d5857d01fe00d420d860d03ba07940458a3304920b8c0778107025a046c11a8673009e02a2004c003002a01d40028019122200aca789233001200bc915402b802a001400c8911001200ac9159233005f08fc90f402b800a000c00a80750056025400c8911007a0294071807728a607bc03980c1260a0c14181802f0cde1394a02841903f900be6d981a90ff202245428a7f06b237f2015c015000a006401e800300ea0294071807728a600ac01782eb016a106c045402f802a0014071800300ea029401e81ef03b209243fc8009005e4be4110402f807a01d4052800501c601dca29860500e60394096801905fe07bc06085510b0a047ca028631046203bc51f8eef015100ae00a800500322444001807700ea029401e80e303de07a42dc802b0aaa00bc978858500720c340fa4039a9da092a017c003007a005403a80a5000a038ca298019122207a420d808b0b724c1429b827d016a22fc153402b800600f400a8075014a001407180c103de50141104015802a01da00ed24124c647fc8388039206900560048003017e035c194800301ae002400280bf003211a413f9454801301ec001c005007a000c2de8101001200547f68da1047e3f6c00e80e3011e521c06d401d9b4216f400e8100802b00642de803d049a060c9258f41002a00aa00ec019007a00560c684c48013000c2de8101000a00042a88009049a060c9258e4704b100262de81010b6a16e42d8803d1fda36847fe8fb7200208fc3338fdb00123ffc2b886f7003a009c97f855e801315442ae80190d5213141da8a930866514a001c001002a3fb47fd80030b5600bc0224003800a01a400a8ffb007e3fb400280491fc6368401e80c3000a006400a8fed1ff601e401f80491fc6104c33b8ffd1ef2114c2be860d0cf6106c7e1822d094240042cd85f903764e9c98c8fdb0cca368c000807301b60284001814b00123e9c025820301e9012e05096190846046c0418f8a801301349734003845a018c23387811052209c417882b0006002404c92d710e61f54320826904ca045c0a5854701d20cec13a817d22f101261df8045a6320f1201fc0151ff600146d08fed007a00fc1e280318b0200c201fc005003200547fd80791b42104c01a402f8b5a16ac2d480271f6e3f8c02b82b7091e01b200ac005002a49dc01793e11ca500be00280190502244433285ab08263d0401e8035010e394c1ef80e3011e103c83a845324f2106c903857d0de2475c2cf93552346080c01f9036802b00140008015005e0a0400c85ab082624441238f0d007a00d4043812f21aa0f7c071808f081e114c8369259083619942be86f123ee47249aa859f2346080c817803f809602ea01ac5ab01c2105433b81af128900be10c8005007a00042c09319005e3c9c018c01902ea048413f807d0ad900be98c812f0032104c9f0803d1c7601fa00ac24701a20054015c75504b100560028019098a3d84080803d031900068a38015000244ec018914e802b0054000913b005645440c181eb1f364504024914e80570054000805322750056000913b002a00ac2c0802f228208648a793511f3500be000913b002a3994731914f0032104c03f402b802a038420f80012276398c7329151030607ac7cd9141229e4f14982802f03de455c8ac81bb22aa15c437b859b0cce02b200ac001227600c40aa400d80ce0502000c00d0002038400a83a11cc6091c0c8914f1f3616ac00c81cb035e01e2006c00101c2107c00a8e631cca00347cd8035007e0fe48a0804522aa169c0848415024215f4943802b01e61a048ac91570b4215dc74293db053d01160308001083e016201fc15500010036000800d002b000400a8045007d00561d08014808b04448a8403f8002011402191510ae602bc7318e65083e09e441492df053e00fc05c908e808b02bc8a88f9b008a00d420f933d295e09e2000c045223e000400280d9202e016c1fe819b22a1016e022800104250116000911f1f3600d412383a1008a1ac49189413220a1f3c2bd81c9202e03548268cd900b5014e000810901ce38742c0805302a5000600080d31f36060c1239151263244ea069c00101a601d4024913b015e03e427b911f220a03f406c901681fb15ec213846710524b7c96b83af234203ec0dd942b211d034e8a0819103d638748a84001806244ec07e840507f645448a081110002109c80b911f12aa034c82640fd806244ec07e83f922a2042c088c66d223d042e2b98f9b006a447c0e782a1105e20b43b9886b0b320a9482685930892455207ec0310032447c0868f9b228201841be9155212e17bc02a80fc81f303e488f405380a61ac207cc1090cca19ac8aa857d0262169ca118a9300820d5c42c80790bea039c8ac8405037600c41fc8f9b2276450401a8312806300c41f9840107fe107c7cd914100c203e2018c4011f36042c847803107e645041ff91510b2e451c43e9105039a2772085c053208a107c1f9914100c2) (ReplayFast.packedGroup 6 0x3400780730006001c299800b199600045938a131cd602a43c88a9325ca4a4c0a18b990dfa32e2000c00d00e6001c0058ccb0002005c788400b800e0424006807300260a4465c965f2bf61e7c663804100135a3c0544007801a001c004800180e6026c79c8000801300340398109000e010405487bb001e01cc00a8cb4800f00340078073000e002c00b80a913ce002465a846307d90026007800d00e6002c00b80a913ce54b40048cab17261e7437e40098006048c1e58009005d002e001801100362a4c0a1800a8037001c006800f00e602a44f386b3001e01cc1f64011801a003c039801101523bac4f3801588c63272008c007001a003c0398015003629c4afd8c43193e2c8c0088e6b172a1e443cb837525264a3c3e196ed0dd607c40d3827104be2ab200dc00d00e6006665f851d19690056007807300262cb42a78797104232a400183cb0246042400780730a1a00440558b9f019a04fc22780550822596401940138036000a003c00d001e01cc0018ca500262ca47ac80110f222e6c94992e501da333c2c68006802701cc0068017144e02a2006c70500060034091801502be0d7c0078dfd1a160cf4ae287ff0f260d7c6fe800d002a004c00e822f127e124c45b80a101de000c091815f001e01cc5a68c212a5a00b45288953178605fc0c3887d04b600641818976802b003400e835f1bfa008400a8022804300341af8dfd0006048c00e802102ee003c6864021802e0d7c6fe814f045e2d3a009c00d003a0d7c0d0809b0042098c009802b0e0a008c0a78493187900861af806f001a026c0d0801d0042008e0018123001e0414693402186be0ecc04d81a1002b053c6a14013801e1c14576814f15990036009801d06be0cf47ae8dfd001a005c010814f002900860078d02802b08bc5ac4013801600363828034801703c40078017008217340058129001a047c30180c4801b0024039810705fe23e2005c0090016005c54980f1001e052402a80c70b0e04342248015087e0034010801301750076007835f0a660e54ae08e6b26861ffc5a580172d1e34f200cc0030246051c13b835300e61b941bb8a0f0cae4abc0fc8ea9145e24c2007c00f00e6006405494fb113a0e246f8811c803300c41028731001e01cc00c801d004632c465d8133199d008e00e80730032009c007802300520b4c0078073008e18440078073000603ec0b1830106f658e45ff8c4b0fc2047c17581aa8053005c0078073164632ac0678cbe8047007400b800f00e604645918cab197e1a340b38790803b1844311800f00e6071c000c12900ba000200dc36d0345003e011801b001e1874001801d00e60d7c0d18028801f18743118073000603c40af8123018e003a00dc0230006006c012835f00de34f201ac35f12a226fa00dc03100460074018833d00e6000c00f801a806302dc0014023910225440188705000603840a18035002e04545a38d2d04c2028c0118386806b038400181431a5d00c60838705006234bc4d6801704e62d1a018c35f0006048c018815f18423b3c47184cb01420e9c05e8027154e2b52018c0030246105475083cb2936035c06a80df032900ae17c80ca804707dc3fe401d80e6220410e401b9eba027c040400f8206029a006c6310e5203dc27c400586be3d744f44003801200140078003001a058200ac00901b5000e9d98002801f0024140800d801e00340048100801f001400d8002801b4d849ef800f014a00140718019098a008c01e849f000500260048005003a0024939800924fa0024002809101ae005499b810f001a03640398031036e0fdc01580250cf218dc9d58535067a3d7401988811a6100ae015866d14fa05a4222815501ce2a4c31892ab0b12254a015c005205200ac8fb4031a17201144aa83f721b5003606b8031001a41e2018c009000a00761fe8212801b002406b907501b200142de803107ee06da004c00d006a00740338009080a003493b85970802492c7a08091011a024c06c8043206d003606c803f003a00242008123080a023406b812700620374033803724ae40f401d8427012e003401c82a2807f035c01f4045a1aa43ac0cd9010807f0074000806b001210042028091011a024c06c80a5007e49dc9259075206e165c021c043083e011440d829c808b49dc90387b30ebe3904b0891d7233a16243cc85b30cf20322021c03b0ae6481c14f880d10221de43af95f12c22080cab3919c807f01ac018803724ae40f401d8427012e0a5400682a3022600e62a682c6806f165c4aa8981001900c683c9069200a066c836401d80120fec200840524c647fc920926b0336036481a40098006007401c803f006206241d08009006d0076001803900620e8401f8189006e010c00e90348013000c1d0807120aa0022018c03f000600e4018828b041900c6001803900e200f4022818f00623872022c003007200fc02280d7003249048fb906d00ce012423388272682012c032848d094a0f242d0925a80970b5400440498cca19ac13f9258808b000c01f8039083e38740048019000600e420f8e1d248213142469199232247dc0389055262a47240de806d05624ec201fc03f0516492a01fc0030072498c9038019036649dc8cc919d01b240dc01a9263036649dc104872723ae15f422d40398032099a01ac0d720e9007605083a10426))) (q (ReplayFast.packedGroup 2 0x1cc1b695fb193e002c0548017164639ac3c8929300a2597c31b86790baa17bc08d8aad01660674655400b80e60024afd80071339002600380030002007c012800f00e6333c65d856501621e7c00b8008800f000c000801f004a01cc0038013199d001e03980010006048c0da80a9004a51d40098cb48003) (q (ReplayFast.packedGroup 1 0x1c000805f002600d2000c007067a3d741af8dfd000600040128d31024606d40378d42800f000c000802500e6001c00c8009000e000c0008025001e) (ReplayFast.packedGroup 0 0x7067a0d7c00780031bfa3d74000801703b600147018d028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39755 : (runProg 6 (evenMask 217) (s39755,get4 s39755 0) p39755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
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
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h44 h64 h72 h76 h80 h88 h103 h104 h106 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39755 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R (R Z6883 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1091,Z4614,(R (R (R Z7660 u44 44) u88 88) u104 104),Z1091⟩,⟨Z1859,Z5608,Z1859,Z1859⟩,⟨(R Z2705 u54 54),Z6154,(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R u65 Z130 65),Z3854,(R Z7176 u88 88),(R u65 Z130 65)⟩,⟨(R u93 Z1299 93),Z5330,(R (R (R Z7832 u44 44) u64 64) u128 128),(R u93 Z1299 93)⟩,⟨(R Z2157 u44 44),Z5700,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2927 113),Z6386,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4348,Z7317,(R u14 Z478 14)⟩,⟨(R Z1463 u76 76),Z5434,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2332 45),Z5788,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z6554,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z921,Z4492,(R Z7519 u28 28),Z921⟩,⟨(R (R Z1628 u28 28) u64 64),Z5522,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2551 113),(R Z5988 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3390,Z6755,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,Z6950,(R u65 Z28 65)⟩,⟨(R Z1142 u88 88),(R Z4663 u106 106),(R (R Z7697 u28 28) u104 104),(R Z1142 u88 88)⟩,⟨Z1925,(R Z5636 u106 106),Z1925,Z1925⟩,⟨(R u118 Z2776 118),Z6200,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z247,Z3880,(R (R Z7214 u64 64) u128 128),Z247⟩,⟨Z1349,Z5358,Z1349,Z1349⟩,⟨Z2223,Z5720,Z2223,Z2223⟩,⟨Z2983,(R Z6424 u44 44),Z2983,Z2983⟩⟩,⟨⟨Z554,Z4381,(R Z7343 u28 28),Z554⟩,⟨(R u93 Z1489 93),(R Z5457 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5813,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3105,Z6592,Z3105,Z3105⟩⟩,⟨⟨Z959,(R Z4526 u106 106),(R Z7548 u44 44),Z959⟩,⟨Z1712,Z5542,Z1712,Z1712⟩,⟨(R u49 Z2589 49),(R (R Z6026 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3463,Z6797,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R Z7042 u28 28),(R u1 Z45 1)⟩,⟨Z1192,Z4695,(R (R Z7740 u64 64) u128 128),Z1192⟩,⟨(R u103 Z2016 103),(R Z5656 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2810 u39 39),Z6242,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u15 Z317 15),Z4278,(R (R Z7241 u28 28) u44 44),(R u15 Z317 15)⟩,⟨(R Z1385 u28 28),Z5380,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5743,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3009,(R (R Z6462 u88 88) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4414,(R (R Z7369 u64 64) u128 128),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),Z5475,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2474 80),(R Z5851 u106 106),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3237,(R (R (R Z6626 u64 64) u104 104) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z993,Z4551,(R Z7584 u28 28),Z993⟩,⟨(R Z1786 u39 39),(R Z5569 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2646,Z6064,Z2646,Z2646⟩,⟨Z3528,(R Z6823 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3771,Z7093,(R u1 Z92 1)⟩,⟨Z1216,Z4722,(R Z7774 u104 104),Z1216⟩,⟨(R Z2051 u39 39),Z5676,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2833 103),Z6278,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z429 u13 13),Z4314,(R Z7269 u104 104),(R Z429 u13 13)⟩,⟨Z1409,Z5409,Z1409,Z1409⟩,⟨(R u109 Z2315 109),(R Z5769 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,(R (R Z6506 u28 28) u44 44),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4450,Z7492,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1557 29),Z5502,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),Z5868,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3333,(R (R Z6670 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z1030,Z4584,(R (R Z7633 u28 28) u88 88),Z1030⟩,⟨Z1824,Z5585,Z1824,Z1824⟩,⟨Z2666,Z6102,Z2666,Z2666⟩,⟨Z3569,Z6850,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R Z6905 u88 88),(R u1 Z12 1)⟩,⟨Z1107,Z4619,(R (R Z7667 u44 44) u88 88),Z1107⟩,⟨(R Z1866 u104 104),Z5615,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2720 113),Z6170,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3860,(R Z7180 u104 104),(R Z164 u8 8)⟩,⟨Z1327,Z5335,Z1327,Z1327⟩,⟨Z2161,Z5704,Z2161,Z2161⟩,⟨Z2942,(R (R Z6400 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4352,(R Z7321 u28 28),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1469 29),Z5439,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5799 u106 106),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3086,Z6562,Z3086,Z3086⟩⟩,⟨⟨Z928,Z4496,Z7525,Z928⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5527,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z5996,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3434,Z6762,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R (R (R Z6981 u64 64) u88 88) u128 128),(R u65 Z32 65)⟩,⟨Z1154,(R Z4670 u106 106),(R (R Z7706 u28 28) u104 104),Z1154⟩,⟨(R Z1945 u54 54),Z5640,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 Z2780 118),(R Z6207 u44 44),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u14 Z265 14),Z3884,(R Z7220 u44 44),(R u14 Z265 14)⟩,⟨Z1356,Z5363,Z1356,Z1356⟩,⟨Z2233,Z5724,Z2233,Z2233⟩,⟨(R Z2993 u106 106),Z6436,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4386,(R Z7347 u28 28),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1493 93),Z5461,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),(R Z5838 u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6599 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z968,Z4531,Z7553,Z968⟩,⟨Z1734,Z5547,Z1734,Z1734⟩,⟨(R u113 Z2603 113),Z6032,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3488,(R Z6806 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R Z7056 u88 88),(R u65 Z65 65)⟩,⟨(R Z1197 u88 88),Z4700,(R Z7746 u104 104),(R Z1197 u88 88)⟩,⟨(R u103 Z2022 103),Z5661,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2818,(R Z6251 u28 28),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z332 72),Z4293,(R (R (R Z7247 u28 28) u64 64) u128 128),(R u72 Z332 72)⟩,⟨Z1392,Z5385,Z1392,Z1392⟩,⟨(R (R Z2294 u76 76) u106 106),Z5748,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3026,(R Z6472 u88 88),Z3026,Z3026⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4418,(R Z7377 u44 44),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1509 29),(R Z5489 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2494 49),Z5855,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3260 u128 128),(R Z6638 u44 44),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1001,(R Z4562 u106 106),(R (R Z7596 u64 64) u128 128),Z1001⟩,⟨(R Z1791 u39 39),Z5573,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2650,(R Z6072 u104 104),Z2650,Z2650⟩,⟨Z3538,(R (R Z6831 u28 28) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3795,(R (R (R Z7117 u64 64) u88 88) u128 128),(R u1 Z102 1)⟩,⟨(R Z1226 u8 8),Z4732,Z7785,(R Z1226 u8 8)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5687 u106 106),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2847,Z6352,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z446 65),Z4321,(R (R (R Z7277 u44 44) u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1440,Z5414,Z1440,Z1440⟩,⟨(R u109 Z2319 109),(R Z5773 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3046,(R Z6518 u28 28),Z3046,Z3046⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4458,(R (R Z7500 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5509,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2518 113),Z5954,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3341,Z6694,Z3341,Z3341⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4593 u106 106),(R (R Z7639 u28 28) u88 88),(R Z1037 u88 88)⟩,⟨Z1831,Z5592,Z1831,Z1831⟩,⟨Z2670,(R Z6122 u88 88),Z2670,Z2670⟩,⟨Z3575,(R Z6860 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R (R Z6916 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z1119 u54 54),(R Z4651 u106 106),(R (R (R Z7684 u64 64) u88 88) u128 128),(R Z1119 u54 54)⟩,⟨Z1871,Z5620,Z1871,Z1871⟩,⟨(R u118 Z2768 118),Z6182,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u72 Z180 72),Z3868,Z7202,(R u72 Z180 72)⟩,⟨(R Z1333 u28 28),(R Z5345 u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2211 u44 44),Z5711,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2959,(R Z6408 u28 28),Z2959,Z2959⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4363,Z7330,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 Z1476 29),(R Z5447 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2357 109),Z5804,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3093,(R (R Z6568 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z933,Z4510,(R (R Z7530 u64 64) u128 128),Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5532,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,(R Z6004 u44 44),Z2575,Z2575⟩,⟨Z3451,Z6769,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R Z7002 u44 44),(R u1 Z37 1)⟩,⟨Z1164,Z4676,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),Z1164⟩,⟨(R Z1950 u54 54),Z5644,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2784 118),Z6218,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u72 Z277 72),Z4254,(R Z7228 u88 88),(R u72 Z277 72)⟩,⟨Z1360,Z5370,Z1360,Z1360⟩,⟨Z2238,(R Z5735 u106 106),Z2238,Z2238⟩,⟨(R Z2997 u106 106),Z6444,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4395 u106 106),Z7353,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1497 93),(R Z5466 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R Z5842 u106 106),Z2435,Z2435⟩,⟨Z3158,(R Z6606 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z983,Z4538,(R (R Z7570 u88 88) u104 104),Z983⟩,⟨Z1750,(R Z5552 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2613 113),Z6038,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3496,(R Z6810 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R Z7083 u88 88),(R u65 Z69 65)⟩,⟨Z1202,Z4705,(R Z7751 u44 44),Z1202⟩,⟨(R (R u103 Z2026 103) u104 104),Z5666,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2822,Z6260,Z2822,Z2822⟩⟩,⟨⟨(R u103 Z345 103),Z4298,Z7251,(R u103 Z345 103)⟩,⟨Z1396,(R Z5398 u106 106),Z1396,Z1396⟩,⟨(R u45 Z2300 45),Z5752,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3031,(R (R (R Z6490 u64 64) u88 88) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4430,(R (R Z7387 u64 64) u128 128),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1530 93),Z5494,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),Z5859,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3318,(R (R (R Z6651 u44 44) u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R Z1013 u28 28),Z4566,(R (R Z7605 u44 44) u104 104),(R Z1013 u28 28)⟩,⟨(R u103 Z1808 103),Z5577,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2654,Z6080,Z2654,Z2654⟩,⟨Z3546,(R (R (R Z6838 u28 28) u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3803,(R (R Z7144 u64 64) u128 128),(R u65 Z116 65)⟩,⟨(R u29 Z1266 29),Z5318,(R (R Z7800 u44 44) u104 104),(R u29 Z1266 29)⟩,⟨(R u45 Z2095 45),(R Z5692 u106 106),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R Z2862 u54 54) u64 64),(R Z6360 u28 28),(R (R Z2862 u54 54) u64 64),(R (R Z2862 u54 54) u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4328,Z7307,(R u14 (R u12 Z460 12) 14)⟩,⟨Z1446,Z5421,Z1446,Z1446⟩,⟨(R u109 Z2323 109),Z5778,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3050,(R (R (R Z6532 u28 28) u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨Z895,Z4468,(R (R Z7505 u44 44) u88 88),Z895⟩,⟨(R u93 Z1581 93),(R Z5514 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z5966,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R (R Z6710 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z1042,Z4600,(R (R Z7644 u88 88) u104 104),Z1042⟩,⟨(R Z1842 u44 44),Z5598,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2674,Z6130,Z2674,Z2674⟩,⟨Z3591,(R Z6865 u44 44),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,Z6946,(R u65 Z24 65)⟩,⟨(R u118 Z1131 118),(R Z4656 u106 106),(R (R Z7690 u28 28) u44 44),(R u118 Z1131 118)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5632 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u118 Z2772 118),(R Z6190 u28 28),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u1 Z206 1),Z3876,Z7206,(R u1 Z206 1)⟩,⟨Z1345,Z5352,Z1345,Z1345⟩,⟨Z2217,Z5715,Z2217,Z2217⟩,⟨Z2968,Z6416,Z2968,Z2968⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4370,(R Z7337 u88 88),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1485 93),Z5451,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),Z5808,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3100 u128 128),Z6578,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z942,Z4515,Z7537,Z942⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5538,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2579 49),Z6016,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3456,Z6773,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R Z7016 u44 44),(R u1 Z41 1)⟩,⟨Z1170,Z4687,(R (R (R Z7732 u28 28) u64 64) u128 128),Z1170⟩,⟨Z1968,Z5649,Z1968,Z1968⟩,⟨Z2791,Z6228,Z2791,Z2791⟩⟩,⟨⟨Z292,Z4266,(R (R (R Z7237 u64 64) u88 88) u128 128),Z292⟩,⟨(R Z1381 u28 28),(R Z5375 u106 106),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2273,Z5739,Z2273,Z2273⟩,⟨Z3003,(R Z6454 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4404,Z7358,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1501 29),Z5470,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5846 u106 106),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3211,(R Z6618 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z988,Z4546,(R Z7578 u28 28),Z988⟩,⟨Z1761,Z5556,Z1761,Z1761⟩,⟨(R u113 Z2617 113),(R Z6056 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3505,(R (R Z6818 u28 28) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R Z7088 u44 44),Z88⟩,⟨Z1208,Z4710,(R (R Z7765 u64 64) u128 128),Z1208⟩,⟨Z2041,Z5671,Z2041,Z2041⟩,⟨(R u103 Z2829 103),(R Z6267 u44 44),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4306,Z7259,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1404,Z5403,Z1404,Z1404⟩,⟨(R u45 Z2307 45),Z5757,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3035,(R Z6498 u28 28),Z3035,Z3035⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R Z4442 u106 106),(R (R Z7397 u64 64) u128 128),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨Z1553,Z5498,Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z5864,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,Z6662,Z3325,Z3325⟩⟩,⟨⟨Z1023,Z4574,(R Z7612 u44 44),Z1023⟩,⟨Z1818,Z5581,Z1818,Z1818⟩,⟨Z2662,Z6092,Z2662,Z2662⟩,⟨Z3557,Z6846,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R (R Z7162 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),Z5324,(R (R (R Z7814 u64 64) u104 104) u128 128),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z5696,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6368,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4335,Z7311,(R u14 (R u12 Z471 12) 14)⟩,⟨Z1454,Z5430,Z1454,Z1454⟩,⟨(R u109 Z2328 109),Z5782,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6540 u104 104),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z905,Z4478,(R Z7512 u28 28),Z905⟩,⟨(R u93 Z1594 93),Z5518,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),Z5978,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3375,(R (R Z6747 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u93 Z1076 93),Z4608,(R (R Z7652 u88 88) u104 104),(R u93 Z1076 93)⟩,⟨Z1852,Z5604,Z1852,Z1852⟩,⟨Z2678,(R Z6138 u104 104),Z2678,Z2678⟩,⟨Z3596,Z6872,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,Z6887,(R u1 Z4 1)⟩,⟨Z1095,Z4615,(R (R Z7661 u88 88) u104 104),Z1095⟩,⟨Z1860,(R Z5610 u106 106),Z1860,Z1860⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6156,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z139,Z3855,(R Z7177 u28 28),Z139⟩,⟨Z1304,Z5331,(R (R Z7839 u64 64) u128 128),Z1304⟩,⟨(R Z2158 u44 44),Z5701,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2928 113),Z6390,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4349,Z7318,(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1464 u76 76),(R Z5436 u106 106),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5796 u106 106),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3080,Z6556,Z3080,Z3080⟩⟩,⟨⟨Z923,Z4493,(R (R (R Z7521 u28 28) u64 64) u128 128),Z923⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5523,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),Z5990,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3403,(R Z6756 u104 104),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R Z6952 u44 44),(R u65 Z29 65)⟩,⟨Z1148,(R Z4666 u106 106),(R Z7699 u28 28),Z1148⟩,⟨Z1928,(R Z5637 u106 106),Z1928,Z1928⟩,⟨(R u118 Z2777 118),(R Z6202 u104 104),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u14 Z255 14),Z3881,(R Z7215 u88 88),(R u14 Z255 14)⟩,⟨Z1353,Z5359,Z1353,Z1353⟩,⟨Z2224,Z5721,Z2224,Z2224⟩,⟨Z2985,Z6426,Z2985,Z2985⟩⟩,⟨⟨Z558,Z4382,(R Z7344 u28 28),Z558⟩,⟨(R u93 Z1490 93),Z5458,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5814,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6594,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z960,(R Z4527 u106 106),(R Z7549 u44 44),Z960⟩,⟨Z1723,(R Z5544 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2590 49),(R (R Z6027 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3464,(R Z6799 u44 44),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7046 u44 44),(R u65 Z62 65)⟩,⟨Z1193,Z4696,(R (R Z7741 u44 44) u104 104),Z1193⟩,⟨(R u103 Z2019 103),Z5657,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2815,Z6244,Z2815,Z2815⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4280,(R Z7242 u28 28),(R (R Z323 u8 8) u39 39)⟩,⟨Z1388,Z5381,Z1388,Z1388⟩,⟨(R (R Z2291 u76 76) u106 106),Z5744,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3011,(R (R Z6464 u88 88) u104 104),Z3011,Z3011⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4415,(R (R Z7370 u44 44) u104 104),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5476,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5852 u106 106),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3255,(R (R (R Z6628 u64 64) u104 104) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z995,Z4552,(R (R (R Z7587 u28 28) u64 64) u128 128),Z995⟩,⟨(R Z1787 u39 39),(R Z5570 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2647,Z6066,Z2647,Z2647⟩,⟨Z3531,(R (R (R Z6828 u64 64) u88 88) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3773,(R (R Z7094 u64 64) u128 128),(R u1 Z99 1)⟩,⟨Z1219,Z4726,(R (R (R Z7775 u64 64) u104 104) u128 128),Z1219⟩,⟨(R (R Z2052 u8 8) u39 39),Z5677,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2835,(R (R Z6290 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z434 65),Z4316,(R (R (R Z7271 u64 64) u104 104) u128 128),(R u65 Z434 65)⟩,⟨Z1410,Z5410,Z1410,Z1410⟩,⟨(R u109 Z2316 109),(R Z5770 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,(R (R Z6508 u28 28) u44 44),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4451,(R Z7494 u44 44),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),Z5505,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z5870,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3335,(R (R Z6672 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z1031,Z4586,(R (R (R Z7635 u28 28) u88 88) u104 104),Z1031⟩,⟨Z1825,Z5586,Z1825,Z1825⟩,⟨Z2667,Z6106,Z2667,Z2667⟩,⟨Z3570,(R (R Z6855 u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R Z6906 u28 28),(R u1 Z14 1)⟩,⟨Z1116,Z4620,(R (R Z7670 u44 44) u88 88),Z1116⟩,⟨(R Z1867 u104 104),Z5616,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u118 Z2762 118),Z6171,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R u72 Z173 72),Z3861,(R Z7181 u44 44),(R u72 Z173 72)⟩,⟨(R Z1328 u28 28),Z5337,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2162 u44 44),Z5707,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2946,(R Z6402 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4354,Z7323,(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1470 29),Z5441,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),(R Z5800 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3087,Z6564,Z3087,Z3087⟩⟩,⟨⟨Z930,Z4502,Z7527,Z930⟩,⟨(R u80 Z1638 80),Z5529,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2556 113),(R Z5998 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3436,(R (R Z6763 u64 64) u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R (R (R Z6991 u28 28) u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1155,(R Z4671 u106 106),(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),Z1155⟩,⟨Z1946,Z5641,Z1946,Z1946⟩,⟨(R u118 Z2781 118),(R Z6208 u44 44),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u14 Z267 14),Z3885,Z7221,(R u14 Z267 14)⟩,⟨Z1357,(R Z5366 u106 106),Z1357,Z1357⟩,⟨Z2235,(R Z5732 u106 106),Z2235,Z2235⟩,⟨Z2994,Z6438,Z2994,Z2994⟩⟩,⟨⟨(R Z562 u76 76),Z4387,(R Z7349 u28 28),(R Z562 u76 76)⟩,⟨(R u93 Z1494 93),Z5462,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5839 u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6600 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z969,Z4534,Z7555,Z969⟩,⟨Z1735,Z5548,Z1735,Z1735⟩,⟨(R u113 Z2604 113),Z6034,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3489,(R Z6807 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,Z7064,(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),Z4702,(R (R (R Z7747 u64 64) u104 104) u128 128),(R Z1198 u88 88)⟩,⟨(R u103 Z2023 103),Z5662,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2819 103),Z6254,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4294,Z7248,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1393,Z5387,Z1393,Z1393⟩,⟨(R u45 Z2297 45),Z5749,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3028,(R Z6480 u88 88),Z3028,Z3028⟩⟩,⟨⟨(R u15 Z741 15),Z4420,(R Z7379 u44 44),(R u15 Z741 15)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5490 u106 106),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2497 49),Z5856,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3261 u128 128),(R Z6644 u44 44),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1002,(R Z4563 u106 106),(R Z7598 u44 44),Z1002⟩,⟨(R u103 Z1796 103),Z5574,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2651,(R Z6074 u44 44),Z2651,Z2651⟩,⟨Z3540,(R (R Z6832 u28 28) u44 44),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3799,(R Z7129 u104 104),(R u1 Z103 1)⟩,⟨(R Z1227 u8 8),Z5313,(R (R Z7786 u64 64) u128 128),(R Z1227 u8 8)⟩,⟨(R Z2056 u8 8),(R Z5688 u106 106),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2850,(R Z6354 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z447 65),Z4322,(R (R Z7282 u64 64) u128 128),(R u65 Z447 65)⟩,⟨Z1441,Z5415,Z1441,Z1441⟩,⟨(R u109 Z2320 109),Z5774,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3047,(R Z6520 u28 28),Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4462,(R (R Z7501 u28 28) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),Z5510,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z5956,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3351,Z6696,Z3351,Z3351⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4594 u106 106),(R (R Z7641 u28 28) u88 88),(R Z1038 u88 88)⟩,⟨Z1834,Z5593,Z1834,Z1834⟩,⟨Z2671,(R Z6124 u88 88),Z2671,Z2671⟩,⟨Z3577,(R Z6861 u104 104),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z6918,(R u65 Z21 65)⟩,⟨(R Z1120 u54 54),(R Z4652 u106 106),(R (R (R Z7687 u64 64) u88 88) u128 128),(R Z1120 u54 54)⟩,⟨(R u45 Z1879 45),Z5621,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u118 Z2769 118),Z6184,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u72 Z186 72),Z3873,(R Z7203 u88 88),(R u72 Z186 72)⟩,⟨Z1335,Z5347,Z1335,Z1335⟩,⟨(R Z2212 u44 44),Z5712,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2962,Z6410,Z2962,Z2962⟩⟩,⟨⟨(R u12 Z516 12),Z4364,(R (R Z7331 u64 64) u128 128),(R u12 Z516 12)⟩,⟨(R u29 Z1477 29),Z5448,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),Z5805,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3094,(R Z6570 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z934,Z4512,(R Z7532 u44 44),Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5535 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z6006,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3452,Z6770,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,Z7003,(R u1 Z38 1)⟩,⟨Z1165,Z4680,(R (R (R Z7722 u28 28) u64 64) u128 128),Z1165⟩,⟨(R u118 Z1956 118),Z5645,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2785 118),Z6220,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u72 Z285 72),Z4256,(R (R Z7231 u44 44) u88 88),(R u72 Z285 72)⟩,⟨Z1375,Z5371,Z1375,Z1375⟩,⟨Z2239,(R Z5736 u106 106),Z2239,Z2239⟩,⟨(R Z2998 u106 106),(R (R Z6446 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4400,(R Z7354 u104 104),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1498 93),Z5467,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5843 u106 106),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3181 u64 64),(R Z6608 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z984,Z4539,(R (R Z7571 u44 44) u88 88),Z984⟩,⟨Z1751,Z5553,Z1751,Z1751⟩,⟨(R u113 Z2614 113),Z6046,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3498,(R Z6811 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R Z7084 u28 28),(R u65 Z70 65)⟩,⟨Z1203,Z4706,(R (R (R Z7753 u44 44) u64 64) u128 128),Z1203⟩,⟨(R (R u103 Z2027 103) u104 104),Z5667,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2823 103),(R Z6262 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u72 Z380 72),Z4300,Z7254,(R u72 Z380 72)⟩,⟨Z1400,(R Z5400 u106 106),Z1400,Z1400⟩,⟨(R u45 Z2302 45),(R Z5754 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3032,(R (R (R Z6492 u64 64) u88 88) u128 128),Z3032,Z3032⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4433,Z7392,(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1531 93),Z5495,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z5861,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,(R (R (R Z6652 u44 44) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z1017,Z4568,(R Z7606 u104 104),Z1017⟩,⟨(R u103 Z1809 103),Z5578,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2659,Z6086,Z2659,Z2659⟩,⟨Z3547,(R Z6840 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,(R Z7148 u104 104),(R u65 Z117 65)⟩,⟨(R u29 Z1267 29),(R Z5320 u106 106),(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),(R u29 Z1267 29)⟩,⟨(R u45 Z2096 45),Z5693,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2864 u54 54) u64 64),Z6362,(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨(R u14 Z465 14),Z4330,(R Z7308 u88 88),(R u14 Z465 14)⟩,⟨Z1448,(R Z5424 u106 106),Z1448,Z1448⟩,⟨(R u109 Z2324 109),Z5779,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,Z6534,Z3051,Z3051⟩⟩,⟨⟨Z896,Z4470,(R Z7506 u88 88),Z896⟩,⟨(R u93 Z1583 93),Z5515,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),Z5968,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3359,(R (R Z6712 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u29 Z1044 29),Z4603,(R (R Z7645 u44 44) u88 88),(R u29 Z1044 29)⟩,⟨Z1846,(R Z5601 u106 106),Z1846,Z1846⟩,⟨Z2675,Z6132,Z2675,Z2675⟩,⟨Z3593,(R Z6866 u44 44),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R Z6947 u88 88),(R u65 Z25 65)⟩,⟨(R u118 Z1139 118),(R Z4659 u106 106),(R Z7691 u28 28),(R u118 Z1139 118)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5633 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u118 Z2773 118),(R Z6192 u28 28),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3877,(R Z7208 u44 44),(R u65 Z221 65)⟩,⟨Z1346,Z5354,Z1346,Z1346⟩,⟨Z2219,Z5716,Z2219,Z2219⟩,⟨Z2973,(R Z6418 u104 104),Z2973,Z2973⟩⟩,⟨⟨(R u12 Z522 12),Z4374,(R Z7339 u88 88),(R u12 Z522 12)⟩,⟨(R u93 Z1486 93),Z5452,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),Z5809,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3101 u128 128),Z6580,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z943,Z4516,(R (R Z7538 u64 64) u128 128),Z943⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5539,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2586 49),Z6020,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3458,(R (R Z6778 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R (R (R Z7021 u44 44) u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1172,Z4691,(R Z7733 u104 104),Z1172⟩,⟨(R u118 Z1969 118),Z5651,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2794,(R (R Z6230 u64 64) u128 128),Z2794,Z2794⟩⟩,⟨⟨(R Z298 u78 78),Z4270,(R Z7238 u28 28),(R Z298 u78 78)⟩,⟨(R Z1382 u28 28),Z5376,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2274,Z5740,Z2274,Z2274⟩,⟨Z3005,(R Z6456 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4406,(R (R Z7361 u64 64) u128 128),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1502 29),Z5471,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5847 u106 106),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R Z3233 u64 64),(R Z6620 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z989,Z4547,(R (R Z7580 u28 28) u104 104),Z989⟩,⟨(R Z1762 u106 106),Z5558,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2626,(R Z6058 u28 28),Z2626,Z2626⟩,⟨Z3506,(R Z6819 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,Z7089,(R u1 Z89 1)⟩,⟨Z1210,Z4712,(R (R Z7768 u64 64) u128 128),Z1210⟩,⟨Z2042,(R Z5673 u106 106),Z2042,Z2042⟩,⟨(R u103 Z2830 103),(R Z6268 u44 44),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4310,(R (R Z7264 u64 64) u128 128),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1406,Z5405,Z1406,Z1406⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5758,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3037,(R Z6500 u28 28),Z3037,Z3037⟩⟩,⟨⟨Z830,Z4446,(R Z7489 u88 88),Z830⟩,⟨(R u29 Z1554 29),Z5499,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z5865,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,Z6664,Z3326,Z3326⟩⟩,⟨⟨Z1024,Z4576,(R (R (R Z7617 u44 44) u64 64) u128 128),Z1024⟩,⟨Z1819,Z5582,Z1819,Z1819⟩,⟨Z2663,Z6094,Z2663,Z2663⟩,⟨Z3563,(R (R Z6847 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R (R Z7169 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),Z5326,(R (R (R Z7817 u64 64) u104 104) u128 128),(R u93 Z1287 93)⟩,⟨(R Z2133 u106 106),Z5697,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2893,(R Z6374 u44 44),Z2893,Z2893⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4342 u106 106),(R Z7313 u44 44),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1457,Z5431,Z1457,Z1457⟩,⟨Z2329,Z5784,Z2329,Z2329⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6542 u44 44),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z906,(R Z4486 u106 106),(R Z7513 u28 28),Z906⟩,⟨(R Z1604 u79 79),Z5519,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2532 49),Z5980,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3382,Z6748,Z3382,Z3382⟩⟩,⟨⟨(R u93 Z1077 93),Z4609,(R (R Z7653 u44 44) u88 88),(R u93 Z1077 93)⟩,⟨Z1853,Z5605,Z1853,Z1853⟩,⟨Z2679,(R Z6140 u104 104),Z2679,Z2679⟩,⟨Z3613,(R (R Z6873 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R (R Z6900 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z1096,Z4616,(R (R Z7663 u88 88) u104 104),Z1096⟩,⟨Z1864,Z5612,Z1864,Z1864⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6162,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z141,Z3857,Z7178,Z141⟩,⟨Z1307,(R Z5333 u106 106),(R (R Z7842 u64 64) u128 128),Z1307⟩,⟨(R Z2159 u44 44),Z5702,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2933 113),Z6394,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4350,(R (R Z7319 u64 64) u128 128),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R Z1465 u76 76),Z5437,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2334 45),(R Z5797 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3081,Z6558,Z3081,Z3081⟩⟩,⟨⟨Z926,Z4494,Z7522,Z926⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5525 u106 106),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z5992,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3432,(R Z6757 u44 44),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3679,Z6953,(R u65 Z30 65)⟩,⟨Z1149,(R Z4667 u106 106),(R (R (R Z7704 u28 28) u64 64) u128 128),Z1149⟩,⟨Z1931,Z5638,Z1931,Z1931⟩,⟨(R u118 Z2778 118),(R Z6204 u104 104),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u14 Z256 14),Z3882,(R Z7216 u28 28),(R u14 Z256 14)⟩,⟨Z1354,Z5361,Z1354,Z1354⟩,⟨Z2225,Z5722,Z2225,Z2225⟩,⟨Z2987,Z6428,Z2987,Z2987⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4383,(R (R Z7345 u28 28) u104 104),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1491 93),Z5459,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z5815,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6596,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z962,(R Z4528 u106 106),(R Z7550 u44 44),Z962⟩,⟨Z1729,Z5545,Z1729,Z1729⟩,⟨(R u49 Z2591 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3465,Z6800,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,Z7054,(R u65 Z63 65)⟩,⟨(R Z1195 u88 88),Z4698,(R Z7742 u104 104),(R Z1195 u88 88)⟩,⟨(R u103 Z2020 103),Z5658,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2816 103),(R Z6246 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4288 u106 106),(R Z7244 u28 28),(R u72 Z329 72)⟩,⟨Z1390,(R Z5383 u106 106),Z1390,Z1390⟩,⟨(R (R Z2292 u76 76) u106 106),Z5745,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3018,(R (R Z6468 u44 44) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4416,(R Z7371 u104 104),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1507 29),Z5478,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),Z5853,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3258 u128 128),(R Z6630 u44 44),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z996,Z4553,(R Z7589 u104 104),Z996⟩,⟨(R Z1788 u39 39),(R Z5571 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2648,Z6068,Z2648,Z2648⟩,⟨Z3533,(R Z6829 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R (R Z7106 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R Z1224 u8 8),Z4730,(R Z7776 u44 44),(R Z1224 u8 8)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5678,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2840,(R (R Z6292 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),Z4317,(R Z7272 u44 44),(R u65 Z440 65)⟩,⟨Z1411,Z5411,Z1411,Z1411⟩,⟨(R u109 Z2317 109),(R Z5771 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,(R Z6510 u28 28),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4452,Z7495,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5507,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2516 113),Z5871,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3337,Z6690,Z3337,Z3337⟩⟩,⟨⟨Z1035,Z4587,(R (R (R Z7636 u28 28) u44 44) u88 88),Z1035⟩,⟨Z1828,Z5587,Z1828,Z1828⟩,⟨Z2668,Z6114,Z2668,Z2668⟩,⟨Z3572,(R (R Z6856 u44 44) u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z6907,(R u1 Z18 1)⟩,⟨(R Z1117 u54 54),(R Z4649 u106 106),(R (R (R (R Z7672 u44 44) u64 64) u88 88) u128 128),(R Z1117 u54 54)⟩,⟨(R Z1869 u104 104),(R Z5618 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u118 Z2763 118),Z6178,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u72 Z174 72),Z3864,Z7182,(R u72 Z174 72)⟩,⟨(R Z1329 u28 28),Z5338,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2189,Z5708,Z2189,Z2189⟩,⟨Z2949,(R Z6404 u88 88),Z2949,Z2949⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4358,(R Z7325 u44 44),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1472 29),Z5442,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5801 u106 106),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3088,(R (R Z6566 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z931,Z4506,Z7528,Z931⟩,⟨(R u80 Z1644 80),Z5530,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2557 113),(R Z6000 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3437,Z6766,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3694,(R Z6994 u44 44),Z35⟩,⟨Z1158,(R Z4672 u106 106),(R (R Z7712 u28 28) u44 44),Z1158⟩,⟨(R Z1947 u54 54),Z5642,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u118 Z2782 118),Z6210,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R Z270 u8 8),Z3886,Z7224,(R Z270 u8 8)⟩,⟨Z1358,Z5367,Z1358,Z1358⟩,⟨Z2236,(R Z5733 u106 106),Z2236,Z2236⟩,⟨(R Z2995 u106 106),Z6440,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4388,(R Z7351 u28 28),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1495 93),Z5463,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),(R Z5840 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6602 u44 44) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z979,Z4535,(R (R Z7556 u64 64) u128 128),Z979⟩,⟨Z1736,Z5549,Z1736,Z1736⟩,⟨(R u113 Z2605 113),Z6035,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3491,Z6808,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R (R Z7067 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),Z4703,(R Z7748 u44 44),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5663,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2820,Z6256,Z2820,Z2820⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4295,(R Z7249 u104 104),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1394,Z5388,Z1394,Z1394⟩,⟨(R u45 Z2298 45),Z5750,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3029,(R Z6484 u88 88),Z3029,Z3029⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4422,(R Z7381 u44 44),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1527 93),(R Z5492 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2498 49),Z5857,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3263,(R Z6648 u44 44),Z3263,Z3263⟩⟩,⟨⟨Z1005,(R Z4564 u106 106),Z7599,Z1005⟩,⟨(R u103 Z1797 103),Z5575,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2652,(R Z6076 u44 44),Z2652,Z2652⟩,⟨Z3542,(R Z6833 u28 28),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R (R Z7136 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1254,Z5315,(R (R Z7796 u64 64) u128 128),Z1254⟩,⟨Z2083,(R Z5689 u106 106),Z2083,Z2083⟩,⟨Z2859,(R Z6356 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z455,Z4326,(R (R Z7291 u64 64) u128 128),Z455⟩,⟨Z1443,Z5417,Z1443,Z1443⟩,⟨(R u109 Z2321 109),Z5775,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3048,(R Z6524 u28 28),Z3048,Z3048⟩⟩,⟨⟨Z883,Z4463,(R Z7502 u88 88),Z883⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5511,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2521 113),Z5958,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3352,(R (R Z6700 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4595 u106 106),(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),(R Z1040 u88 88)⟩,⟨Z1837,Z5596,Z1837,Z1837⟩,⟨Z2672,(R Z6126 u28 28),Z2672,Z2672⟩,⟨Z3578,(R (R (R Z6862 u64 64) u104 104) u128 128),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z6921 u28 28),(R u65 Z22 65)⟩,⟨(R Z1121 u54 54),(R Z4654 u106 106),(R Z7688 u28 28),(R Z1121 u54 54)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5623,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u118 Z2770 118),(R Z6186 u88 88),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R Z191 u76 76),Z3874,(R Z7204 u28 28),(R Z191 u76 76)⟩,⟨Z1336,Z5349,Z1336,Z1336⟩,⟨(R Z2213 u44 44),Z5713,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2964,Z6412,Z2964,Z2964⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4366,(R (R Z7332 u28 28) u88 88),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5449,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2363 109),Z5806,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3098,(R Z6572 u104 104),Z3098,Z3098⟩⟩,⟨⟨Z936,Z4513,Z7533,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5536,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),Z6008,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3454,(R Z6771 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R (R Z7008 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1167,Z4683,(R (R (R Z7729 u28 28) u64 64) u128 128),Z1167⟩,⟨Z1957,Z5646,Z1957,Z1957⟩,⟨(R u118 Z2786 118),Z6222,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u72 Z286 72),Z4258,(R Z7234 u88 88),(R u72 Z286 72)⟩,⟨Z1376,Z5372,Z1376,Z1376⟩,⟨Z2240,(R Z5737 u106 106),Z2240,Z2240⟩,⟨Z2999,(R (R Z6448 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4402,(R Z7355 u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1499 93),Z5468,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5844 u106 106),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R (R Z3182 u54 54) u64 64),(R Z6614 u104 104),(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨Z985,Z4542,(R Z7572 u88 88),Z985⟩,⟨(R Z1759 u106 106),Z5554,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2615 113),Z6050,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3500,Z6812,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,Z7085,(R u65 Z71 65)⟩,⟨Z1205,Z4707,Z7757,Z1205⟩,⟨(R (R u103 Z2028 103) u104 104),Z5668,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2827 103),(R Z6264 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4302,(R (R Z7256 u64 64) u128 128),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1401,(R Z5401 u106 106),Z1401,Z1401⟩,⟨(R u45 Z2304 45),Z5755,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3033,(R Z6494 u28 28),Z3033,Z3033⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4434,(R (R Z7394 u64 64) u128 128),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1533 93),Z5496,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),Z5862,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3320,Z6658,Z3320,Z3320⟩⟩,⟨⟨Z1018,Z4569,(R Z7608 u104 104),Z1018⟩,⟨(R u103 Z1810 103),Z5579,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2660,Z6088,Z2660,Z2660⟩,⟨Z3551,(R Z6841 u44 44),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,(R (R (R Z7151 u64 64) u104 104) u128 128),(R u65 Z118 65)⟩,⟨Z1278,Z5322,(R Z7806 u104 104),Z1278⟩,⟨(R u109 Z2121 109),Z5694,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2865 u64 64),Z6364,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u14 Z466 14),Z4331,(R Z7309 u28 28),(R u14 Z466 14)⟩,⟨Z1450,Z5426,Z1450,Z1450⟩,⟨(R u109 Z2325 109),Z5780,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,Z6536,Z3052,Z3052⟩⟩,⟨⟨Z900,Z4474,(R Z7508 u88 88),Z900⟩,⟨(R u93 Z1590 93),Z5516,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z5974,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3372,(R Z6724 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u29 Z1057 29),Z4604,(R Z7646 u88 88),(R u29 Z1057 29)⟩,⟨Z1847,Z5602,Z1847,Z1847⟩,⟨Z2676,Z6134,Z2676,Z2676⟩,⟨Z3594,(R (R (R Z6868 u44 44) u64 64) u128 128),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R Z6948 u28 28),(R u65 Z26 65)⟩,⟨(R u118 Z1140 118),(R Z4660 u106 106),(R Z7695 u28 28),(R u118 Z1140 118)⟩,⟨(R u109 Z1917 109),(R Z5634 u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u118 Z2774 118),Z6194,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,Z7212,(R u65 Z232 65)⟩,⟨Z1347,(R Z5356 u106 106),Z1347,Z1347⟩,⟨Z2220,(R Z5718 u106 106),Z2220,Z2220⟩,⟨Z2976,(R Z6420 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z524 15),Z4376,(R Z7341 u88 88),(R u15 Z524 15)⟩,⟨(R u93 Z1487 93),Z5453,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5810,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R Z3103 u128 128),Z6586,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z954,Z4519,(R (R (R Z7545 u64 64) u104 104) u128 128),Z954⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5540,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),Z6022,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3460,(R Z6794 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R (R Z7026 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1187,Z4692,(R Z7734 u44 44),Z1187⟩,⟨(R Z1972 u104 104),Z5652,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2796,(R (R Z6232 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z300,Z4274,(R Z7239 u28 28),Z300⟩,⟨(R Z1383 u28 28),Z5377,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2276,Z5741,Z2276,Z2276⟩,⟨Z3006,(R Z6458 u88 88),Z3006,Z3006⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4408,(R Z7362 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5472,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5848 u106 106),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R Z3234 u64 64),(R Z6622 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z990,Z4548,(R (R Z7581 u28 28) u44 44),Z990⟩,⟨(R Z1763 u106 106),(R Z5566 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2628,(R Z6060 u28 28),Z2628,Z2628⟩,⟨Z3508,(R (R Z6821 u88 88) u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,Z7091,(R u1 Z90 1)⟩,⟨Z1212,Z4716,(R (R Z7769 u44 44) u104 104),Z1212⟩,⟨Z2044,Z5674,Z2044,Z2044⟩,⟨Z2831,Z6270,Z2831,Z2831⟩⟩,⟨⟨Z406,Z4312,(R (R Z7265 u44 44) u104 104),Z406⟩,⟨Z1407,Z5407,Z1407,Z1407⟩,⟨(R u109 Z2313 109),Z5760,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,(R (R Z6502 u28 28) u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4447,(R Z7490 u28 28),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z5500,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z5866,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,Z6666,Z3327,Z3327⟩⟩,⟨⟨Z1025,Z4578,(R (R Z7622 u64 64) u128 128),Z1025⟩,⟨Z1821,Z5583,Z1821,Z1821⟩,⟨Z2664,Z6096,Z2664,Z2664⟩,⟨Z3564,(R Z6848 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,Z7174,(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),Z5328,(R (R (R Z7822 u44 44) u64 64) u128 128),(R u93 Z1292 93)⟩,⟨Z2144,Z5698,Z2144,Z2144⟩,⟨(R u49 Z2895 49),Z6378,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4343 u106 106),Z7314,(R u12 Z475 12)⟩,⟨(R Z1460 u76 76),Z5432,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2330 45),Z5785,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3076 u28 28) u44 44),Z6546,(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨Z907,(R Z4487 u106 106),(R (R Z7515 u28 28) u44 44),Z907⟩,⟨Z1606,Z5520,Z1606,Z1606⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z5984 u88 88),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3384,Z6751,Z3384,Z3384⟩⟩,⟨⟨(R u93 Z1082 93),Z4610,(R Z7654 u88 88),(R u93 Z1082 93)⟩,⟨Z1854,Z5606,Z1854,Z1854⟩,⟨Z2680,(R Z6142 u44 44),Z2680,Z2680⟩,⟨Z3614,(R (R Z6880 u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3620,Z6903,(R u1 Z11 1)⟩,⟨Z1106,Z4618,(R (R (R (R Z7666 u64 64) u88 88) u104 104) u128 128),Z1106⟩,⟨(R Z1865 u104 104),Z5613,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2719 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3858,Z7179,(R u12 Z161 12)⟩,⟨Z1316,Z5334,Z1316,Z1316⟩,⟨(R Z2160 u44 44),Z5703,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2934 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4351,(R Z7320 u88 88),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1468 29),Z5438,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),(R Z5798 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3082,Z6560,Z3082,Z3082⟩⟩,⟨⟨Z927,Z4495,(R Z7524 u44 44),Z927⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5526,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z5994,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3433,Z6758,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R (R Z6971 u28 28) u88 88),(R u65 Z31 65)⟩,⟨Z1151,(R Z4668 u106 106),(R (R (R Z7705 u28 28) u44 44) u104 104),Z1151⟩,⟨Z1937,Z5639,Z1937,Z1937⟩,⟨(R u118 Z2779 118),(R Z6206 u44 44),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u14 Z264 14),Z3883,Z7217,(R u14 Z264 14)⟩,⟨Z1355,Z5362,Z1355,Z1355⟩,⟨Z2230,Z5723,Z2230,Z2230⟩,⟨Z2990,Z6434,Z2990,Z2990⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4384,(R (R Z7346 u28 28) u44 44),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1492 93),Z5460,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5816,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6598 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z967,Z4530,(R (R (R Z7551 u44 44) u64 64) u128 128),Z967⟩,⟨Z1730,Z5546,Z1730,Z1730⟩,⟨(R u113 Z2602 113),Z6030,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3467,(R (R Z6805 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,Z7055,(R u65 Z64 65)⟩,⟨(R Z1196 u88 88),Z4699,(R Z7745 u104 104),(R Z1196 u88 88)⟩,⟨(R u103 Z2021 103),Z5660,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2817,(R Z6250 u28 28),Z2817,Z2817⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4290,(R Z7245 u28 28),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1391,Z5384,Z1391,Z1391⟩,⟨(R Z2293 u76 76),Z5747,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3023,(R Z6470 u88 88),Z3023,Z3023⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4417,(R (R (R Z7376 u64 64) u104 104) u128 128),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5488 u106 106),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2491 49),Z5854,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3259 u128 128),(R Z6632 u44 44),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z999,Z4556,(R Z7590 u44 44),Z999⟩,⟨Z1789,Z5572,Z1789,Z1789⟩,⟨Z2649,(R Z6070 u104 104),Z2649,Z2649⟩,⟨Z3536,(R Z6830 u28 28),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R (R Z7107 u28 28) u88 88),(R u1 Z101 1)⟩,⟨(R Z1225 u8 8),Z4731,(R (R (R Z7781 u44 44) u64 64) u128 128),(R Z1225 u8 8)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5679,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2846,Z6350,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z441 65),Z4318,(R Z7275 u44 44),(R u65 Z441 65)⟩,⟨Z1412,Z5412,Z1412,Z1412⟩,⟨(R u109 Z2318 109),(R Z5772 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3045,(R Z6512 u28 28),Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4454,Z7499,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),Z5508,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),(R Z5907 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3339,Z6692,Z3339,Z3339⟩⟩,⟨⟨(R Z1036 u88 88),Z4588,(R (R Z7637 u28 28) u88 88),(R Z1036 u88 88)⟩,⟨Z1830,(R Z5591 u106 106),Z1830,Z1830⟩,⟨Z2669,Z6118,Z2669,Z2669⟩,⟨Z3574,(R Z6857 u104 104),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z6910 u44 44),(R u65 Z19 65)⟩,⟨(R Z1118 u54 54),(R Z4650 u106 106),(R (R (R Z7677 u64 64) u88 88) u128 128),(R Z1118 u54 54)⟩,⟨(R Z1870 u104 104),Z5619,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u118 Z2764 118),Z6179,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u72 Z179 72),Z3866,(R (R Z7187 u64 64) u128 128),(R u72 Z179 72)⟩,⟨(R Z1330 u28 28),Z5343,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2209,(R Z5710 u106 106),Z2209,Z2209⟩,⟨Z2958,(R Z6406 u28 28),Z2958,Z2958⟩⟩,⟨⟨Z512,Z4362,Z7328,Z512⟩,⟨(R u29 Z1473 29),Z5445,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5803,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3092,(R (R Z6567 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z932,Z4507,Z7529,Z932⟩,⟨(R (R Z1654 u88 88) u128 128),Z5531,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2558 113),(R Z6002 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3439,(R Z6768 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R (R Z7000 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1160,Z4675,(R (R Z7716 u28 28) u44 44),Z1160⟩,⟨(R Z1949 u54 54),Z5643,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u118 Z2783 118),Z6212,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u72 Z276 72),Z3927,(R (R Z7227 u28 28) u88 88),(R u72 Z276 72)⟩,⟨Z1359,Z5368,Z1359,Z1359⟩,⟨Z2237,(R Z5734 u106 106),Z2237,Z2237⟩,⟨(R Z2996 u106 106),Z6442,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4394 u106 106),(R (R (R Z7352 u28 28) u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R u93 Z1496 93),Z5464,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5841 u106 106),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6604 u44 44) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z980,Z4536,(R (R Z7567 u28 28) u88 88),Z980⟩,⟨Z1737,Z5550,Z1737,Z1737⟩,⟨(R u113 Z2612 113),Z6036,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3495,Z6809,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,Z7082,(R u65 Z68 65)⟩,⟨Z1200,Z4704,(R Z7750 u44 44),Z1200⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5665 u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2821 103),Z6258,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 Z342 103),Z4296,(R Z7250 u44 44),(R u103 Z342 103)⟩,⟨Z1395,Z5389,Z1395,Z1395⟩,⟨(R u45 Z2299 45),Z5751,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3030,(R Z6488 u88 88),Z3030,Z3030⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4426,(R (R (R Z7382 u44 44) u64 64) u128 128),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1528 93),(R Z5493 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z5858,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,(R (R (R Z6650 u44 44) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z1008,Z4565,(R (R Z7604 u64 64) u128 128),Z1008⟩,⟨(R u103 Z1798 103),Z5576,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2653,Z6078,Z2653,Z2653⟩,⟨Z3545,(R Z6835 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3801,Z7139,(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),Z5317,(R (R Z7797 u44 44) u104 104),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R Z5691 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2861 u54 54) u64 64),(R Z6358 u28 28),(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨Z459,Z4327,(R (R Z7292 u64 64) u128 128),Z459⟩,⟨Z1444,Z5419,Z1444,Z1444⟩,⟨(R u109 Z2322 109),Z5777,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3049,(R Z6528 u28 28),Z3049,Z3049⟩⟩,⟨⟨Z894,Z4466,(R Z7503 u88 88),Z894⟩,⟨(R u93 Z1580 93),Z5512,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,Z5964,Z2522,Z2522⟩,⟨Z3353,(R (R Z6708 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R Z1041 u88 88),(R Z4596 u106 106),(R Z7643 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1839 u44 44),Z5597,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2673,(R Z6128 u28 28),Z2673,Z2673⟩,⟨Z3589,(R Z6863 u44 44),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R (R Z6931 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u118 Z1128 118),(R Z4655 u106 106),(R (R Z7689 u28 28) u104 104),(R u118 Z1128 118)⟩,⟨(R u109 Z1906 109),Z5624,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u118 Z2771 118),(R Z6187 u88 88),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,Z7205,(R u1 Z195 1)⟩,⟨Z1344,Z5350,Z1344,Z1344⟩,⟨(R Z2214 u44 44),Z5714,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2965,Z6414,Z2965,Z2965⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4368,(R (R Z7336 u44 44) u88 88),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1484 93),Z5450,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,Z5807,Z2382,Z2382⟩,⟨(R Z3099 u128 128),(R Z6574 u44 44),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z941,Z4514,Z7536,Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5537,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),Z6014,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3455,(R Z6772 u44 44),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R (R (R Z7015 u64 64) u104 104) u128 128),(R u1 Z40 1)⟩,⟨Z1169,Z4684,(R (R (R Z7731 u28 28) u64 64) u128 128),Z1169⟩,⟨(R u118 Z1967 118),Z5648,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2787,Z6226,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z289 72),Z4262,(R Z7235 u88 88),(R u72 Z289 72)⟩,⟨Z1380,Z5373,Z1380,Z1380⟩,⟨Z2241,Z5738,Z2241,Z2241⟩,⟨Z3002,(R (R Z6452 u28 28) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4403,Z7356,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨Z1500,Z5469,Z1500,Z1500⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5845 u106 106),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3207 u128 128),(R Z6616 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z986,Z4543,(R (R (R Z7577 u64 64) u88 88) u128 128),Z986⟩,⟨(R Z1760 u106 106),Z5555,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2616 113),Z6052,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3501,(R (R Z6817 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z87,Z3761,Z7086,Z87⟩,⟨Z1206,Z4708,(R (R Z7758 u64 64) u128 128),Z1206⟩,⟨(R u103 Z2029 103),Z5670,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2828,(R Z6266 u44 44),Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4304,(R Z7257 u104 104),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1403,(R Z5402 u106 106),Z1403,Z1403⟩,⟨(R u45 Z2306 45),Z5756,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3034,(R Z6496 u28 28),Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4441 u106 106),(R (R Z7396 u64 64) u128 128),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1535 93),Z5497,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),Z5863,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3321,Z6660,Z3321,Z3321⟩⟩,⟨⟨Z1019,Z4572,(R (R (R Z7611 u64 64) u104 104) u128 128),Z1019⟩,⟨Z1815,Z5580,Z1815,Z1815⟩,⟨Z2661,Z6090,Z2661,Z2661⟩,⟨Z3555,Z6845,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R (R (R Z7157 u44 44) u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),Z5323,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z5695,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u118 Z2867 118),Z6366,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4332,Z7310,(R u14 (R u12 Z470 12) 14)⟩,⟨Z1452,Z5428,Z1452,Z1452⟩,⟨(R u109 Z2326 109),Z5781,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3054,(R Z6538 u104 104),Z3054,Z3054⟩⟩,⟨⟨Z904,Z4477,(R (R (R Z7511 u64 64) u88 88) u128 128),Z904⟩,⟨(R u93 Z1592 93),Z5517,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),Z5976,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3373,(R Z6741 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u93 Z1070 93),Z4606,(R (R (R Z7651 u64 64) u88 88) u128 128),(R u93 Z1070 93)⟩,⟨Z1848,Z5603,Z1848,Z1848⟩,⟨Z2677,Z6136,Z2677,Z2677⟩,⟨Z3595,Z6871,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,Z6949,(R u65 Z27 65)⟩,⟨(R u118 Z1141 118),(R Z4662 u106 106),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u118 Z1141 118)⟩,⟨Z1924,(R Z5635 u106 106),Z1924,Z1924⟩,⟨(R u118 Z2775 118),Z6198,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z244,Z3879,Z7213,Z244⟩,⟨Z1348,Z5357,Z1348,Z1348⟩,⟨Z2222,Z5719,Z2222,Z2222⟩,⟨Z2979,(R Z6422 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z531 15),Z4378,(R (R (R Z7342 u64 64) u88 88) u128 128),(R u15 Z531 15)⟩,⟨(R u93 Z1488 93),Z5454,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),Z5811,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3104 u128 128),Z6588,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z957,Z4520,(R Z7546 u44 44),Z957⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5541,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),Z6024,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3462,(R Z6795 u28 28),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,Z7039,(R u1 Z44 1)⟩,⟨Z1190,Z4694,Z7739,Z1190⟩,⟨(R u103 Z2015 103),Z5653,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2802,Z6238,Z2802,Z2802⟩⟩,⟨⟨(R u15 Z314 15),Z4276,(R (R Z7240 u28 28) u104 104),(R u15 Z314 15)⟩,⟨(R Z1384 u28 28),Z5378,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2285,Z5742,Z2285,Z2285⟩,⟨Z3008,(R Z6460 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4410,Z7364,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5474 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2468 80),(R Z5849 u106 106),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3235 u64 64),(R Z6624 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z992,Z4550,(R Z7582 u28 28),Z992⟩,⟨Z1765,(R Z5567 u106 106),Z1765,Z1765⟩,⟨Z2645,Z6062,Z2645,Z2645⟩,⟨Z3527,(R (R Z6822 u44 44) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,Z7092,(R u1 Z91 1)⟩,⟨Z1214,Z4720,(R Z7770 u104 104),Z1214⟩,⟨Z2047,Z5675,Z2047,Z2047⟩,⟨(R u103 Z2832 103),Z6272,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4313,(R Z7266 u104 104),(R u1 Z408 1)⟩,⟨Z1408,Z5408,Z1408,Z1408⟩,⟨(R u109 Z2314 109),(R Z5768 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,(R (R Z6504 u28 28) u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4448,Z7491,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5501,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2513 113),Z5867,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,Z6668,Z3328,Z3328⟩⟩,⟨⟨Z1029,Z4580,(R (R Z7629 u64 64) u128 128),Z1029⟩,⟨Z1822,Z5584,Z1822,Z1822⟩,⟨Z2665,(R (R Z6100 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3566,(R Z6849 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,Z7175,(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),Z5329,(R (R (R Z7829 u44 44) u64 64) u128 128),(R u93 Z1293 93)⟩,⟨Z2156,Z5699,Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z6380,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z476 14),Z4346,Z7316,(R u14 Z476 14)⟩,⟨(R Z1462 u76 76),Z5433,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2331 45),Z5786,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z6548,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z920,Z4490,(R Z7516 u28 28),Z920⟩,⟨(R (R Z1627 u16 16) u28 28),Z5521,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2550 113),(R Z5986 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3385,Z6754,Z3385,Z3385⟩⟩,⟨⟨(R u93 Z1083 93),Z4612,(R (R (R Z7659 u64 64) u88 88) u128 128),(R u93 Z1083 93)⟩,⟨Z1858,Z5607,Z1858,Z1858⟩,⟨Z2681,Z6146,Z2681,Z2681⟩,⟨Z3615,(R (R Z6882 u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39755 ok39755)
