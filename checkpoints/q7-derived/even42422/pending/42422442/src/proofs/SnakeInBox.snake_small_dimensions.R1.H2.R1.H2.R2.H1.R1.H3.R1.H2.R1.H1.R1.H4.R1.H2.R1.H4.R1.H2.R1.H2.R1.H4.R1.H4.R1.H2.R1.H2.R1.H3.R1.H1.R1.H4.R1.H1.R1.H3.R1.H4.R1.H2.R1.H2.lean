import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s41020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 891803990382641190) (lf 57349)) (node (lf 57727649128485) (lf 963880282359513160) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166964805) (lf 7896125297933001785398) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117020815994978472) (lf 972878683709308936) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 11342520455) (lf 3482023) (lf 114361557975108) (lf 11342520455)) (node (lf 855780147877691534) (lf 7379508363183486566428) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449747471) (lf 698136016963354636) (lf 7449747471) (lf 7449747471)) (node (lf 66528306159669) (lf 7969930265536739541004) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1543675923) (lf 783718705078321192) (lf 1153052359779008582) (lf 1543675923)) (node (lf 135802102669491) (lf 7527172394363048755240) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288983) (lf 972867689868099620) (lf 6510288983) (lf 6510288983)) (node (lf 136905775554745) (lf 1044916484390125588) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 19193315342) (lf 1008913530592428078) (lf 19193315342) (lf 19193315342)) (node (lf 12685058205) (lf 7379517380278345973806) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 1107999867945271376) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 1153051257046138902) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3342661) (lf 9002983976757023670310) (lf 1335443)) (node (lf 1044936279962468488) (lf 1117004865827602499) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933703852041) (lf 8265060184905422045248) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726061) (lf 8707754990291166740488) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155085) (lf 3219847) (lf 1071984267011932264) (lf 1155085)) (node (lf 11215908654132681343016) (lf 8265006121918684200988) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709085556937) (lf 698139315632504846) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641205941) (lf 738668408778031118) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516339626131) (lf 1144006675268616232) (lf 1153049062452035672) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 7379481350381815316524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454570696) (lf 1107976778201088038) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1040507) (lf 8560226080294565445652) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 1008913530995081268) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 9371846805035894243374) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 1099009161364930670) (lf 7315693605) (lf 7315693605)) (node (lf 3522841) (lf 140748494602276) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074084997) (lf 3408215) (lf 108856349327408) (lf 11074084997)) (node (lf 33538393350181) (lf 1144037463741677664) (lf 33538393350181) (lf 33538393350181)) (node (lf 1044949476249747592) (lf 9371954905720602493000) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 140203773452463) (lf 8781713103371979554824) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10537246853) (lf 878296495806578716) (lf 1071971067906097220) (lf 10537246853)) (node (lf 11363716799950764785700) (lf 9371954881531346681884) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16376332498) (lf 738675560972320788) (lf 16376332498) (lf 16376332498)) (node (lf 140204444672243) (lf 936849887092932622) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 47832446984211) (lf 963864884028997667) (lf 47832446984211) (lf 47832446984211)) (node (lf 1116998273120764072) (lf 8264961094718503436332) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 15101321431) (lf 114361558589520) (lf 15101321431) (lf 15101321431)) (node (lf 141304358953183) (lf 101165136478230) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8412526040113757855906) (lf 963877534855512118) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17248559295) (lf 9371765743541136310324) (lf 17248559295) (lf 17248559295)) (node (lf 7449927751) (lf 7674521149379438624776) (lf 7449927751) (lf 7449927751)) (node (lf 3260709) (lf 8560181053094384680996) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 140751447654448) (lf 9597689991)) (node (lf 1062952877763674276) (lf 7527046286976412385308) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947140) (lf 698139315229851656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047094321) (lf 891789696731316236) (lf 7047094321) (lf 7047094321))) (node (node (lf 385039) (lf 918841536836894748) (lf 8707800060372300988486) (lf 385039)) (node (lf 9002857885867424759956) (lf 7895990182247599030312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 101165137092630) (lf 122610110881991) (lf 122610110881991)) (node (lf 9372063017957968363734) (lf 9076861011850404134926) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1261056275651919880) (lf 864786796906020910) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564827) (lf 9371864818334892130348) (lf 1564827) (lf 1564827)) (node (lf 17248821465) (lf 135250333057092) (lf 17248821465) (lf 17248821465)) (node (lf 17249018049) (lf 1044917583901917206) (lf 17249018049) (lf 17249018049))) (node (node (lf 127004935774343) (lf 963875879145439267) (lf 127004935774343) (lf 127004935774343)) (node (lf 11953940559313576148996) (lf 8265105214304626065460) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 7969741112153366380552) (lf 1908841) (lf 1908841)) (node (lf 3506479) (lf 9076861023945032040484) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 140748628983846) (lf 1106053)) (node (lf 92919941079177) (lf 1008916274136809539) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874311) (lf 8265105215404137693238) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 140749837500424) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261111941) (lf 3162487) (lf 17181376580) (lf 110512261111941)) (node (lf 1071961176664227982) (lf 9150395794262824747036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1504262754050588686) (lf 747682759690207244) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 1675405039932162100) (lf 1153035863212032012) (lf 1675405039932162100) (lf 1675405039932162100))) (node (node (lf 10134659219) (lf 864783498371137576) (lf 9002983999846767853648) (lf 10134659219)) (node (lf 101717107859607) (lf 7896125290236420390952) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288969) (lf 1107975678689460260) (lf 6510288969) (lf 6510288969)) (node (lf 136905775456441) (lf 972878684514615316) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1581213) (lf 1144009971319988270) (lf 1581213) (lf 1581213)) (node (lf 1548445) (lf 9150404811357684154414) (lf 1548445) (lf 1548445)) (node (lf 1892515) (lf 1071975468972752984) (lf 1892515) (lf 1892515)) (node (lf 3227913) (lf 7674593222366639472676) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3293511) (lf 1153052357631524902) (lf 872488965)) (node (lf 3020251147) (lf 1144026468625399884) (lf 3020251147) (lf 3020251147)) (node (lf 119311039013063) (lf 9150548936441364922432) (lf 119311039013063) (lf 119311039013063)) (node (lf 130307497500845) (lf 8560226073697495678984) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 24740957888517) (lf 3408255) (lf 140753461772398) (lf 24740957888517)) (node (lf 7717969971) (lf 7896107269240841109532) (lf 7717969971) (lf 7717969971)) (node (lf 123159329734856) (lf 85221681004558) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007221) (lf 8560027918612425900046) (lf 2007221) (lf 2007221))) (node (node (lf 10537312389) (lf 878300894926897196) (lf 1153052360986968152) (lf 10537312389)) (node (lf 136901614297269) (lf 6715425585324827770924) (lf 136901614297269) (lf 136901614297269)) (node (lf 680011) (lf 10402431024) (lf 680011) (lf 680011)) (node (lf 16443613373) (lf 9076861015148939018260) (lf 16443613373) (lf 16443613373))) (node (node (lf 88255274378863047984037892) (lf 1144013272338382900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325175) (lf 9371864819434403758126) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 7674485120582419595272) (lf 15906709733) (lf 15906709733)) (node (lf 3473693) (lf 1044936279626416164) (lf 3473693) (lf 3473693)))) (node (node (node (lf 738671712145571973) (lf 3539287) (lf 17180426288) (lf 738671712145571973)) (node (lf 59926403915789) (lf 6420223628153316507676) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 9371909871923351961676) (lf 1663051) (lf 1663051)) (node (lf 139654017663150) (lf 6051171644292049518604) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 13758603405) (lf 878297595318222876) (lf 1044953867785797700) (lf 13758603405)) (node (lf 101716973740197) (lf 6715389554328785485864) (lf 101716973740197) (lf 101716973740197)) (node (lf 16376332436) (lf 85222083821588) (lf 16376332436) (lf 16376332436)) (node (lf 140204444672215) (lf 972855590743736334) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782145159) (lf 1008900885470511148) (lf 118209782145159) (lf 118209782145159)) (node (lf 1007677) (lf 7527136367765052981292) (lf 1007677) (lf 1007677)) (node (lf 1843297) (lf 130854233006190) (lf 1843297) (lf 1843297)) (node (lf 1153061708850118878) (lf 1107967979624464406) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1368103) (lf 1008913531129298998) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 8265006135112823734324) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 828752500516749320) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 7969930278730879074340) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3195235) (lf 1108004263508508720) (lf 10134610055)) (node (lf 1433647) (lf 9371720694350722990108) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 85221278351368) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1657385143260282928) (lf 101164465553420) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 9597722761) (lf 1008892084880957468) (lf 1153035867104346182) (lf 9597722761)) (node (lf 1499191) (lf 7084360464600666636328) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 972862741730230294) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372063017957162926262) (lf 675621311187435540) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 153937533632520) (lf 900815593925050414) (lf 153937533632520) (lf 153937533632520)) (node (lf 855787295240175770) (lf 9150593961442522431532) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 942181) (lf 972886381565771846) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 8707754997987748134934) (lf 3187075) (lf 3187075))) (node (node (lf 8486322024707362447522) (lf 1008911876090232867) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 9371954894725486215220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047028777) (lf 101164196954120) (lf 7047028777) (lf 7047028777)) (node (lf 3391797) (lf 936839987327270950) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 7969930279830390702118) (lf 1597573)) (node (lf 128104447402121) (lf 1144024267454660680) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 9371954895824997842998) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 1044909887320522760) (lf 16040943787) (lf 16040943787))) (node (node (lf 9814001136676590682123) (lf 3309943) (lf 140750777417798) (lf 9814001136676590682123)) (node (lf 3288719405) (lf 7527091322972686172188) (lf 3288719405) (lf 3288719405)) (node (lf 6510223437) (lf 891797947766325260) (lf 6510223437) (lf 6510223437)) (node (lf 16712114419) (lf 9076861010750892507148) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161207443) (lf 918826688061136936) (lf 8781695128555888640080) (lf 14161207443)) (node (lf 135801968418983) (lf 8265105207707556298792) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272279) (lf 91269867536422) (lf 15101272279) (lf 15101272279)) (node (lf 136905641238745) (lf 1107986673335975956) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1335331) (lf 864790088797028387) (lf 1335331) (lf 1335331)) (node (lf 532543) (lf 7896071250339426730030) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 1071984265065775208) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 90164517273636) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3539273) (lf 114361557975088) (lf 1409392645)) (node (lf 15772000427) (lf 1117010363385823299) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125705) (lf 9372062987713613070400) (lf 119310502125705) (lf 119310502125705)) (node (lf 909419) (lf 9076734907762302648328) (lf 909419) (lf 909419))) (node (node (lf 9887652997285959254020) (lf 3539327) (lf 1044943972181000260) (lf 9887652997285959254020)) (node (lf 12282388627) (lf 7896125283639350624284) (lf 12282388627) (lf 12282388627)) (node (lf 1990867) (lf 936833944174329870) (lf 1990867) (lf 1990867)) (node (lf 66528440148023) (lf 9076536752677232869390) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1237015) (lf 864785697394393132) (lf 1153052362060709992) (lf 1237015)) (node (lf 106115288703145) (lf 7896017206044386557996) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826971) (lf 127553751547952) (lf 1826971) (lf 1826971)) (node (lf 17181802684) (lf 9076536757075279380502) (lf 17181802684) (lf 17181802684))) (node (node (lf 95119098552453) (lf 864791194952532022) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702576) (lf 9150593962542034059310) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 7305577260705321746440) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 140749837729828) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 1062958370958917680) (lf 2617319431)) (node (lf 90673421238059478307602444) (lf 8264898035527627112476) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 9150593984532266614870) (lf 13758980235) (lf 13758980235)) (node (lf 7449976913) (lf 828744804203675660) (lf 7449976913) (lf 7449976913))) (node (node (lf 112711552835717) (lf 819744752848519196) (lf 140751984590916) (lf 112711552835717)) (node (lf 103916265447573) (lf 8264916056523206393896) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 1044920335634071572) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775308983) (lf 7969885230639977381902) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963870385950048390) (lf 1116999921515298860) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 417835) (lf 9371810775139363586092) (lf 417835) (lf 417835)) (node (lf 193520556802128) (lf 108862053597252) (lf 193520556802128) (lf 193520556802128)) (node (lf 1148553160883421374) (lf 936849887629803542) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88859811084653856798556166) (lf 1144014369366499382) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614467) (lf 7896107282434980642868) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 7969732104954111623176) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 9002947946860493013028) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 1108015258624950320) (lf 13355901063)) (node (lf 25841409253391) (lf 7379481341585722294300) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 936833943771676680) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986913395) (lf 1107986672799105036) (lf 7986913395) (lf 7986913395))) (node (node (lf 14026924169) (lf 1116999920441557020) (lf 9002983994349209714758) (lf 14026924169)) (node (lf 34638307581975) (lf 9371756729744811786280) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 1107970730551590934) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393817) (lf 1153003977911222292) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1286173) (lf 918829986596020270) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 7084360467899201519662) (lf 4362575901) (lf 4362575901)) (node (lf 843843) (lf 1098987171132375110) (lf 843843) (lf 843843)) (node (lf 3260675) (lf 8707800033984021921814) (lf 3260675) (lf 3260675))) (node (node (lf 1384489) (lf 1116998271643877440) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 7896071254737473241142) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835899561) (lf 972852292208689160) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522869) (lf 1107976775717486630) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 9002947947960004640806) (lf 1597575)) (node (lf 128105521160329) (lf 963882476215304259) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745221) (lf 8265042170506912530496) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742797) (lf 140746615717896) (lf 7315742797) (lf 7315742797))) (node (node (lf 11476787339) (lf 3449251) (lf 1071971072872398928) (lf 11476787339)) (node (lf 35737416605737) (lf 9371765730346996776988) (lf 35737416605737) (lf 35737416605737)) (node (lf 794705) (lf 1062934733606715404) (lf 794705) (lf 794705)) (node (lf 16443662517) (lf 1153003977508569102) (lf 16443662517) (lf 16443662517))) (node (node (lf 3556941843) (lf 963877533915988008) (lf 9076861048134287851600) (lf 3556941843)) (node (lf 7010591510958326464662) (lf 9371954888128416448552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930391) (lf 1044926383417786406) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956185273) (lf 7674737328758622568468) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1351843) (lf 918841538447507508) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 7527172397661583638574) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 1071986464089030764) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 1044925280483147812) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 130854232637488) (lf 4630683653)) (node (lf 1417261) (lf 1117015860944044099) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 8265105225299742343240) (lf 128107132035209) (lf 128107132035209)) (node (lf 909359) (lf 9002983960264349253640) (lf 909359) (lf 909359))) (node (node (lf 11610988683) (lf 756690503801831452) (lf 140750776483908) (lf 11610988683)) (node (lf 29140480991253) (lf 8265105201110486532124) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443449555) (lf 1071941932995690510) (lf 16443449555) (lf 16443449555)) (node (lf 113039213253971786519461942) (lf 1153012773601722382) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 712727) (lf 900827139401121836) (lf 1153056760375722092) (lf 712727)) (node (lf 864792845495992488) (lf 7084369473998944649260) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 122059885199514) (lf 135250333057072) (lf 122059885199514) (lf 122059885199514)) (node (lf 1720444884832141374) (lf 7305658333195195957270) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 125906229502117) (lf 900827140072210486) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028272) (lf 7527091336166825705524) (lf 175926223028272) (lf 175926223028272)) (node (lf 7986815079) (lf 675614714117668872) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 1044925280483311652) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 1062963868517138480) (lf 4764852231)) (node (lf 130304812884133) (lf 6641602571436743295004) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 85221278965768) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449747505) (lf 7305649320498383061004) (lf 7449747505) (lf 7449747505))) (node (node (lf 3154239499) (lf 878307490923020316) (lf 140753326932036) (lf 3154239499)) (node (lf 103915996881045) (lf 6715398561528040243240) (lf 103915996881045) (lf 103915996881045)) (node (lf 12617969311018801217558) (lf 738675561106538518) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 140204310323415) (lf 1153035863346249742) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5972877333) (lf 810743593928343587) (lf 5972877333) (lf 5972877333)) (node (lf 1548459) (lf 9371846803936382615596) (lf 1548459) (lf 1548459)) (node (lf 15101321425) (lf 127553751547972) (lf 15101321425) (lf 15101321425)) (node (lf 141304358969569) (lf 1107986673470193686) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 96218610196615) (lf 900827140743299136) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728707) (lf 7896125296833490157620) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 828753600028393480) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 8707836070477622345764) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2751537159) (lf 3285391) (lf 140753461166128) (lf 2751537159)) (node (lf 91277957943850287122169870) (lf 9150368772665060474908) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 129756131049612) (lf 1071941932593037320) (lf 129756131049612) (lf 129756131049612)) (node (lf 16577880243) (lf 7674737324360576057356) (lf 16577880243) (lf 16577880243))) (node (node (lf 1712269) (lf 1144021518205829148) (lf 9076861042636729712710) (lf 1712269)) (node (lf 11437512780695877238806) (lf 7527136365566029725736) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061472918) (lf 101166076878884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693419988264484952) (lf 747678905225494548) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10537312397) (lf 963865983540813870) (lf 10537312397) (lf 10537312397)) (node (lf 12953559221) (lf 8264952088618760306734) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 1044949473161969744) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 1153035863883120662) (lf 3350935) (lf 3350935))) (node (node (lf 26940786663433) (lf 1144021520621748288) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466154191170060422) (lf 7527172402059630149686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425576) (lf 140746615554056) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3506487) (lf 972878685722574886) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 936839987327434790) (lf 548869)) (node (lf 57727112224777) (lf 963880277192015939) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 8265060179407863906358) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 1044936277747367944) (lf 1925227) (lf 1925227))) (node (node (lf 13490004103) (lf 3195253) (lf 118759604551748) (lf 13490004103)) (node (lf 1071961176664260774) (lf 7527082315773431414812) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7449665551) (lf 698139315498287116) (lf 7449665551) (lf 7449665551)) (node (lf 66528306044981) (lf 8560226075896518934540) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3422724115) (lf 878297596123529256) (lf 8560262142076933308496) (lf 3422724115)) (node (lf 105015777091751) (lf 7896107275837910876200) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401673) (lf 1044925283906158628) (lf 5973401673) (lf 5973401673)) (node (lf 141303956300009) (lf 1062930883168043028) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 19193643030) (lf 1116988376039227438) (lf 19193643030) (lf 19193643030)) (node (lf 1548469) (lf 7527091332868290822190) (lf 1548469) (lf 1548469)) (node (lf 1925351) (lf 140751448268880) (lf 1925351) (lf 1925351)) (node (lf 3383707) (lf 1153052356557783062) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3162439) (lf 1153040263003439142) (lf 1597587)) (node (lf 1044936279962452104) (lf 1117004870861127756) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874249) (lf 9150503900445091135552) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307900154029) (lf 9002902895471056437256) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 24740957888523) (lf 3416479) (lf 140753059119208) (lf 24740957888523)) (node (lf 1466419) (lf 9150449837458353291292) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 698140415144149006) (lf 14027432137) (lf 14027432137)) (node (lf 16712114357) (lf 7305649321597894688782) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537312403) (lf 783720904101576748) (lf 9076861052532334362712) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 7527055302971760164908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 140748629696550) (lf 761939) (lf 761939)) (node (lf 1007723) (lf 1153035863748902932) (lf 1007723) (lf 1007723))) (node (node (lf 29140078370853) (lf 1116991674574110772) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 7896125293534955274286) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 1108016360619688046) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 891813892295540772) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 114354578554928) (lf 10000375941)) (node (lf 26941055082509) (lf 1144050655733727352) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258696) (lf 9372062992111659581512) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139654017663206) (lf 9076861008551869251592) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11610988677) (lf 783712100156727324) (lf 1098992666072973380) (lf 11610988677)) (node (lf 11363716799950764785684) (lf 9372062967922403770396) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14497235092) (lf 747682760227078164) (lf 14497235092) (lf 14497235092)) (node (lf 136905775538391) (lf 140749837549582) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5838659591) (lf 963864889196724268) (lf 5838659591) (lf 5838659591)) (node (lf 516157) (lf 9150404810258172526636) (lf 516157) (lf 516157)) (node (lf 17114603743) (lf 118759605100632) (lf 17114603743) (lf 17114603743)) (node (lf 141304358887647) (lf 82467935879190) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8412490009117514285188) (lf 1008906378532012067) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559225) (lf 7379562419573154644020) (lf 12953559225) (lf 12953559225)) (node (lf 7449927719) (lf 1153003977105915912) (lf 7449927719) (lf 7449927719)) (node (lf 3309861) (lf 8707755005684329529380) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 1044953867785797680) (lf 10134560903)) (node (lf 1062944631225090188) (lf 7895981168451274506268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 698140414741495816) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1657385143260479568) (lf 936825693676109836) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 11745222795) (lf 963859940924637212) (lf 8781587036667273412678) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 8264925063722461151272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653084887) (lf 85222218039318) (lf 135804653084887) (lf 135804653084887)) (node (lf 9372063017957968363702) (lf 1153052356020912142) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 153937533648916) (lf 864786790463569966) (lf 153937533648916) (lf 153937533648916)) (node (lf 1466539) (lf 8265105209906579554348) (lf 1466539) (lf 1466539)) (node (lf 17248821457) (lf 17181139012) (lf 17248821457) (lf 17248821457)) (node (lf 17248821441) (lf 140747555242006) (lf 17248821441) (lf 17248821441))) (node (node (lf 100617059360903) (lf 963875884313002048) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940561512599404548) (lf 9150548929844295155764) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8121032807) (lf 8707610875103090622472) (lf 8121032807) (lf 8121032807)) (node (lf 3522863) (lf 1153052357497307172) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 7674737338654227218470) (lf 1138821)) (node (lf 128104447402149) (lf 1008916280780783688) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453641) (lf 9150548930943806783542) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 891787497708224520) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490266249) (lf 3211639) (lf 936857586492899398) (lf 13490266249)) (node (lf 8781505959233624260750) (lf 9371756723147742019612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1504262753647902734) (lf 85221546786828) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 13724918087124272316468) (lf 8707836057283482812428) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12013707411) (lf 900812295390167080) (lf 9076770976141740277840) (lf 12013707411)) (node (lf 135802102669479) (lf 8265060171711282511912) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967257) (lf 140748495478820) (lf 8120967257) (lf 8120967257)) (node (lf 136905775325369) (lf 1044936278552674324) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1843357) (lf 1144021519413788718) (lf 1843357) (lf 1843357)) (node (lf 1564735) (lf 9371765740242601426990) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1108004265991782488) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 7969741127546529169444) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1153055656166457382) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 1008923970718318659) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035271) (lf 9371909865326282195008) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906480301) (lf 8707800026287440527368) (lf 15906480301) (lf 15906480301))) (node (node (lf 42333143932933) (lf 3441023) (lf 140753864425588) (lf 42333143932933)) (node (lf 12282405043) (lf 8265042150715703230492) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 101165472792590) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 8707601871202370748430) (lf 2023543) (lf 2023543))) (node (node (lf 12147990677) (lf 819749693805658147) (lf 1153056759033544792) (lf 12147990677)) (node (lf 106115288719529) (lf 7084360466799689891884) (lf 106115288719529) (lf 106115288719529)) (node (lf 1558312547454173258) (lf 108862053597232) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 17181868268) (lf 738672805482364950) (lf 17181868268) (lf 17181868268))) (node (node (lf 88255274414891845003001860) (lf 1144013269854871604) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 8265105211006091182126) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 1152999579059339272) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 1062950678135930916) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3211609) (lf 936857579513495600) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 7379454319987958022172) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 630859) (lf 9150593979034708475980) (lf 630859) (lf 630859)) (node (lf 139654017630382) (lf 1152999579327774732) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 13758734477) (lf 810733699330375708) (lf 1062968266563715140) (lf 13758734477)) (node (lf 101716973740181) (lf 7084324435803647606824) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 891797948303196180) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 1044913185855406094) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 100065692762246) (lf 1008900880973979692) (lf 100065692762246) (lf 100065692762246)) (node (lf 516147) (lf 7896071249239915102252) (lf 516147) (lf 516147)) (node (lf 1585320401323098192) (lf 135252279517302) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1153061708850118846) (lf 140747555078166) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 30239724216359) (lf 1116992774085738550) (lf 30239724216359) (lf 30239724216359)) (node (lf 1597507) (lf 9150449850652492824628) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 738665110243147784) (lf 16040927463) (lf 16040927463)) (node (lf 3227943) (lf 8560226089090658467876) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3260771) (lf 140751984590896) (lf 11208351879)) (node (lf 26941189316623) (lf 6641611578635998052380) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 101165472743432) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1657385142991847472) (lf 936849886958714892) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1171597) (lf 1008913529384468508) (lf 8560262136579375169606) (lf 1171597)) (node (lf 30239992635415) (lf 7527082322370501181480) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 1044920335768289302) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372058511608756486326) (lf 828744804740546580) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1286299) (lf 900815587818102830) (lf 1286299) (lf 1286299)) (node (lf 1548349) (lf 9371954890327439704108) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 1044943975603830854) (lf 827459) (lf 827459)) (node (lf 3195139) (lf 1153030366324899862) (lf 3195139) (lf 3195139))) (node (node (lf 8486285992611741450374) (lf 1008911880586788928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 9372062981116543303732) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500509225) (lf 74771354484744) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424565) (lf 972868784883105830) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 8560226090190170095654) (lf 1138823)) (node (lf 101716168319113) (lf 1144024264971190339) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852101) (lf 9372062982216054931510) (lf 48933703852101) (lf 48933703852101)) (node (lf 15772246187) (lf 1062924286098440200) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3342711) (lf 972891881070067792) (lf 9597722763)) (node (lf 35737416622121) (lf 7896026204447548293148) (lf 35737416622121) (lf 35737416622121)) (node (lf 663629) (lf 936833944040112140) (lf 663629) (lf 663629)) (node (lf 136905641320629) (lf 1153052355886694412) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7748434236364146507923) (lf 918841537642201128) (lf 9076843033735778336848) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 9150548923247225389096) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 891803996086911014) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238713) (lf 891794094777991188) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 303139) (lf 864790095440904244) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 8265006131814288850990) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 1099005862830047336) (lf 1990819) (lf 1990819)) (node (lf 3195149) (lf 891802890870849572) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 118759604551728) (lf 2483134469)) (node (lf 11745452171) (lf 1117010368419266646) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 7896125307828606435400) (lf 128106595147913) (lf 128106595147913)) (node (lf 909415) (lf 1153035862943596552) (lf 909415) (lf 909415))) (node (node (lf 9887797112474035109892) (lf 117660831105059) (lf 1062958370958917700) (lf 9887797112474035109892)) (node (lf 16308953267) (lf 8265060165114212745244) (lf 16308953267) (lf 16308953267)) (node (lf 1728659) (lf 972862741193359374) (lf 1728659) (lf 1728659)) (node (lf 65428660084791) (lf 1153011674090078222) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 188435) (lf 864785690951942188) (lf 9076870070726705397868) (lf 188435)) (node (lf 136902151184565) (lf 8264952087519248678956) (lf 136902151184565) (lf 136902151184565)) (node (lf 1728715) (lf 129752774836272) (lf 1728715) (lf 1728715)) (node (lf 16376496316) (lf 1153011674626949142) (lf 16376496316) (lf 16376496316))) (node (node (lf 125905692598437) (lf 864791188510081078) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702576) (lf 9371954891426951331886) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547813) (lf 7674512142180183867400) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 891802890871013412) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3440987) (lf 140750776483888) (lf 4764803079)) (node (lf 95119232770189) (lf 9150341751067296202780) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772246155) (lf 9371954913417183887446) (lf 15772246155) (lf 15772246155)) (node (lf 7449976881) (lf 1153003977374351372) (lf 7449976881) (lf 7449976881))) (node (node (lf 112711552966797) (lf 819740898585133084) (lf 1071984262045827140) (lf 112711552966797)) (node (lf 101716973625493) (lf 9150359772062875484200) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003847) (lf 1062934734143586324) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310421719) (lf 7969930266636251168782) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117659959222406) (lf 1144008874291871788) (lf 117659959222406) (lf 117659959222406)) (node (lf 11585104751533025017898) (lf 7527172396562072010796) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 193520556769360) (lf 114359611818052) (lf 193520556769360) (lf 193520556769360)) (node (lf 17249067257) (lf 972878684648833046) (lf 17249067257) (lf 17249067257))) (node (node (lf 88859811120682653817520134) (lf 1144021519950659638) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 680003) (lf 8265042163909842763828) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 8781388844198808289288) (lf 16577847527) (lf 16577847527)) (node (lf 3162411) (lf 9076734923155465437220) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 140753326932016) (lf 13356032135)) (node (lf 34637770711055) (lf 7527055294175667142684) (lf 34637770711055) (lf 34637770711055)) (node (lf 129756332400842) (lf 972862740790706184) (lf 129756332400842) (lf 129756332400842)) (node (lf 16577896691) (lf 140749837533196) (lf 16577896691) (lf 16577896691))) (node (node (lf 1712271) (lf 1144000075715076124) (lf 9076770970644182138950) (lf 1712271)) (node (lf 65424633159703) (lf 7084369471799921393704) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 140747891458070) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440295513) (lf 738671705970737172) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1279055281468375052) (lf 918841538044854318) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4094074925) (lf 7379508373079091216430) (lf 4094074925) (lf 4094074925)) (node (lf 843811) (lf 1107994370387132486) (lf 843811) (lf 843811)) (node (lf 3293443) (lf 8781587010278994346006) (lf 3293443) (lf 3293443))) (node (node (lf 26940786663461) (lf 1116998268757762112) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575462789314) (lf 8265006136212335362102) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108474212521) (lf 1044909887320358920) (lf 128108474212521) (lf 128108474212521)) (node (lf 3359031) (lf 140748628820006) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 9076734924254977064998) (lf 1204363)) (node (lf 828755251310133384) (lf 1008918473160097859) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933166948361) (lf 9150485886046581620800) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 7674737322161552801800) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624270987) (lf 3506553) (lf 140751448506448) (lf 13624270987)) (node (lf 3288703017) (lf 7379562406379015110684) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 1071941932861472780) (lf 5436448841) (lf 5436448841)) (node (lf 16712114405) (lf 6125057700878335901710) (lf 16712114405) (lf 16712114405))) (node (node (lf 1946329093) (lf 1008898686447255592) (lf 1153051260938453072) (lf 1946329093)) (node (lf 9076653869361651925158) (lf 6641611587432091074604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 1062940781927301158) (lf 15101272265) (lf 15101272265)) (node (lf 141303956054201) (lf 8560181044298291658772) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1368227) (lf 963869287243235380) (lf 1368227) (lf 1368227)) (node (lf 516143) (lf 7896107279136445759534) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 1099008061853302892) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 1071946878650023972) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 134152767569968) (lf 4630814725)) (node (lf 26941055131685) (lf 1117015865977405536) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906121) (lf 9150548940839411433544) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960495) (lf 9076770936559321677832) (lf 7449960495) (lf 7449960495))) (node (node (lf 13758472331) (lf 878294296783290396) (lf 972891874627551300) (lf 13758472331)) (node (lf 64324987412517) (lf 9150548916650155622428) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564352149) (lf 1107970730014720014) (lf 14564352149) (lf 14564352149)) (node (lf 113038991888536552793096246) (lf 936826793187737614) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5838921751) (lf 918828892922937388) (lf 1153056760509939822) (lf 5838921751)) (node (lf 1116998273120780468) (lf 7379517379178834346028) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510321741) (lf 17181138992) (lf 6510321741) (lf 6510321741)) (node (lf 1720444884832075838) (lf 7674593214670058078230) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 125905692565637) (lf 918834384642531382) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223011888) (lf 7896026217641687826484) (lf 175926223011888) (lf 175926223011888)) (node (lf 7047274567) (lf 828744803935240200) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 140748494766116) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 1071971067906097200) (lf 2617434119)) (node (lf 130303739076749) (lf 6715389547731715719196) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 10402881604) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315726417) (lf 7674584201973245181964) (lf 7315726417) (lf 7315726417))) (node (node (lf 122891) (lf 900805692213452828) (lf 140753461166148) (lf 122891)) (node (lf 134702322458773) (lf 7084333443002902364200) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104419557713788950) (lf 747682760361295894) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 140204310323383) (lf 8560262105793049591822) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5972877321) (lf 810743601377476654) (lf 5972877321) (lf 5972877321)) (node (lf 1548443) (lf 7896125292435443646508) (lf 1548443) (lf 1548443)) (node (lf 17248821471) (lf 129752774836292) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969537) (lf 140749837615126) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 127005338443943) (lf 918839888039215168) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940561512800755778) (lf 8265060178308352278580) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577781927) (lf 747672309497905160) (lf 16577781927) (lf 16577781927)) (node (lf 3506477) (lf 8781623046772594769956) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4899020807) (lf 3375473) (lf 140753863868464) (lf 4899020807)) (node (lf 131403384971431) (lf 9371729701549977747484) (lf 131403384971431) (lf 131403384971431)) (node (lf 129756332400780) (lf 1098963530357309448) (lf 129756332400780) (lf 129756332400780)) (node (lf 16309182643) (lf 7969885229540465754124) (lf 16309182643) (lf 16309182643))) (node (node (lf 1712265) (lf 774711505823563816) (lf 1153051260267364422) (lf 1712265)) (node (lf 11437512784544503480342) (lf 7896071247040891846696) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798001593970114710) (lf 90170355908644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988130267224) (lf 7674593213570546450452) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12684861589) (lf 963877534318641198) (lf 12684861589) (lf 12684861589)) (node (lf 12953559213) (lf 9150395804158429397038) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 1062963871671484496) (lf 1925349) (lf 1925349)) (node (lf 3449251) (lf 1153040261929697302) (lf 3449251) (lf 3449251))) (node (node (lf 57727649128487) (lf 918844280247222307) (lf 57727649128487) (lf 57727649128487)) (node (lf 1035945575395639430) (lf 7896107283534492270646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1049465172316979368) (lf 101164197117960) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359035) (lf 1044936279760633894) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 972868784883269670) (lf 90119)) (node (lf 57727649128457) (lf 963880284506996808) (lf 57727649128457) (lf 57727649128457)) (node (lf 40136939708425) (lf 9150503894947532996662) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 1062950676256882696) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342520453) (lf 3277173) (lf 127555697705028) (lf 11342520453)) (node (lf 1071952929991475342) (lf 7896017197248293535772) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1504262754050588742) (lf 698140415009931276) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1675405039932162148) (lf 8707800028486463782924) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 5570207763) (lf 819747494782369827) (lf 8707836094666878156880) (lf 5570207763)) (node (lf 105015777091735) (lf 9150485872852442087464) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901719) (lf 1062939682415673380) (lf 8120901719) (lf 8120901719)) (node (lf 141303956299993) (lf 140747420860436) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 19193643022) (lf 1144009971319816227) (lf 19193643022) (lf 19193643022)) (node (lf 12684992669) (lf 7896026214343152943150) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 1044953871208480856) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 747687701318516772) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 1153049059096592422) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1144026466477916236) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 9371864829330008408128) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676941) (lf 1153030365385375752) (lf 15906676941) (lf 15906676941))) (node (node (lf 42333143932939) (lf 3359103) (lf 1071986466035187820) (lf 42333143932939)) (node (lf 3691421747) (lf 9371810766343270563868) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 738675560569667598) (lf 15101206733) (lf 15101206733)) (node (lf 2007269) (lf 7674584203072756809742) (lf 2007269) (lf 2007269))) (node (node (lf 12147925139) (lf 878297596391964716) (lf 9003083083436616695896) (lf 12147925139)) (node (lf 106115288719541) (lf 8264925065921484406828) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 12349300784) (lf 761931) (lf 761931)) (node (lf 17248985325) (lf 8707836061681529323540) (lf 17248985325) (lf 17248985325))) (node (node (lf 29140078338053) (lf 1116991671687995444) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114341567) (lf 8265060175009817395246) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 639585917098639368) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 936849888569327652) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074117765) (lf 3473751) (lf 118753161936944) (lf 11074117765)) (node (lf 59926672416805) (lf 1144050653250650179) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769480) (lf 8265105227498765598796) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1144045712696983726) (lf 1153051256106614792) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13758472325) (lf 783715955829489692) (lf 1107999865461932100) (lf 13758472325)) (node (lf 11363716796102272647188) (lf 6420241649148895789096) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 134154915823764) (lf 85222083657748) (lf 134154915823764) (lf 134154915823764)) (node (lf 136905775538359) (lf 891790796243107854) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5838921751) (lf 963864884029186092) (lf 5838921751) (lf 5838921751)) (node (lf 499763) (lf 9371765739143089799212) (lf 499763) (lf 499763)) (node (lf 17114587351) (lf 127555698122856) (lf 17114587351) (lf 17114587351)) (node (lf 141304358887615) (lf 936831191234248726) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8412526037914533249156) (lf 1008906383028650038) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728441) (lf 7527136372163099492404) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798663) (lf 6125057697579801018376) (lf 7986798663) (lf 7986798663)) (node (lf 3326245) (lf 8781541981979301953572) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 1062968266563715120) (lf 11208302727)) (node (lf 1062952877763674252) (lf 8264916049926136627228) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827885064449117683724) (lf 738675560167014408) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1657385143260479536) (lf 972854491231944716) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 11745222791) (lf 963856087936163868) (lf 9002947965552190685254) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 9150368779262130241576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 891797948437413910) (lf 122610110881943) (lf 122610110881943)) (node (lf 9372063017957968232630) (lf 6051207677487115059220) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1261056275651919880) (lf 878307492130979886) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1466523) (lf 9150548925446248644652) (lf 1466523) (lf 1466523)) (node (lf 1153045214564909264) (lf 17180876868) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 1157564758855778496) (lf 7674737329858134196246) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 127005875364007) (lf 963875879145463872) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 9371909858729212428340) (lf 1630279) (lf 1630279)) (node (lf 8121032777) (lf 8781397851398063046664) (lf 8121032777) (lf 8121032777)) (node (lf 3244337) (lf 1153055656032239652) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 7969885243834116915238) (lf 1204357)) (node (lf 101716168335497) (lf 1117002666804314179) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745223) (lf 9371909859828724056118) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 936823494653018120) (lf 15906726059) (lf 15906726059))) (node (node (lf 900812293645844612) (lf 3252619) (lf 972886383511928902) (lf 900812293645844612)) (node (lf 26941189365801) (lf 7084369465202851627036) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712209) (lf 101165472776204) (lf 1712209) (lf 1712209)) (node (lf 1675403390463279156) (lf 1153040261258608652) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 14161191059) (lf 900827139132686376) (lf 1153040265822011472) (lf 14161191059)) (node (lf 135802102669463) (lf 9150503887250951602216) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901705) (lf 91269867372582) (lf 8120901705) (lf 8120901705)) (node (lf 141303956283625) (lf 1062950677062189076) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1843393) (lf 819754091852234787) (lf 1843393) (lf 1843393)) (node (lf 4362592311) (lf 7379562416274619760686) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 140751985139800) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 1153012775078117412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3375433) (lf 12348588080) (lf 2483101701)) (node (lf 11745468587) (lf 1008923977362178134) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614601) (lf 9150593972437638709312) (lf 114912455614601) (lf 114912455614601)) (node (lf 1067481769849749676) (lf 8781587002582412951560) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 42334217674757) (lf 3473791) (lf 936857579513495620) (lf 42334217674757)) (node (lf 12148170899) (lf 9150485866255372320796) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 85221681168398) (lf 5839151123) (lf 5839151123)) (node (lf 69827109511255) (lf 8781388847497343172622) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12147925125) (lf 819749701120606252) (lf 9076861061328427384936) (lf 12147925125)) (node (lf 136902151184567) (lf 7379508371979579588652) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827027) (lf 114359611818032) (lf 1827027) (lf 1827027)) (node (lf 140753864851644) (lf 828752501456273430) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 88255274414894044026257412) (lf 1144021519816441908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1144019871287656622) (lf 9150548926545760272430) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15638241445) (lf 828743704423596040) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 1071957877390688292) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3277145) (lf 972886377069330480) (lf 1006706695)) (node (lf 90673421184014633310388236) (lf 7527028272577902870556) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 614411) (lf 9371954907919625748556) (lf 614411) (lf 614411)) (node (lf 1144045712696983726) (lf 666609713886167052) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95118293049477) (lf 878300893853155356) (lf 1071975465952673860) (lf 95118293049477)) (node (lf 99517816152213) (lf 7527046293573482151976) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 936833944576983060) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775440087) (lf 140747018371086) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 117657878806662) (lf 1008913530458210348) (lf 117657878806662) (lf 117657878806662)) (node (lf 516139) (lf 8265006130714777223212) (lf 516139) (lf 516139)) (node (lf 1585320401323098192) (lf 17181376667) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1153061708849987774) (lf 101165136642070) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 88858040197222780681601030) (lf 1116992771199623222) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565315) (lf 9371810779537410097204) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 7305649318299359805448) (lf 16577798375) (lf 16577798375)) (node (lf 3260711) (lf 8707800041680603316260) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 1099005860212703280) (lf 13355835527)) (node (lf 61026184060967) (lf 6715398554930970476572) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323595) (lf 85221278515208) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657384043480219696) (lf 972878683977744396) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 14026924173) (lf 1116982328255512604) (lf 8707836089169320017990) (lf 14026924173)) (node (lf 65424633258023) (lf 7896017203845363302440) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 1062934734277804054) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 7305586274501646270484) (lf 2039929) (lf 2039929))) (node (node (lf 1269907) (lf 900827139535339566) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 9372062976718496792620) (lf 4362575925) (lf 4362575925)) (node (lf 827427) (lf 1062958374113345606) (lf 827427) (lf 827427)) (node (lf 3219847) (lf 7969930271034297679894) (lf 3219847) (lf 3219847))) (node (node (lf 8486322021408760414342) (lf 1008911876090257472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118210990497927) (lf 7379562420672666271798) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751456828358694338600) (lf 891787497708060680) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473717) (lf 1044926379994775590) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 8707800042780114944038) (lf 1204359)) (node (lf 128105521160357) (lf 1144024269602144328) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874309) (lf 7527172407557188288576) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071986469458493610) (lf 1098953083654275080) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11476770955) (lf 3375481) (lf 1044949475108126800) (lf 11476770955)) (node (lf 3288719401) (lf 8264961085922410414108) (lf 3288719401) (lf 3288719401)) (node (lf 6510223433) (lf 972862741059141644) (lf 6510223433) (lf 6510223433)) (node (lf 2007283) (lf 6051207674188580175886) (lf 2007283) (lf 2007283))) (node (node (lf 1220629) (lf 963862690173468712) (lf 1153049061915164752) (lf 1220629)) (node (lf 135802505322663) (lf 9371909852132142661672) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885015) (lf 936839992360697894) (lf 16711885015) (lf 16711885015)) (node (lf 136905641107641) (lf 936830091722784788) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 319523) (lf 878307492533633076) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 9150449847353957941294) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 1108013062084804712) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 936838887815643172) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 127555697705008) (lf 4630618117)) (node (lf 15772016811) (lf 1144031964036055126) (lf 15772016811) (lf 15772016811)) (node (lf 128107668971721) (lf 9150503904843137646664) (lf 128107668971721) (lf 128107668971721)) (node (lf 1040495) (lf 8560262102494514708488) (lf 1040495) (lf 1040495))) (node (node (lf 9887797121270128132100) (lf 136350381572163) (lf 1098987168514752580) (lf 9887797121270128132100)) (node (lf 8929043885775664726162) (lf 9150503880653881835548) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 1044920335231418382) (lf 16309215443) (lf 16309215443)) (node (lf 69826975031351) (lf 7674593210272011567118) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 188423) (lf 878307491996762156) (lf 1153052362329145452) (lf 188423)) (node (lf 136901614280873) (lf 9150395803058917769260) (lf 136901614280873) (lf 136901614280873)) (node (lf 1728667) (lf 130852286480432) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 747680004737122326) (lf 2089087) (lf 2089087))) (node (node (lf 99517145063557) (lf 878307492667850806) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223028284) (lf 9372062977818008420398) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892455) (lf 1153002877594271752) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 936838887815807012) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543626759) (lf 3539291) (lf 972891874627551280) (lf 1543626759)) (node (lf 130303739125925) (lf 9371702679952213475356) (lf 130303739125925) (lf 130303739125925)) (node (lf 1053954476615417994) (lf 9372062999808240975958) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449944145) (lf 738667307924226060) (lf 7449944145) (lf 7449944145))) (node (node (lf 7527046286980775231620) (lf 864780749122306076) (lf 140753058463812) (lf 7527046286980775231620)) (node (lf 134702591025317) (lf 9371720700947792756776) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 1071941933398343700) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 8560226076996030562318) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870385950048390) (lf 1144008871808360492) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 7896107278036934131756) (lf 1564861) (lf 1564861)) (node (lf 15101321433) (lf 114357464334404) (lf 15101321433) (lf 15101321433)) (node (lf 17249067233) (lf 1062950677196406806) (lf 17249067233) (lf 17249067233))) (node (node (lf 88859811120685952352403462) (lf 900825489529700416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 9150485879449511854132) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1153011673687425032) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 1153035864822644772) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 1099009158747635760) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 7895990175650529263644) (lf 61026049777679) (lf 61026049777679)) (node (lf 114362968260748) (lf 1044920334828765192) (lf 114362968260748) (lf 114362968260748)) (node (lf 16443662547) (lf 936825693676273676) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155209) (lf 1144003926019784732) (lf 1153040265150922822) (lf 1155209)) (node (lf 11437260579116744491030) (lf 7527091329569755938856) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076798002144061571222) (lf 747687708499165220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077785) (lf 828752501322055700) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1279072875734867988) (lf 963865983540641827) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 4094074909) (lf 7527082325669036064814) (lf 4094074909) (lf 4094074909)) (node (lf 942115) (lf 140750777180230) (lf 942115) (lf 942115)) (node (lf 3318163) (lf 9002947939163911618582) (lf 3318163) (lf 3318163))) (node (node (lf 22542605918217) (lf 1144019869408149568) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 9150449851752004452406) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835670185) (lf 1098953083654111240) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408183) (lf 891813892429758502) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335435) (lf 3260741) (lf 1153035864956862502) (lf 1335435)) (node (lf 1044936279962468516) (lf 1008918479804039244) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259970569) (lf 9371846814931498893376) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 7969885227341442498568) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624500363) (lf 3539321) (lf 1071975470918910040) (lf 13624500363)) (node (lf 4362477613) (lf 7527136358968959959068) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 1098963530625744908) (lf 6510223437) (lf 6510223437)) (node (lf 2040053) (lf 738668407435853838) (lf 2040053) (lf 2040053))) (node (node (lf 3557007381) (lf 1008913530189774888) (lf 1153052360450097232) (lf 3557007381)) (node (lf 9076653869361651925142) (lf 6715398563727063498796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950553) (lf 1071947981182058534) (lf 16711950553) (lf 16711950553)) (node (lf 136904835801273) (lf 1153030366190682132) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1400995) (lf 963869282075697204) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 8265042160611307880494) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 1108015261108060268) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 1098968476816900132) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3539279) (lf 135252279214128) (lf 9463472261)) (node (lf 26941055131661) (lf 1144037461594194016) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044953874766045382) (lf 9371909869724328706120) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8523735087) (lf 1153040260990173192) (lf 8523735087) (lf 8523735087))) (node (node (lf 112710479093899) (lf 774708756574732316) (lf 1044949469739221060) (lf 112710479093899)) (node (lf 64324987297813) (lf 9371909845535072895004) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443400341) (lf 140747891392526) (lf 16443400341) (lf 16443400341)) (node (lf 113039213253971785714155574) (lf 140747018207246) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 3691175955) (lf 918828887084392492) (lf 3691175955) (lf 3691175955)) (node (lf 1116994424628740264) (lf 7527091331768779194412) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6510321693) (lf 12349300804) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902529086) (lf 9076545764274534137878) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229436549) (lf 963870386754863158) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575609) (lf 8264961099116549947444) (lf 12953575609) (lf 12953575609)) (node (lf 7047274535) (lf 675614715459846152) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 7674737337554715590692) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 1098992666072973360) (lf 4764917767)) (node (lf 130304812884109) (lf 7084324429206577840156) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162573) (lf 698134917183275016) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315726385) (lf 7969732107153134878732) (lf 7315726385) (lf 7315726385))) (node (node (lf 3154239499) (lf 900827138327379996) (lf 7969930297422576746566) (lf 3154239499)) (node (lf 6936804533563976614036) (lf 7379481348182792060968) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 85222217875478) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310192311) (lf 1153040261392826382) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5972860937) (lf 878300895061114926) (lf 5972860937) (lf 5972860937)) (node (lf 1564851) (lf 8265060173910305767468) (lf 1564851) (lf 1564851)) (node (lf 141302345441489) (lf 130852286480452) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358772929) (lf 891795194289618966) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 100616656707719) (lf 918839882200670272) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953832472922519257092) (lf 9150503893848021368884) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15503777959) (lf 7305658325498614562824) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 8781695104366632828964) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4899282953) (lf 3408241) (lf 140753998102576) (lf 4899282953)) (node (lf 131404458746023) (lf 6715425576528734748700) (lf 131404458746023) (lf 131404458746023)) (node (lf 7449747527) (lf 1107970729612066824) (lf 7449747527) (lf 7449747527)) (node (lf 1108019665060905138) (lf 8707754992490189996044) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 114358739894408) (lf 878296496611885096) (lf 9003083073541012045894) (lf 114358739894408)) (node (lf 101717107957927) (lf 8265006128515753967656) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 891802896575283236) (lf 1777753) (lf 1777753)) (node (lf 141303956300021) (lf 101165002260500) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 846763051944411276) (lf 1008901984982138926) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581245) (lf 9371756733043346669614) (lf 1581245) (lf 1581245)) (node (lf 1990885) (lf 1071971070926241872) (lf 1990885) (lf 1990885)) (node (lf 3482023) (lf 1153049058022850582) (lf 3482023) (lf 3482023))) (node (node (lf 57727112241161) (lf 918844280247222339) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 8265042165009354391606) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 891813890416492552) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391803) (lf 1107986674543935526) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 1044926379994939430) (lf 77978150488493595035746308)) (node (lf 101716168335525) (lf 1008916278633300040) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852103) (lf 9371864823832450269238) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261412394) (lf 1071957875511640072) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13490004101) (lf 3309941) (lf 129754720993348) (lf 13490004101)) (node (lf 1071961176664260750) (lf 8264952078723155656732) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1504246260973486094) (lf 738675560435449868) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 13724918087124272316468) (lf 9076734909961325903884) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10109185075051545919507) (lf 819747502097350696) (lf 8781623070961850581072) (lf 10109185075051545919507)) (node (lf 135802505339063) (lf 9371846801737359360040) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769417) (lf 1071946881670430756) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775456473) (lf 936849887495585812) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 157234323701774) (lf 1144009973803499566) (lf 157234323701774) (lf 157234323701774)) (node (lf 1548461) (lf 8264961095818015064110) (lf 1548461) (lf 1548461)) (node (lf 1892547) (lf 1062968269717995608) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 828753601907441700) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3260743) (lf 9076861025044543668262) (lf 1089541)) (node (lf 3154485291) (lf 1144026463994478659) (lf 3154485291) (lf 3154485291)) (node (lf 99135754527527676485877828) (lf 8265105220901695832128) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676909) (lf 7969930263337716285448) (lf 15906676909) (lf 15906676909))) (node (node (lf 42334217674763) (lf 3383707) (lf 1108015263054217324) (lf 42334217674763)) (node (lf 7717953587) (lf 7527172387765978988572) (lf 7717953587) (lf 7717953587)) (node (lf 15101206729) (lf 747682759824424974) (lf 15101206729) (lf 15101206729)) (node (lf 16443547829) (lf 7969732108252646506510) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626117) (lf 810742501865848876) (lf 9076870059731589120088) (lf 99516339626117)) (node (lf 101717107974313) (lf 9371729710346070769708) (lf 101717107974313) (lf 101717107974313)) (node (lf 1007709) (lf 12349038640) (lf 1007709) (lf 1007709)) (node (lf 17248919741) (lf 1153040261795479572) (lf 17248919741) (lf 17248919741))) (node (node (lf 88255274414894044227608610) (lf 1144013269854748707) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819292335) (lf 9150503890549486485550) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 639585918440816648) (lf 6778560549) (lf 6778560549)) (node (lf 3440925) (lf 972878685588357156) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 127550328700976) (lf 11074183301)) (node (lf 59926672416781) (lf 6346436651858344083484) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874766045320) (lf 9150548943038434689100) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 131407344877742) (lf 1153052355618258952) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11611119757) (lf 783712101566103580) (lf 140751447654468) (lf 11611119757)) (node (lf 11363716799950764670996) (lf 6641602578033813061672) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16376283284) (lf 101165472841748) (lf 16376283284) (lf 16376283284)) (node (lf 140204444672231) (lf 936826793187901454) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 118209782145171) (lf 963877534184423468) (lf 118209782145171) (lf 118209782145171)) (node (lf 499755) (lf 7379562415175108132908) (lf 499755) (lf 499755)) (node (lf 139653010940118) (lf 129754721378412) (lf 139653010940118) (lf 139653010940118)) (node (lf 140204310388959) (lf 1098960780235505686) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8412526040113556504708) (lf 1008906378532118582) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559289) (lf 7896071253637961613364) (lf 17248559289) (lf 17248559289)) (node (lf 7986798631) (lf 738665108900970504) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 1153030367264423972) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 1071975465952673840) (lf 13355786375)) (node (lf 1062952877763625100) (lf 9150359765465805717532) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947084) (lf 747682759421771784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577299093589848621104) (lf 140746883989516) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 95667109314694) (lf 963877533110681628) (lf 9076734941847163109446) (lf 95667109314694)) (node (lf 9002857885867424645268) (lf 9371729708147047514152) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 936833944711200790) (lf 135804250415303) (lf 135804250415303)) (node (lf 9150697582724241866934) (lf 6124994653782087483412) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 153937533648904) (lf 900815587817930787) (lf 153937533648904) (lf 153937533648904)) (node (lf 1400987) (lf 9371909854331165917228) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 936857584546742342) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 8560181045397803286550) (lf 3162371) (lf 3162371))) (node (node (lf 127005338427527) (lf 963877535526600768) (lf 127005338427527) (lf 127005338427527)) (node (lf 5839069255) (lf 9150593965840568942644) (lf 5839069255) (lf 5839069255)) (node (lf 8121032745) (lf 1153012773199069192) (lf 8121032745) (lf 8121032745)) (node (lf 3375413) (lf 101166210220070) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 8781541983078813581350) (lf 1335429)) (node (lf 128105521160359) (lf 1117002671837872200) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964745) (lf 9150593966940080570422) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 972852292208853000) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 3277175) (lf 1044943977549987910) (lf 1006739467)) (node (lf 35737416622125) (lf 7379517370382741323804) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436448841) (lf 85221546950668) (lf 5436448841) (lf 5436448841)) (node (lf 1675405039932047412) (lf 1153049057351761932) (lf 1675405039932047412) (lf 1675405039932047412))) (node (node (lf 12013723795) (lf 918826693899681832) (lf 8707908152260916215888) (lf 12013723795)) (node (lf 100617327796375) (lf 9371864816135868874792) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449987498056) (lf 101166211096614) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 141303956283577) (lf 1071957876316946452) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15033958556) (lf 819754099167117364) (lf 15033958556) (lf 15033958556)) (node (lf 4362592303) (lf 7527136368864564609070) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 1062977065811017832) (lf 1925283) (lf 1925283)) (node (lf 3457291) (lf 101166076002340) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 108863999754288) (lf 4630585349)) (node (lf 11611234443) (lf 1117010366271782998) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906183) (lf 9371954901322555981888) (lf 128107668906183) (lf 128107668906183)) (node (lf 1957999) (lf 9002947931467330224136) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 3506559) (lf 972886377069330500) (lf 42334217805837)) (node (lf 16308936883) (lf 9371846795140289593372) (lf 16308936883) (lf 16308936883)) (node (lf 1761491) (lf 891797947900542990) (lf 1761491) (lf 1761491)) (node (lf 69827109511223) (lf 9002749776382260445198) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 810733704834072708) (lf 864785690750451747) (lf 1153051262549065832) (lf 810733704834072708)) (node (lf 136901614297257) (lf 7527082324569524437036) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827019) (lf 118757658394672) (lf 1827019) (lf 1827019)) (node (lf 17181868220) (lf 7674584207470803320854) (lf 17181868220) (lf 17181868220))) (node (node (lf 99517413531813) (lf 864791188308672547) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 9371909855430677545006) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 666607516205088776) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 1107986674409717796) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3359067) (lf 1044943972181000240) (lf 1543577607)) (node (lf 90673421238059478307651596) (lf 7895963154052764991516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 9372062994310682837068) (lf 15772262603) (lf 15772262603)) (node (lf 7449976937) (lf 7969660049559096819724) (lf 7449976937) (lf 7449976937))) (node (node (lf 112710479093893) (lf 819740897712562204) (lf 1098997064119550020) (lf 112710479093893)) (node (lf 103916265447589) (lf 7895981175048344272936) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 972862741596012564) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775440055) (lf 7674737325460087685134) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 117659959222418) (lf 1116987276527599660) (lf 117659959222418) (lf 117659959222418)) (node (lf 1007679) (lf 9150449846254446313516) (lf 1007679) (lf 1007679)) (node (lf 193520556802136) (lf 17181376635) (lf 193520556802136) (lf 193520556802136)) (node (lf 1153061708313116862) (lf 891813891356016662) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 88859811120685952419553314) (lf 1144014371850010678) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 581699) (lf 7527172400960118521908) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 7674584199774221926408) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 8781587017975575740452) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 140753058463792) (lf 11208417415)) (node (lf 61026184060943) (lf 7084333436405832597532) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871693) (lf 891797947497889800) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990771) (lf 1062950676525318156) (lf 1990771) (lf 1990771))) (node (node (lf 1171593) (lf 1116978477548462108) (lf 8781623065464292442182) (lf 1171593)) (node (lf 65424633258007) (lf 8264952085320225423400) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 1071941933532561430) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 7674521155976508391444) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269899) (lf 918829992434565166) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 6715425586424339398702) (lf 4362575917) (lf 4362575917)) (node (lf 942183) (lf 1071965573368102982) (lf 942183) (lf 942183)) (node (lf 3227907) (lf 8560226081394077073430) (lf 3227907) (lf 3227907))) (node (node (lf 8486322024707295297670) (lf 1008913531800387648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520135) (lf 7527136373262611120182) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108608430249) (lf 936823494652854280) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506485) (lf 1098969576328527910) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 8781587019075087368230) (lf 1335431)) (node (lf 128104447385737) (lf 963882481382768716) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 7896107289032050409536) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 1107960283043233800) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3424633) (lf 1062963873617641552) (lf 13624254603)) (node (lf 4362477615) (lf 9150404801462079504412) (lf 4362477615) (lf 4362477615)) (node (lf 663625) (lf 1044920335097200652) (lf 663625) (lf 663625)) (node (lf 16443662517) (lf 7674521152677973508110) (lf 16443662517) (lf 16443662517))) (node (node (lf 1946329107) (lf 963862685005930536) (lf 8781713142954398154832) (lf 1946329107)) (node (lf 135801968320663) (lf 9150593959243499175976) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509769) (lf 972868789379727398) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303956185305) (lf 1044916484390289428) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 417827) (lf 900827139937992756) (lf 417827) (lf 417827)) (node (lf 516151) (lf 9371810776238875213870) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 140753058881640) (lf 1876069) (lf 1876069)) (node (lf 3358995) (lf 972867685371478052) (lf 3358995) (lf 3358995)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 129754720993328) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 1144031961552699459) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013001) (lf 9371864833728054919240) (lf 119311039013001) (lf 119311039013001)) (node (lf 8523735087) (lf 8707836055084459556872) (lf 8523735087) (lf 8523735087))) (node (node (lf 10537246859) (lf 756694358065217564) (lf 1107994367903711300) (lf 10537246859)) (node (lf 1482805) (lf 9371864809538799108124) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1062934733740933134) (lf 14430134419) (lf 14430134419)) (node (lf 113039213253971786519593046) (lf 8781397854696597929998) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 450583) (lf 900814488306475052) (lf 9076897092324469669996) (lf 450583)) (node (lf 136902151184553) (lf 9371756731943835041836) (lf 136902151184553) (lf 136902151184553)) (node (lf 1663131) (lf 134150821412912) (lf 1663131) (lf 1663131)) (node (lf 1720444884832141422) (lf 828753600967917590) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 99517413499013) (lf 900819991971561526) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702576) (lf 7084369478396991160372) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449944167) (lf 6124994647185017716744) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 972867685371641892) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 1044949469739221040) (lf 2617368583)) (node (lf 130303739125901) (lf 6420241642551826022428) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 9372063005305799114848) (lf 1679437) (lf 1679437)) (node (lf 7449944113) (lf 828752500785184780) (lf 7449944113) (lf 7449944113))) (node (node (lf 1171471) (lf 864776894858919964) (lf 1108015258624950340) (lf 1171471)) (node (lf 134702591025301) (lf 6641611585233067819048) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419557713788998) (lf 1107970730417373204) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 135805995245751) (lf 8781587005880947834894) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1543675913) (lf 1144021519279570988) (lf 1543675913) (lf 1543675913)) (node (lf 1548467) (lf 9150485875051465343020) (lf 1548467) (lf 1548467)) (node (lf 141302345490641) (lf 118757658394692) (lf 141302345490641) (lf 141302345490641)) (node (lf 17249067201) (lf 1071957876451164182) (lf 17249067201) (lf 17249067201))) (node (node (lf 100617059377319) (lf 900825483422752832) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 9371846808334429126708) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 747672308155727880) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 8560262117887677497380) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3457387) (lf 1108016358136594480) (lf 1122313)) (node (lf 91277957943850287122169894) (lf 8264925057125391384604) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062963875027697804) (lf 1062934733338279944) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16443662515) (lf 972854491232108556) (lf 16443662515) (lf 16443662515))) (node (node (lf 14026907785) (lf 1144000075715338268) (lf 1153049061244076102) (lf 14026907785)) (node (lf 11437512784544503578646) (lf 8264961092519480180776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076770979996205891734) (lf 90170355744804) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264583256) (lf 7674584206371291693076) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1279072875734867980) (lf 963865988708352046) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4094009373) (lf 7896017207143898185774) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 972891879123910736) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 9076734915458884042774) (lf 3326211) (lf 3326211))) (node (node (lf 57727112241189) (lf 1144019866924638272) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 9371810780636921724982) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117020816129425608) (lf 1107960283043069960) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424567) (lf 936849888703545382) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597579) (lf 3293509) (lf 8560262118987189125158) (lf 1597579)) (node (lf 1044928033423917192) (lf 1117004868713644108) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333810761) (lf 7896125303430559924288) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726093) (lf 8560181037701221892104) (lf 15906726093) (lf 15906726093))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 140751985377368) (lf 7453250302387237781643)) (node (lf 4362477609) (lf 7896071240443822080028) (lf 4362477609) (lf 4362477609)) (node (lf 6510223433) (lf 1107970729880502284) (lf 6510223433) (lf 6510223433)) (node (lf 16712114357) (lf 828752500919402510) (lf 16712114357) (lf 16712114357))) (node (node (lf 3556941829) (lf 1116985077504344104) (lf 8781695132953935151192) (lf 3556941829)) (node (lf 9076626847213796245654) (lf 7084333445201925619756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885001) (lf 1098969578946330662) (lf 16711885001) (lf 16711885001)) (node (lf 9187586568371679461560) (lf 7969930269934786052116) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1466531) (lf 1008905279020490804) (lf 1466531) (lf 1466531)) (node (lf 1040447) (lf 9150485876150976970798) (lf 1040447) (lf 1040447)) (node (lf 7315693637) (lf 1108015258960576620) (lf 7315693637) (lf 7315693637)) (node (lf 3473689) (lf 1107975676205858852) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 17181376560) (lf 10000343173)) (node (lf 24741897609229) (lf 1144037459110920259) (lf 24741897609229) (lf 24741897609229)) (node (lf 972891882211819656) (lf 9150593976835685220424) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203773485231) (lf 1153049057083326472) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552835723) (lf 774704902311346204) (lf 1062963868517138500) (lf 112711552835723)) (node (lf 11363464594523139899412) (lf 9150593952646429409308) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16443449493) (lf 698140415546802196) (lf 16443449493) (lf 16443449493)) (node (lf 113039213249465437307715638) (lf 891813890819145742) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 5838659603) (lf 918841537910636588) (lf 5838659603) (lf 5838659603)) (node (lf 1116998273120780456) (lf 7896026213243641315372) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6241755165) (lf 108864000450630) (lf 6241755165) (lf 6241755165)) (node (lf 141304358953199) (lf 1153012774138593302) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6641602578041397330052) (lf 963870381587324982) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744825) (lf 9150404814656219037748) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986864231) (lf 7305586267904576503816) (lf 7986864231) (lf 7986864231)) (node (lf 3227941) (lf 7969885242734605287460) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 1107999865461932080) (lf 4765048839)) (node (lf 846771849111306380) (lf 7379472334386467536924) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 698136016694919176) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315529777) (lf 101164465389580) (lf 7315529777) (lf 7315529777))) (node (node (lf 122887) (lf 918820090991370268) (lf 8560226107782356140102) (lf 122887)) (node (lf 9002857885867424759972) (lf 7527055300772736909352) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 101165472858134) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805189939383) (lf 1153049057485979662) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 153933104447496) (lf 819750800632234030) (lf 153933104447496) (lf 153933104447496)) (node (lf 1564843) (lf 9150503889449974857772) (lf 1564843) (lf 1564843)) (node (lf 15101272273) (lf 134150821412932) (lf 15101272273) (lf 15101272273)) (node (lf 17249018081) (lf 936831191234412566) (lf 17249018081) (lf 17249018081))) (node (node (lf 127005875314855) (lf 918841539252813888) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 9371864822732938641460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 7674593206973476683784) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457327) (lf 1153049058962374692) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205152082650513412) (lf 3457393) (lf 108863999754308) (lf 9740205152082650513412)) (node (lf 131403384938639) (lf 7084360458003596869660) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436399631) (lf 140747891343368) (lf 5436399631) (lf 5436399631)) (node (lf 2007157) (lf 1153030365653811212) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 783718697226534947) (lf 9076870049835984470086) (lf 1204243)) (node (lf 101717107957911) (lf 9371810772940340330536) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 936838892849070116) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775554793) (lf 936830091722620948) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 157234323701774) (lf 1008901980485607470) (lf 157234323701774) (lf 157234323701774)) (node (lf 12685058221) (lf 7084369475098456277038) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 1098992668690514000) (lf 1876163) (lf 1876163)) (node (lf 3514795) (lf 9076861016248450646038) (lf 3514795) (lf 3514795))) (node (node (lf 26940786647049) (lf 918844288233209928) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453701) (lf 9371846809433940754486) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129196200) (lf 936849886690279432) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3440955) (lf 140749837746214) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p41020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b260eb8648a58f0f3c373925d09963f3c2e083e8a58b0f3c0ca85c903a60fa417484cb0dcd4aee7e48fa5256e3f2495d8f8925820c3495fc15d257d4b0e13480e6a57b17240ca83cf0f0e1e343c588a1100e215c434882b0f9e0fa40e884cb04d24af437352c19f7a17240ca8fc900a63f4c95a882910ae1f3c0e982e905e6057479792bfa36a3bda95ec58b0cde191c2bb86051f9d4aee7e485d125733e948f692b782b63cba95ac3cf0b8a13341f452b38e063f52958c6710d754a7e94f8520a55f057477b52ad82760fa2955c3e12553467441252a7900e20aa952c8570f9d4a8e38d8fd4a54314bc239529f8ac23f5226fc4e509be14e294ec4831f9d4a6e186814aa53309b40e85297879a168c1f052958e4e0da227cc73f1fa913de27b852d09f14a4e03991baa52312bc27a527f85e649fa947c3fd0bda4a362cd8fb4a51700b40148e5aa513171426a83e8a50f215c3c5432180c6023218fc31f06ba0c82942c5ab0e2217f2941c5ab0e2617f2940c055011e001a93fc19524ed49f627483f8a4f70034004814aa4f300240a652778b7a016c0e947018ce61c0437343f387aa0fca173c06d07ed0b8e173835705c549d68a68182a33701cc8cd415389ce0fca0a7c153002a053a939c6cb23d149c60cc8045037d483e1c8920ea4df0424097526d894211ea3ecc8810fb10c1e2dd85ec86030c1c1808368a4d70e9c18c5269821205320d4c193006609240d452678ce64972932c12b05c11ba631a90788dcb1b942c286e8a4c7416482d864f20ad49861d191aea4bf417482b86f520a920164588353102a20123fbc8990fed49762e9873f0dc5496e37186e1062e13ca92cc7450746191292bc4b10cf9495609784c4910720944508882a4a70b2c0975251833a08bc012524f84d2191a926c0170b29492e1e7805f07d1221643c8884a4930aac1b4524786b60d9c12f52458336175c2ca5243a2ba1e12920c20d0bae01940f5523f80fe1ef63de888d91421e1a3f2c88d0fc948f68ae886ea47701fc411889f0f0948e61168280a46f172c2fc52358326464c0d65233871e0ed244bc37107691dee3bd889687bf0f341ef5231913e208a917c53708e948b60c981a8a457125c33152298502191a913c5cb0bed48961e6859b082a0f7a911c7950f7d48862cd84190bd9487e354872ea43b112c29d8462a41f483c2a7521b8a8a1b743a652198e960c2c1445217872e04dc0c15215873603840c252138d4a1a542ca52118aa2483e1db920d90c2218c408520b874a150c3ae874d0ba60df439892078c1247f2235c543240d1196232852508d5482634e8732a40f1d74902c3a50e9d480e26d9201a32e1eca8ffc4990c6a44728fec72f0e6219cc2d785948edb066402085b305aa084c0e2476b800e1db43b551f380e247ca8fdc6c10e9a14b433e51f98aa21cec8fbd14b10b147d642e879d91321e728f9c3d509de17641fd51f187561d428f7c5ad041617ea8f6c19b0612083c0f651eb8b3a06a28e3c3d5238d47a61d4874aa3cf139c1fc51e58d7615a42f651e38b5617e28f0c2b306d11c7e351871ea3bf0f5421585cf07f14776155831aa3b713a41fd51d9803605328ebc10902a10fd61ea83f4a3ab12bc29c51d3845a097a3bac775110d474665c8538a39f215c40f51cd91421ef21fac4e908520fd28e5c42b2393173c8e151c789d210a41fc47c582160da23bcc7790f89027e0b7809e909b21e442651c587aa0fd28e1c3d507ed47062ee8282a367066c8d951bb87aa46ea8d9c1ed0ba2177422147afa3661eba8dfc62f050d121e243915b8efa1ed23c1c7830f5d20ee8ad883aa37b182432151bb8bba0fda8dcc5db03d907be0cd81eea36f043c0a551b58212052a41cc8392367229c42c51b18252048c01251af845a0a1a8d6c3d507f546ae1ea91a98bba0fea8d3c4a108e946963178668a34718bc30b8668a34312bc263519f90361e5644687948fe3229c41c47818f021fc28cec8a11031466e2ee81ec907f229c41f51998ed2216a3bec77d10751f5e45187d68f071e0c42c8550908f218c42351978ef6210a8cac84710c61fe28c9c81f10ae1f0a425c8191142212a8c8c7eb11321e9a8c7c5e703463e628c6c8a50cd1462e2e98642a31308b414146018b9a17da2ffc5ff0af218028c3c5850b16190a8c2c5790af6190a452c8a5114e21ea43fc77d10fd460e39086350e6d46061918363051545fe0ce819f06d145ee39083930c6a45ec1da517d845a09928a3c721228d45ee3d5873aa28f18d48a351798f8e227c40b517788a214e28b0c3870c561cca3e9c38d22c11e96405876991461e92115c7690fa608aa8bac1af22e70dfc12f5171858645be40587e991461fa28b6c3d707b214e28b5c2c922c945a603883f6a2cf0aac8b2c22d06fe0da28b1c783107e136a8b0c2a505ed457e3dd915d913e1f1a325c7ab0771192632485830c950ece1d988138f02204a3f1c7810fc5219e3b488670aed456e44088ac8fbf22043ef5159821200928abc4af098945463909150a2ab20248a9c8a70f5d454631a839f0e76453e0c2914d915e1ede43187b6a297229c452514986fe09828a3c3930e760edc3d5c8a5114e20223bfc77f0f550eee24c855087730eec1a183b8a28b14f41b88174a2870e440c15141889e11ca89fc38d077144f630a83670a71) (ReplayFast.packedGroup 6 0x3e92989cfc908023ed2988cfcb2622086416583fd0bfe3f2a988c2cb1b9e10147da5307832a4b6c0e882e904d2052c00d80e6903f055c79747fb807e02322b5c8a70ff60d4a165cfcb0ad6207c16552d18e3a4bb240fc06d1d4a019c6e780711e5e01cc7c4804b00324bb47ca842f0b9e07e4968878b10ae1f3c96585c702a63f4a165c56b00963f2c7de8fa50596018c0328f2f1f124c1c2e486ed0e3a1c243898fc91fa63f4426792b50ce20bcc40f530780ca3e240308ea51f2a09ac02580631e5e17240ca8219079e4c1c7e484cf07d2209441488a110ae20643e781d505d20cf47da81591dee0b5c7e89297006a03d472d530780ca3e240308ea51f2a09ac02580631e5e17240ca821901ea396c9408ef725f24c1c0ea82e9067e0f1c7ea5281820200c494042cb9f9615ac7de82cb1f1217246e793111f2a01a4752804b03f24b2c3e3889f0f0a4b42965c19503f24b2a988cdcf1e5e4b3c1658fbd1f12012c96a807f0b920f3c3c6878b100e215c41587cf07d204ec96d529d8ce61b82165cdcf00de3cbc976806b1d4a01bc7978fa5041e17447de804b002e4b3c38e81571dee0b2c1e7830b1fa64b5c94442cb99fe0cf419f81e905960b441d1836904f64a7296bc8251142206496b530d8b524b7296bd2f925ad4a9e1ea930c8ad715ac6e78fcb254e4c3e1ea85cf261b10cc1fb530b8336466a95cc6bb25721f42971c6d1063d4a9e7e592e3254d4c261bd825ea5571b4427b52a79f7a15ac6e78fcb1f4a4aac79792c71f124c2421d8fc91f6a03d472d8035254d4c269558f2f258e3e2410c808d1f6a009c10c85c900be065493d80ef05d23e54752826b03aa479c2cb85fd0b964a72955c219255610ec7e48fb502b23bdc07a8e5b006a03bc7ca8ea526123e240999280a61301741e78cff033617440f681eb06160c0c17e8fd3251220944508819252e3f4424182d71f9e0d0413d83c306d14aae02e8219079e02340078027007e00f47da8ef71cb604040778f951d4a4a047c485d103da17f418585971fa64aac94452a78b92017c0ca83cf01de3e54752808f04d64c240a5814f01fe132c00383e9254e1dda984c5c9032a0ba418681d51fa61f4495392b4a503172402f8195079e09ac94087770ee6201c42b882b0f9e0fa40a281d4a60f0f3c3e488a110324b5c01a8fb4a60b15ec32353038a6614bc278530186c60a0297fc0ef1d494bf61868150903f20a440f86baa5f312fc97c52fb85a20d0297bc4eb25994bd616b8340a5e70c3419f52f185a20b2c1b4527d8b9e0f54217927ca5df161c2c48024a5d70f3c179928925b64a969528828a3cf0f3c3e488a110320f8231dc3d50b9a10bc8f3456b9f9618ec971856b25ea15ac0f885970ba217e22b5d2e30ad54b663608594a583014c95a456b8ada159c97b856b25824bdc2b585cf25e119de33b8368a5833e2402892f2862b0c4418a83688ad715b42b38fbd00a615ac2e885cb1f123f3c967807f0f16215c3e792eb03a115ae7de92c100a64bdc967807f0ad63e249778f948ad73f4c029856b259e01fc3c6880710564a2496c8f2ea5834b047de52ef8ada159c3c588570f9e074413492eea583014c967807f0f1a1e2c403885710561f3c9608f89258a19cc97ccfd10b463ed297bcfcd0b3e3ed28f6c07f02b60574013928b1f4a3cbc77b817905ae49ba31dcfcb23da18ea95cc807112522462e283cf2512135441486bf103f215c4484775833607b2342c02f252e1a143ba881e9113227c44451eda5ea47b495c92bd23db3ef40f88fa523da4bd67c492d583f23e528f6c053079e066c2e891ed03da3cbc1858fd325122094450881925a94bb60ad8fc8a5ab0f3c96792d6a577006c06a463b9f964aec31d92d525c74b8c7d252d58b9e4b547e98fa525da3e240ca80510b8e4bce968878b10ae1f3c0e882690b9e3e54977c26d0d663f3a976c5a925c94b76304862ca5ab4bb42e792c183363e9410792b3861607b231dcfcb25e63e2431d92dd25664b02359c6090c8d18ee7de92cf0b92065402983cf00fe1e1c3c6878b1142201c42b886910561f3c1f492db03a209a49778fd30d6615dc301863b25a94bbe2e4819503a209a41e792eea5e73f2c2e892f31f4a1c748f692b71f914bce7e585d125764bc62d492e51f494bbe2e692c50b1619bc2bb863b0c8e3f3a972c20f0bf14aee7e592bb25ca4bb67c4805125a21e1c450881925d23ed2975c26d1f294ba61e6802f07c14b9e39f8648a5cb4af495ccfc90b9e4ae2971c7191fa922363b487b08d7b08d41b446b9911a20622b7c6bd0ade1ae2970c02f252d4b7e0ca85c705e6074a95ec5cf07aa10bc1fb52bb9f9a3f2c7de92bd25754b6e0ca85c903a54b1e2e891ec89f313e47e752bd80a64b3c03f878d100e20ac1e792bd1f124b1c7e9928925b63cba96ec7171fa94b6e2e892d9a3da3e9296bc3e11f694b1e02992cf00fe1e3440392bd1f1220ac38392c706163e92963c5d11f2a3f5496392d70b823f3c39f9186a5af0f3c1f484cb0dca1cfc3298fcea57b014c967807f257a3f4c2e48195079e1e1c3c6878b1142201c42b886910561f3c1f481d303a21acc13485770c06181496acfcf25a7172c32352bd8b920654029870725a21e2c95e885705d21f3c0e952d180fe4b3e0178fb4a57b173495e52cd861a053a965c26b03a1)) (q (ReplayFast.packedGroup 6 0x3f4c67f928a90870b2c02d8f9503f61f347e485bd032a0ba41798fd323da3a9413581d10fa2201c43a82cb2352210a67fd2cf05951f3602d87cc82f70b2c0878fa5041a1f347e48f2f19fe056477b803f0cae3f547e7827d05a24a540bd812f0e1e0434260524180ce470a7e6c03907c11f3608781ed05964a3c218806709f317548e141ed83da3f3437682cb1f4a13e47e486f30dea3f4c7e88fd5061a19cc94c44f99f2a3f3416584f90f9a3f4a27ccfa503da3f3437682cb09d60c34372865709f107b61658fbd24823e547978fa5251a07b47c4528d9f7a0b2c0fd92eb257e3f4a7e6c2cb1f7a49047ca810f251a3f340ca82cb1f7a16ec0fd830710de227c3e381d104d64bfa411c1950b760f3c183886f113e1f1c41192ad03a5459e1d39166a483100c7da427d841a01940cd92410bae09ec13e92aea52b0f1497d4fcd9f4a3e247ca81ed9faa043c106806503360b2c67f865d0cae3f347e792410bae09ec13e81ed05fa4a52946d28d05954b36032820d23ad4afe16586571f9e174c94552b7900e1f42959c1fb1f294abe0f692a385fa0da294cc2cb24ba4a3e7e7923d8cae3e528f6c0ef021d0fee2e983fa8d6f15a435b51e78072479a8dcd23d0bd90c5e0cd8317237147960cd830b0bb607a28ebc19b2565054e2ec815287c30f342cd83e0a3371e941d84869879e21a26e7c5db06161c02087c10f1f29224e1e683e090a706540e943fb8e7e1b82087cdcf05960814087842507f6132c8cd8fbd1f4a475c42991ed1f12056c797807109de3f4c379815d1dee224c17491b4912716f40ca81d30fa2201c43a889323c947b627392b6a3af3e946e7810f07f6132c8cd8fbd0596178410f807302b63cbc18492bea3530b2c37686f51fa23f54339925d25a9466e1658425040a0f3c2dd805307d220a44118857113e21cc3c28fcb23da3f428b4c179025d3f2e2cc86f5060d0fee1658dcf021e08147e58fa522d2214c0ad8f2f00e2139c7c485bd07f61f44403887502ba3bdc8eb830d1fa61bcc421d2211f69139e0cd919a87f70b2c2de83d5040a139c42183faa2d33f2c1ea82cb0bc2087c03991a89f970b2c6e7810f09fa17847de84451f4a3f2c10f82cb040a109458184cd1fa6133c9668f2e9f974abc0ad8f2f00de0c248eb4869899e0fa2087cfc9021e4a8c7d248438bba17547c48fcf103f065494c410f9b9e0b2c087841d1f69139e165807300da3e2497c8ea4821f45a47e48dcf09ce3bdc08784e9103d043e6e78fc910d245a42738ef71f4a214c01582cb040a055c797929f021e3f4c421807e90a7014498d819b1f11210e421878c821f01c42ec92f3061a0f0c19e81510e02043c1724843900e21d47e5478b89ae14ac421889910a5139e8b48fc910d2373c16582051f4a1e2c27384e91fa63cbc2dc804f26322c14968928ea6330b2c3778fd11faa4c4616b83c706811e2e7e48fa522d221a46e782cb040a1e2c7978071021205441748309061a3e247e981950b7a01440e987d1100e21d47e58b05097e1bbc7e84fcb859608147e5478b8596013c96b8f890f164b3e2ea92d48f170b2c10292cf0f1601fa968d3111f691e2e16585bd0f16215c3e792d126314c6e028804f1f123cbc8cdc30923354be62de92caa5a301b48d651699f92373c16582051f7a10449688fa50e161c547e98fd1262621cc42b878b22d21bb497c5319a5963a9297cc0530596104410292f91f6a4c4418353138b321bbc18352d58cae3f3a968cfbd1b9e014c96852b38bb64aca945c2cb0cba195c7e68fd51f9e476e304873f0c8521a616585e104464a8c4345169a5aa3bda434c2cb0bc2087c4348f2f00de45a41ea85dd23b545a616585e1044621a4797821f1b9e3ef48b485130612053a8b4c053059610442dd83cf061201bc0cd814f09960fa4411889f0f0a4b5477b810909ca014c67f84df22da45a4013928b012e009296ac05305961044102802b00fd21a616585e1043e373c102804f25aa01cc2ee91c307fa3ed496b84e71fa616e44349311805e0b2c102887325db215c3c5807ea5af01cc8d552d59b9e013c968c2cb0bc2110494f92cf05963ef42dd83cf0822132c1f48823113e1e14102807ea2d30b2c2dd83cf08224a7c26592d707d13f2e16585b910d34a3c3e6c6ef0cba3f547e887251f990b2e98882cb07fa3f2c2e783d522d23e947e588690e263f443848fd30ce24c4c2e3871d1f921bb40ca931105960ff402d84d105e61aec44788790f9a074c0f881591dee4b446e780670ff54b467d28fcb25a221a67e593110b9e0f5416583fd10d24c7c6e74869a6264b547e593110b9e0f5416583fd22d221a498982f325da3f4a93ec07124f921a61658fcb1f2a4c8c7da83cd0b523f342d58fd10b2e4c4c02881952622173c1fe931900da3a9413581cd0f921f44450880710d2224c98d8fd30b8e19c42bb86051f9e0fcc26586bf0e6a461225dc4bb0a714c6e7da82cb08364c6c7e453258b9e4c761ea931ca2d345a4797532385960ff47e593110b9e17da976d31b25d94c861ea807109de0fe298dcfcb2622173c1ea931b05954c4e7e593110b9e0f5416583fd26263e2298fc06707ed4c761fe83f6a6370ff40a95319a6220b2c1fe91c91f954c4e03983f6a6233ef41658fcb26223e9438e9312a62f084404653158b461a2a988cfbd2622) (q (ReplayFast.packedGroup 6 0x4c6c3dd915d1f9a4c8677080f125a94c6e019824324594c3e2d981c4a5670aac1d3831c9c934c3c724842d26424aca724d30f00ce4c6c7248fe12653010404653278af2070a991c37f22f94c86965930ea63f032c23d531b9c923f8410990a6a63311fc87c530fa5f643e4077847f1dc14bfe330912c9c93435c01d85a7224641c407780fb01ea3b8488c8e910826090c22d808f1c914bee07d9118a5f3017c2e4881ea5e708040f9912d25d7409c1fb90a6a5674acc89652db8b4e48b48c98892a5ab198488c52d18ba216b4967c77503d607148b381c2a597019c98752bfa39a06aa959d1190cc241c2958c03b1125496e2de81fd03a13e5639f8f94a33f00e41ee4fb384fe175c0f74ef784fe3bda434c05d10d13ace34885949d3f19c494b86bb1006207212bc2570c1a3a7a756c3a107913aae2a787fd10b53aa615992569d4308d42ca4e9f812a08da451c8a300023a8474e86610cbe19647548eab1d663ab48d487191d3d3e8e2e98fb29147000423f88a29f3704cc3b54e958b3e023c01a82471c9302d48cf83de914700047248ea11d2a496c4518f931f46197c7e18fc70e3246a274ac43300ce3e6c3308e949f37019c7cc86551d5e3e6a946c549031d46e68c29236a353172c7eec5a90bf13f462d585cd0dfe17e277ac3a906d11bae8c386ea9d63018c9344eaf8baa46b2751c2d709813a860458e489d3719cc37e83fa9d2b12048d685d51fb9392600091b91fa23a6c032889f25963a54751805d23520234013803d007e3a84724845b251a3aa42e88ef5250a3a7c75792cd0b463ac41f192a910ad4a3602e928d09aa3ac48eb8e9ea353083474f4ef58ba2084477a928309913bd677a81591f4d3ef68ce83e09e5f04940894ea7806a3ef274dcfd1237200048d4923d25963a5474d8ea31e5e172c95f8e9f25063abc95892b31d4d4ac62e4805b099e0fa441388030bfe1bb43848eb105e64ac2965c00108fe46a491e800125963e8c7e387190bfd4b2e23f8219247a3e8a962c139026e2fea8d4c001258a46a2963c13b07d14b16929800108fe228a581c13916054b0613581d0a57f086474f52b38e3a17fa957c5cd0e1217f2956c7170bfd4a762e686ff25394a7e1588112a5333ea47c381fb1f1d4a3e2b383dea51b00d42dd8fbd25174aa41f452898a6611d293bc29d228d496e240847f1f89494e03391c4a47b019c44c522588a2027a90eccfd0a7146061d39180a4370d8c19152198ee61f3a905d19d07b947be22d83dea37346e400691ed80c605328f5c5a90bf5471e08b876aa373018c00091c52372023410c8e9f08fe3e8a8dcc063238a0004451847f23533aa43308e9c9fab21c47e9d19d11253f4624b80009f9f454c0c14fcd80ae09ac2de81d09f9706342904fc9a54a396a7e0c5611f413ef622d92249f6b17c438387110cfa165205bc0b700493ece8c386e09f4b46149134f95a30e0fea7c4c5cb23793cbe23f847d1d593bde2eb81ea914f229c7df83ff1f6d229e20984071f65228e7c986611f812286174814e913f17741fc48998b9e0fe2448c05f2589223e2ed925a910301848e1468588361a1243cc3a9243121de02e889090db10347e5486b809a4be2431c0512595218602f92ea90af0f3c94448558216494a428c19323d511ae905846a909f124490e41a78326069a0d6c193035906ae0c981aa87b70f341ed43dd879a0f721f1c3cd07c507560ca81d4839b06540e643e9879e0fa20e8c19503a1073e0ca81ce8e7b1c8439e47398e421ce239bc7210e6d1cee390873a902b10647e647b9902a1ee23d6c8150f591e8640a87a0906f218c430480790c620da3bbc8070eed1e36403878c8ee7215c3b9482990ae20a2303c8810c0d02464408090906b220441a482f910220ba3f5c8990fd51ff645187fc8ee3228c3b84833914620ca3ffc8a70ffd041e45381068fe7229c3f9480390f2223a3c9c8a10f251d9e44f87668c0f21dc303457790da15da400c86b0aed14ae42a852a8fff213c29547fd90a214aa1a9c80306a51e5e3ff83528f1f20041a947718ffa0d4a083c797020d02463c78090800f1dc4003476f8ede001a3b3c767000d1dce3b980068eef1ddc0034ea58baa0fca72dc05f25b521be20792c085cf0f5417341a98b4206a21fac07107e9210e03891c6903317448f7411382da044a11bc19d046d07ae0cd81ea83d3066c0f4445587ae11520bec16b02f9071e0cc81c6838b06640e241c1833207020e1c19903850fe61ea83f8856b067c15a41bf833206fa18bc06f062d1f1e2ec932087ef01bc96342cb8752486a0f6c36306be0c6a000c0011f7a07b402c8fd084cf09fc324417b895e13c2000c10f02f6000437688431f9210c47974001821e05ec00088751f4900067c482cb25660b2c08783f71f6a10c47e483fd1f1216f40ca922110e221bc450889f10321f1c1338001006a074472d8f9504d603a475243f787aa043c0bd806307ee175477b8fce9fa347b47524f2f89d24a7a77bd23d059533fe34e876490eb0834273484382f60b2c37986f51f4a3f4c7e887d189de17643e6c30d0e01099e1f082ca83a716f40ca91b903a5098e131835904cd05ee0878f2f02f6015497f417b8f9a05ec7ca47cd9e5e0b2c7c4819500b61f347e48f9503f6210c93b87d1100e21d416581fb03da16f47da92210de6) (ReplayFast.packedGroup 6 0x4e0489b8e491c8644cc06e87d5204e479c89685990b7a4bec89186f50bda21c48ce92e121ad4cb6770882321f244cc2ea91ad1c92390c0ae9123260f13a49974823a14e392472193071e5200ac411912d0b5a44cc06e87d5204e014497d90d7269a4e248995307904644b48f3c04726be429a411d0a7226603743ea90270b923b847248e4300a24bec411932d05a63dfc79493071c92390c015913301ba1f54813805125f6446697687ce904744cc06e87d5204e17247248e4300a24bec4118f7f22323ca40ae9123266644dc38a833d05d2435c429859b23cd4cce7bf913301ba1f5481385c91c92390c02892fb0b324ccc0e2927b21ae0ba48f38852a66716647248e430b92014497d91330af215ec86b91e725e7493c0e851199dc2066406e804702124e0c0e281bf0afe0094928809304c9208e7248e43226603743ea902700a24bec0ab8f29008e208a770ce491c8644cc06e87d5204e014497d800900da01a487c8f7f1dc244b420890a7265a208e0e2859710461bb41a083c722713bde01783e09dc303740348f7f001216b499681c48fab01ac77b40dd9c92390c979902701ba1f540fa9119008e3f823eac7d51c92390c770804d21ae00bc03f878522ba4bcc81393330faa39247218ee1009a435c017807f0f0e46742b38892a6674b0483852ff811e07348cac13d0ed51f5686b8e491c86106c8919133083a44b42e583fd270e4bcc853871d0bee15ec8c2864707560a041ac873284e7167401685bd009a1e1c3c291cd22ba21440d5886b24b6214c152837304e209cc2b587d5049d446606e92f3204e392472181f503fa3f84853935f2259037606e90a6820b00ac20d889281bb03747944103a24639240ae8e4281bb3924721933b1c92390c0ab8ee125fe44b47248e4300560134979902703fa446403f878522ba496c0ca85bd09fa214c13980dd21f244cc2ea8f7f00e213a48d640dd8056013403f878524621e1c1e783e901ba1dac080810502060bdc8ca84daa233392472191330846104488c90f90baa210c99752ff9c92390c01592f3204e3b84026937d1fc207d499990f90b9241c496087cf250e4bfc03f537da0e208542d691330b963924721802b25e6409c770804d03f24ccc0ae90f92246172438e88630bfa4d8e3e783fd25d94bce7248e4326fa44b485383f71efe4bcc9be912d214e41c47248e43271e3f840ff936321ad4e3e023935ea6c74df489690a7041e4d847248e431dc201349b187c3250e01fc1fe841b0bfe1c748915363a2664df489690a7271644dc2d293611c92390c7709071009a4c6c748936326954e362d392b0a71716ac10793898e2648da9c3c5ab1c92390c1fe841b0bee1c44891538580de0c243ba5383808e0b640df838524dd4e0602385b305b607129bece491c86435c01791330bae4df487c8073263a166c770804d20e208149a5537da1ae3924721841120e20814770804d26f94dfe2ce931aa6fb00bc9bdc59b26953f4e7e98786a6f31bb41a053778ee2202c1da537580524dce026807ea6e3081c273536f85aa0712270c02900fd137627084dd0a714db622b83dea6874bec724807f1c8544ce8999343225a195c8385369840e429a9b3c2d3025d4d9610790a6a68744cc9a190f926ca11f40799118a6873924721934325d7013c02892eb1efd4d0e9a19365266e44647248e4326d24d9c9b5c02f21ad4da67248e43082e435a9b3d07122664d9499b911900da4bec7248e4300fe1e1c3c2919d22ba207c813936926ce3a429b4d369008e3f848f790d6a6d3367486b91ef1fc24b4610592d0903f170c40f536781d64d9683891331c92390c770936522ba4d6c81384810906446487c807323954d9685393611c92390c838804d25f644cc3c287bb00fe4d947949333090643e29b2d3631d220ff47248e4321ae101420d90f9224612fc89b85a3263647247f0800926bd4d8e86b8e491c86105c07c9118a6c339247218027005a00ac7f08f2926bf08542d6935d85a607129adc5c310c54d662d5870d0bed4d5e03891c8a6ab115c9a9c5a707bd4cde2e79336a67f170c014933ea3df169c8f753518e2644da30ac44f0c294d3e155831ca69b44dc2d1934b91264d26410878d00fd4d1e1fe92daa68b01b48e45343a6663ca29a0c5c300a24cfe13a933d80fe4cae92181d0a5f74bec995912d1c92390c83881f903fe409c8538fe107ee011c9798f7ea677057489153398e3a10d42ff533788560b9a99ac5cf0e3a10bc2fe53339c92390c0ab815d1efe49f489153318e3a17e2997c1571efd4cb67248e4302ae429c1698f28a6573924721820520e14c862ee81eaa5f7392472192fb1fc207fc83853199c92390c97fc40521ad4bee7248e43214e4bec81381f920e14bee0f88e491c8641c4102912d0b5a0fdc0e28f7f05a64bce0ab8f289c9303d472481f1214e0834813907125e63dfc02d8219225a16f41098fe11d2200cc12188510f76457496093209c934bec74892f31efe435c1e6803508b639240778ee1011e015497f806726314bfe9798f7f1d2241c43fd808d1e5201040808fe10326090c3b3879101693926724907108764bfa979ce4920e24bcc21b843b25fe4462979ce912656435c838832100823f8413192f304864bec246845b08f62b32995d0a720e207c41098219041a3f8489690270b3a)))) (q (q (ReplayFast.packedGroup 6 0x5b40b7892512460092a13c245190d509609c8180a43f0e0c90f542385aa0702a10c0af02ed507e248853b015e05dc41a9406a83b16bc260541b871a0bd41da94198fee2032a0bc60f0a7150560ce819b0501504e29e8fe0a8231c8429e87fca81f12bc27d540d895e144c261540b85b64f9aa04c3d708e5501e29d93aca80b1a5c3538594a807390c8fb854ea803111c21f85cf23594ffe8cc854ea7fb1ebc2a940cf819e05f29fdc5330a5e13d29fcc18504a31ebc2a7424d84a20d1c12653f7a17a38a420290dea7eb1d7c9f9c69d27d94fc60eb8284a7df182c22a53ed87121cba9f5d14b27354fa62f0821ea7cf16cc0e353e587560a2636485450e990a16144835f05094f8e0eb831ea7c307b414153df8b5a071a44ec49311394f761d5874e8f571eac39c53db896e044a9ecc37d0e614f5e31b93d5873e1cea9e9c5e7053641ba9e8c5e70df51e063c086faa07740dc392903aa79f0dcc0d182c6a79b16c40e153cb81c21f8e13c87e309114f263b18730a31f0a6c8c748058e421abc15288050e714f1e11d82bea78b0c2403791b4a7871cf48a68186a37f035c8df47e18fc209e29e0c5b103814efe365874c8fc31edc3f042c18536068c125835105814ef631b873ca7770a9416053b983824ede2d985b10e654ed61138291049d4ece1c48730a763452c99453ab8fae1fa49d553af86a208ec16053ad8896119a9d5c24f06a20b0a9d4c75f274f1a7c39753a58b5e4b7244ec39321f11e063c0889ca747185c39953a183c649aa9cfc3930e71226e41b889aa6870e1c2a1875507521cc43a6874f0c424d0a9cbc0c3272d4e7611683ab050d4e6e1cf9328a73317442fb5397817200929cac1af04354e4e15582e0a7231df424453898d3a4daa9bec52f08ed43e631a90f8a6d70e1c3af872ea6d3112c23053658bce1be29b0c7f70f654d460358286a687174c8fe4fed83ea3fb299dc81311394ca631a873aa60f1ab439c523d8bce48f297dc5b103894bae0d792d50e4a098296ac1af05bd48f614a9034a3cf21fc335518d895e13ca89cc44b091144ce0358024a25b084c99451238196099287cd18d0e75429e8ad84888dd7174c375507189fe154a813c5d907e520ee41d84849fc304740ba4f7f8e7620ec244461384ca027430984549e7312bc26048ab8ef622aa25cc4b90a713a4635a87389c9304ec17b4e4387321abc39c4ddd8ba207a23f1c7e3107920d641a87a8908f211c4574dbf8b6607026dbc77b0df5367e22a8538821b011c086482382621aac18e478f83ae0a02308c32b065a17fa226c5ad03810f1603891c485e30bc41e2805f00ba36da1e2c2f11bba016c6df42f1809e01440298f3885d7169c98d41418b5a042e02081c2820710cc91e40dd8b564c62048d13301ba208c08183c51dc243e404885c926ca409a048d1e72246184489c913301ba0f1477090f90216040c41192fb01ae39247218d9f1d223dfc8388f29214e083c813807f03260f3c3c38785239a4574918922d1cb60fa4120823b05e20bac0a0878f0ed611340484e91a0e244cc06e83c51dc243e47f0878522ba44b403491e72246184489c810b25f639247218f291d22024c0734fe1a24644e47f051e7a14e18441e291330206172c2cb85a526a217da308c1030c22208a8acc06922b144e60819361214d44b608592fb01ba44cc134827f204e435e2e481d0878b0f148384fe182164d0a1e2ce491c864bec08583fd21ae00bc1e28fe10b4e3ca48f38e909e5348fc98d43c582060f1441146119fc20f1610a90a68217040c72492eb1c85040e7248e4325aa3f84081804f00a2014c7bf902721f24dc48534103a6d643e40858f292266175406e806d1c92390c8d693070216040c794410ba6d643e489985d501ba01b498e8e491c86042c1e28e910052184494393428c2344b486b859b26d643e408591330baa0374036931d25aa3f8441192fb10e64da21e2d0d725aa3f84023819907aa03740368093004a04247bf9133225a175498e8e491c8600bc2cd933b250e21cc9be410b8dda429c9b590f92266175406e806d263a4bec7248e4302164a1c86b802f00fd042e896882325aa3f8410390270b7a0b4c9b590f925f6392472187cf24b6214c13482e9067644cc2ea8d9d0c92191c89c87450b1618441e2836902160ad29bed2d51fc244b489985d501ba01b498e882325f64da62f685bd26d2409a9b5ce491c864dac7248e43225a10442dd93430f0a4574918937d07d14e1e0358fb2a70701a40a6537d89964b547f0882326fa3dfc9b492fb204e22864508e5aa6fb208c97d813b214e396c1039026a65f04ec72d410d821a04ba96ad12d265e43e496a8e911c92390c97d8053082241c49afc02d247e4dfa96ad12d01ba41c407692d4a65f037499780eb1d214d3613f80e6a6774bec7248e432667013c03f532fa25a44cc2ea80dd00da4c747248e43005a068441192fb20e24dfc111821f0f863ecc943830900fe013c7bf532d80a201fa411d07122463924721913301ba1f54813805125f6208c7f0802d00fe1e1c8e691e71d224c6c2d390d6a633172c38685f8a3cf03ac06e51378a861d32891c0dd22660ff4770931921f13b8603684f8904744cc7248e431dc2208c1fe84f921f2104489685cb0b5a17ea411cee12266208c87c85d509f246b4289932d1e52) (q (ReplayFast.packedGroup 6 0x141fe80fd1dc25122002c1ff0b424c6c3df8795048e3ca400294430169516e98c81ff0b424c6c3e19287227a02ac013816f2396516c794937500a60144657934d1a25516e1fe9449080a103ca2d8d56a8db1c646a1545b8a6e11e46b1855d095151260ff85a126361f0c8e780272891516638b8d74a89351246a854419ad2106c6a85319a27a091c055835b06ce099429b94412632516402381b5042a11e4a2d946ca8df05ac08e8a60a8db05ac5308b2f28d7047466354698a6a131aa2dc45f1a79516603b802706b633d410d80510e6607c42d5871328b2172c2fb8cfb07fa167c9a483dea8b3117c67d5319a88244f4a2c945b0b564c64685545b86b61ccaa2cc0ab06b60d9c13285370a6a011c2d6847928b2508c2635459848e343c69e81f928b151560b7934ca8835104105945aa88344f42e5835b06ce09943ea8775288216b422685f910320ca41fe8cab1a7a3a5622f8e94a8831f5403b8cf907ee336407e933902b63402a17c3650a6a475ca34513d8156003c008835b06ce099429b853106c20d9429a913d285e0a0ca2081f128aa07fc10286531a0e36446a485ad0ba2475c2ca9469a84619f2a2ac36706c250bc143865328a9519e0778286a8ab03bc63c544186ce02ac1ad82652882194ca2a545d98da010467d54558a6e326c63c824708f251546ae544186ce0d84a1782870156009ca2e94410b421974329865f1b22326c6be93371ade014c7949465880a3572a2ec36706c250bc141835b04ca14dc23c865328b9518e664815719c634f4a30c30924f5517e21a9284a8bb326c6ae824708be2b341038d48a883194c683542f81560d6c1b382652882194ca17545b841e33e2a2ac45f010a2b32a17d4270a6e326c683945508f2357422f8acd040207cca17545988be2b32a2ac5a1193607c40d487c3239e5152a2bc0e723a1515664d80271aba512622f83e2a88302ac1ad836704ca14dc0b58041008e11e43298d5d193631e466a845f048e2984a2081b5288f04745975441959a07e4102942f9a3a3644a14c5d103d54e2e8e783e281570d6c1b3826502da05bc9c580ab033250d4a1780252852510412386531935510629b847906ce05ac1b08c991b3251041418d1b04da25cc05788c8a883082ca16c6571b1d50a61ad836704ca02ac29b8479285e4e2c1b0893b285232646cc8d5b08b635eca168925286703cc143542d84de03cc65b542986b60d9c132853702de05b4055847903320094a1781a127160d84a148283288102ae9c5835b06ce09940b6836102de5124a2b942712765154143828303360094a23942702d6230464c8d051ab602ac22d94331af6363c078942d03fe31daa2ad42702da05bc492945528823664682826d0066346c0cd80250b0e50cc0f58d8f03e250b2a20c92502de039c0b6816f28a6066ca208024a8ab24940b78c9b04de039c6405427a8aa509c64c54578a6e11e2a2ac243048e3412a29d45304de09ac68e54538a6e14c429a8ca704da4742a28c16f01cd51261ad836704ca14dc6999449191551360738ca8a7170d6c1b382650a6e4e2c6998c8b285e512623c8cf7049224ec22f8d28a85f322c699835b06ce099429b816d02de0664a1a802508f234a40f883d508be167c01a8d2b289227fc1ef808b104231a43c6942ea893100c2028d31042e31a2a1fcd1104d632b2a1ac16d02de51229c5d43506b60d9c132938b02da05bca1f8245048e321c0cc80250afe070c0f8944d289f197c649544d848e0f546488c8f1912513402f85c901e231740178405267951362c6858728970d9c1b09228a67b05bc0738269267951260e181990afe0092a1fc35b06ce09949c594350a6e11e4a1f893b288f03cca21544587220ed249dc16d02de24ec49f8024a887510c22e8459191d510e649845f1aa550fe1b3816d06c205bc140892528820094a1f893aa88324fca1fc0e1195a117c640543da87a07cc0ff8c66a87b33d40fc8c64a87750ec10081fb19e950ee68181f31a3150de1b383610c8e03cc140543586b60d9c132938b02da05bca1a80251ab60d6c1b382651a36066468281f31932090c47d85890a6e0bac23c87bb1276457422d8d7b286e35b48e191cb2873022c10f543782de172402f9436a86b0d6c1b382652716346c64c816f07aa356c6b680350b92017ca1a8d050486169c0f9922d28721eeaa1acd1b07aa35b402f85c91ab600d42bf816f0386071c0f894351b1e085c63b840500fe1e14a1cd15d286f4b04961c1d1258632daa1ac1f11a360f546b68d5b006a100c2cd9435286e473c44954378f9e3f343308cb701e235eaa1acd5b07aa35b420185e103e2346c02f803518ee088416a807f1b361e1c8ce9296a71714dc0b6816f033600942bf847927163264a1a8d050386081c6a354359ab600d42bf85d7048624fc22d8d7b2866363ca1681f103fe17ec21c8c76a85b356c2d38243006a0f546b688fd042231dc202942ca8670f546b68d5b08060804428893911fa1f0c045928718ee50be029807ea71714dc23c9429048a24fca17938b2863197464b538b8a6e11e4122893f285e0d6c399938b191950be2d0857f07aa175c1ad803308be354432e8d591ac61ccc98c935903e208441fe8c6d285b014c79454298afe50a4123893f08be33ec0e1820b285719746ac5429990e070c1038c8c924b) (ReplayFast.packedGroup 6 0x511e69481b51a5e48d4634841b00f2322ca23944d0f0e46749708d370e4a34eaa26cd2f02da14c429a93751952056c99b8d2519ba05348da830d09e1511e0da8d2f246a31a4999c15d198948d6a2381b59a52322c1b38361036a172c2e885cf1a6a34341418d2b246a31a407d843b1a5a48bc22d83ff010a2c0291ac05f02de101499f944c836b34a4013807919160d9c1ad81b5007e011c634825f19ee48d469a93331a5a51262cf938aa667105c23e91ef1a56208493e878d26663372a16cd2b08fa34b291ac5a90a6e182491a862d086a11d20dacd29004e01e464581b5246a0ff42178435087634ac6968c6900a6116c942c07f24161e1a0daccc500f234d4942804118d2167c9c58d2d08fa06d4695538b8b5210d42fb528580f216a4024843b0b3e17da91ac00f002216a41b285351f6b18242fb8fb50bf5366e38b872e9b330d9c1b0816f0b9617442e78d35050634ac241944c93f705b40a64079800a01e4694459f8e2e34ea0dad27d0157055c66e4079800a322c69980ab06b60d9c13285370b3e117c23c8d99049233dc020804718d2331403c815d1a5d01e6023804118d2009c29a8079036a0f7c40b915d13f607042d984c693f7011c662804118d205b40f8815719ba349493d814d040e0ba42748d0d1cb634aa0dac3fd083a101491a8d3080f30104634804706b60d940da81bd00f210742028d311a56173c99a928505c101e60da8047198a010463483cd004e05ac1ef88171b3627ec5808aa700f2028ca244d9b808e33140208c6902da05ac0ab8cdd1a4a49ec0a683250a2e063a6ccc53708f200146458d3308be02ac1ad836704ca36640238d9b1a494a161fe841b250a34ba6cdd469198a0b54a378b2e9b3314dc23c8005191634cc22f859f0156009c1ad836704ca33dc6cc8c690092366c6925235a39234aa6cdc45f0b3e0f8c4108779035201f40fa8b531a1a4f1466e813902b62d6c2898d2e9b3333dc0b58a61004e00fc662811d035a22069c587c281e30ff4a37923507bd0016055835b06ce099429b8005193211e46ad8d9b18ee0104a138881010e35b46cc8cb701e235ec22d83ff16a5366607d8d6d08fe35ea440c0050156366c63b8881010e13e2440c0051b3250b400280ab1b3631dc0208d051ab632644408027264a517a440c36706c207c40f982011a36363c2e881eb08662204143545f85d61f0c8e791ef28b703ec6bd4d9b800a0d6c1b382650156356c64c802728be34140238d9b1b1e081420e947728b6195c6cc545ba8a209fca2d8d1aa8ef00141ad836704ca02ac6ad80271932517c68280471b36363c20e82050b3632dc7e99374a58710a427c4d9b9ab6517c68292c31b360ff420291c91ad94b0e2d681f103f2070468d8d470ba251ec3ba4d9b9ab6517c68285ad19a651dc3c38785233a457494b8d9b28fa51fc6b692c31a36082ca118d46a58705bc2e48863258551fe2d685cf289e1c4421785fd042a351aa3ec05300a2013c6b68d1b19da173c10593851a8d51de0ae815700fe361c676805324fa35b2a2fc1ff05d61f0c94394771b1e517c6b68053080a01faa3bc1ff05d61f0c943841d26ea01fc32b8cb700a23664a28827f1a35517e0ff82eb0f86473c943932526ea47bc65b93371af5510e0ae8d86800b02aca218005288f14d489ec03f09850016055913d000a517ca23845f18d9511e002913d01560d6c1b3826528be510ca2384f918de31cc123947718d951e604780b4a8ef14dc200847916a5511e1fe80ab227a0014a2f945d01e6317c74a8c6ca8870d6c1b38265015644f40029443288e517632f8c70a88f00141ad836704ca02ac89e944328be091c01394470b3e117c0798c5f011e02d43ca881b07c5511e1ad836704ca02ac89e800518da510ea2f853708f251dca2e80fb007e33241239443010a2b341008087288e3562a3bc53708f200fc123859f08be17aca3b865f199951de22f853708f210dc27c8b531996100c66885cb286251a22f5c085010e511c5a98041007e51a40b58a61004e2b3408e8b2f07c61a8c4108b5f0ef217ac0d68d02a88f00fca3485cb250a05ac530803f00820d6c1b2821905ba511aa2fcc5d007e197464b85cb28d2513c21d928504323232a27c535098550c62d587110bed00160029431000a517c64891cb000a513aa2fc005227a02aca3c8c810cba325c2e5947d28be1014647545f804e197464b805300fe1e1c3c2919d239a4574a3b945f041632242e492c0a8ef321c2d09476a8bf009c0238c8f1906167c1ef8105252e510c64a945f193951f664b835b06ce09940f881f903fe32246438c8d0eea16b40e0947b865217e2a3cc02701e6324c2059472a8ef509c9168c86a8e7014c0b780e704fe3224a15c1f908ef172499e4005a27a02ac013800508ee50ac02994730cba32d4a28827f1a3207e42e4933d28eb10146ac54738cba35642028e94a85750ac32e8d6aa85717548e183fd285603cca39542b9d2a50aaa39c65d196911de23b800500ee44f4055802702de03f432f8d791ace081477083fd01ce09fc68a945b80a216f499e531987fa108c7708d6a88ef14dc23b8005048e01dc1ad836704ca0f94a2d9319081611045a9545b88ba4c6632e8d78800b44f40558027263216840ff945b000a014c794840528e3102c6a95449822e1d9a002c077004e))) (q (ReplayFast.packedGroup 6 0x4c4c3928c7a9def174c8ed48898e9a190a436c20126fd1ade3308c708b6f16dc636808900f2081477b8c8f265a195c3308d5d1aa6358c30493870f0a48c4444886d1aa217548d691db0c86132c6b087350b721adc337486d8b7621bc436934d1ac2357c2658e9aa90306640b6853502de02aca3fc025008e130a9c3d37501e632b2996c029040a21c443991cd250e4dfc03f8cfb02b6014c0288d3d19c635449b88d109def01e437a8d4d9abe1c946b145b7811201e42db86f51dee08146a64ef798f61c9463f4d4d80f202242db86f30dea1bb427e802f270e3bdc40b92310cae52049968d4d28fe14149a6547fa8fe35c2a41d4830bae174c69054839b46176c68e4d4d9a9a17542ec8da2a903022403c85b7270e195c37986ed09fa14d42da85bb0b7a13046a6947f8a6214d46b78d731aea344c39f8673111d4e1e017859b1fa54d3602983e88b6f51fc102934d0f0e4a1c8ce88730b6e48829a6d47f040a166c77b919d10e2195c910866f060e16d42de8d4b1a9a32446b78d731a264dd41859387195d35360b78d4d1a42368c64f934d26ea32ea6a6d1f31a9a476c0ad8cee9a9b056c6794d4b9a92352c8ed8d4ca8ff3174635803528fe07c410081fb18ca319ca408815252e31849c08c7aa903475c63e85b909fa14c429a88172462195c63c85d7270a318c27a8869235a31baa3fd47f0b7216f463e8c6723ae081c632937f0f86473c2db547f806a166c7ea85ec8b6f16e42db85b50b364ba463c947d98fa476c63f44e98c124912044c0891a49074e07d843c836b07dc67b40ab87aa110a044c089036a34c40b684e9029a052c1748309061a343469c947d290251fc9b786f303a619bc028887118d24674055547d8a6a13f429884f107aa34e4379816d02de5204012819919ee16740fb81d300a2015c63480ef195113a60448cdd09d213f4a3e8ea382da05ac29a8ea3025d13a62748088a9031064694547f83ee07f467b804118d113a666e84e9007e51f60ac8cc489d313a466e466f8b721bcc2f644e982b631a2055c03f1a5220546624089836a34c4645866f011213a469585bb015631a40208d2919ee100c0fb80fb1a4a343469692cd1d4e518469c881719ba48c402e84d507d102ae10181fd19ee34946868047198a518405544e9811219bc0da8d3128fa31a410184e919ee011c662547d811219bc69781b51a6201042188cf703ee46ec68644e9840607f467b8d251a1a4dc40554089836a34c404484e918d251ee20e8d28a5df160c31644e99a52105407d8d2c82ab05b4274814c811306d4698866f26de009c645853702d60554020803f01f634a467b8cc51a5a11d4753845b10421de40d5811d149a02245534155836a34c4337936f004e34bc634815525de01fa9b7c59b1a514bbe3c3919d004e36664498d28944706dc12f415582da014c028804f1a56343466e84e902aa0c24692466f9a5e05b40b78a23004a15fc0b7816d1a5e288c01283d51a5619bc0da8d311a52100c07d8c6900a6166c64580350a6a224c410878d00fe07c41018d371a4a33dc9b784c69a6f07c41018d2526ba33da511c66f1a5206d46988c8b06ce0d6c0cc825f1446107407d8c68944734c40cc8cf7033634340fb816b01f6087c48588fb116e02bc251890e8cdf01e40b7816d0cde00942c0858f06b60d9c0cc870584be3662343c561078e063a337cd2d036a34c464580790a6e0d9c1ad83d50afe163469484751d4e105422d881d13fe2214220862d1a76097c3928d370cde084c692466f9a52166c2bf8913038a179c15b8a230d0e1c143388d38836b01e429b816d02de06d4337802525de34b423a947b191634a422d8d3b1a5e158424c8a1ca8f714d427e8d3b0e4a1302977cc8b02de05b40da866f004a34a401a83d51a5616342c8859f00f216a41b3835b289234bc20092ef04be33dc31685a708ae0f7c40b915d246203ec634886f1a72349438485f903e2083c4488d0ca5df51ec97785f8a8f7349429a871309814bbe10a8d248cdf06d42cf807906b619bc69792ef086a4e2c9e2d4311b354bbe1ad83670332097c2c780790b52366629b868588ea18b2337cc8b033233dc019835b06ce097c2c781b50b3e01e42d486850c5a115c91783fd033233dc2158d291a56169c337881707bd1a161ad85a90bee1a7439787191a4919be0cd8d0d00be17240b6923110d24ad41f48cdd1a72132c0aa830d1a49167e0b6816f25dd06d603c85a906ce0d6c008800f036a07c49e28c690b3e34bc3428d990cde160c316825f008e4cca337cc691a5234bc2d485fb0bf210ac3378d2b0c1251de079945ea8df106c3c38785233a48c4970886f1a6e1bfc69c4d998b52366425185faa8bf32a42418d34a88f120c65446858b3e06d40f88079288e517a337c5950dda19bc3488d370b461a12a2fc5a90a6a17e469d870d0981511e9e2945f01f9167e0da81f100f2511c696946f085e34ac2cf85cb08fa34d22cfc5a90b3e17e2a37d3c500f206d4a2381f10b5203f42fd945f86ce0d840b785cb0ba2513614180e6a88f07c499c8d24a78b06d40f893c51a5e10ec2cf85fea78b00fc29a84fd098548d6029841b0f0e1e148ce923125c24ad469b86731a7106d60da8d2f1a52322c91a8c69288e34b4999841b004e011c67b91ef10421e3403f815b00a2349466e93c51a19) (q (ReplayFast.packedGroup 6 0x3194a0585b708ae18b430180a519d23194a05824318d614c429a820f23ae4e1499c8c7d18c613d463984d1159d029663285a70486064c1e68c7918b20d9c0b5836118ce0a0ca1e826d0b860bac52b87bb0f7e02948ae88670fca0a8411581cf05520e441b89376a81731942da85d10b9e319ca1e8c6f04da017c175915f03a116de1ad85b705d633a60f88c6b0bf21c64389872e8b6f169c12180350f7e1f0c3ca91cf28f20f7c62f83fd266e17dc637923b080231ca2bac0790c1215d467485b6a49f510420784051aad48ee1ad93c49b2f00b40148c869b17190c3a993be99d316a496e85cb06b614c41b08643094617dc3a9872f0dfe1d3248cc1ff05d516de03c85750ade022464b8c751ab200a448c85b71a060bac2d387c3250e33a4794937500a232d4a2a8d1899d30ff420284f91ad516de63a85b10b6e16c496e891919d2362c02694551969362e2d892dd08ae24646ac807f0f0e46741ef85a31b26362c8cf8cd09b17011ca054ce99a32128c02884f900fe35ac3c280f30b9227ee8ae88631969246630481f103f207fc68c8d031a8a066c2eb85b1286a50bc00885948aeb01e42b7808906ce0d6c11c825f0b6216dc48c8ce9192e15d46c289fb03e207e468c8d450bae4e140ad8cea93f708e42d885b70aea00a44fd85d323b6365a4fdcd850b620664304853106c20d9429a8d950b8a35ac1ea85d50b2a190c43bc67d0e4a1d322e2c053247621ba2bac0291ab24b0c6b580530aea16d42cf85d7008e346466881f902ae01fc675878513f648c4265934c8aeb4b0c6b58053079a00a43048d8b1b2a17140f881f91a3235143ea8775270a32d41748ceb011e215c41286430e6a04cc43b85750ed517162e2805302da01fc3c2923110ae4d349c38cea9b174b0c6b58d8b286e493c1d78d970e7e15743b2543783e207e468c91d71a89493e029802900fe1acc3c482690fca0a826c5c70b1a8933a648c856f00f20d6c1b3825f0b6216dc2e5948b19d250dc383938a99d3472c2e580790b6218242988361291a1d346748717271533a62e58c951ad2362c01480530b8a51b403f878522ba48c442b924f19d2074468b83f71a8551b60f8946d0bf152362e58642a91701e427e94370a62172c304816b06c2190c3a687550eae063aa1bc5cb00f20d6c1b3825f0b62522c2fc820b0c12172ca1b548b8a6a1bfc26054598d82190a48cc0890ade01e41ad836704be05bc0b681990a6a31d4a2c947f23962462a43c4f12903053418e4919802251646398c6f0b9616c42988535290217e40e2948518fa13c42668919053e279c1998c6aa90b1c246355481842a31aaa2cc5cb1afe4e2a2dbc3fd09f216dc6378c6d18ea10042e585f718e635fe38b8c7e8b6f0ff42db8405083635ac6b485cb28b217da2dbc3fd1aa2356420785cb0bee355c38b8d628adf15bc2db8d7f07fa13e48e08425083a10446a651c198de100c6364d7f8b6e15bc1fe8d7f18e21024a468c6e9aff15bc2db83fd08461044a468d669ae335c420e84231aa535c6638841518d916de2b780890b6e195c63c45b7811210742ccc6571ab90b9e1b3836102de039c8e082e68adf02242db856f040a35fca4280290b3235c42f68fb380a601fc3c3919d0cae0f846ae4d718b3202242db8d7f1ae20f54246808906ce05ac298836102de10a40a991c30ea2177414180e728a6157c5d08b9d14e21c8431a839f0a7a47e26b8c6571b11210e026804f1966210c65145ed8cae35ba2ccc5b71afe3ecc2cc8d4d0ade0224a42802900f20814a439481258617b42da85d71a26014499e807f195e1e148ae886a8bdb166c304864723b635cc2dc948b250e21cc2f686ef0e4a35c2a45c02926ea01fc657805104fe344aa40c5b71f6616642f08d69290213e2a43c6090b6206642988361290e35a41ea85d50b2a46b432186d30e99521e9618d749a9b355c9618d508b3301e42b780890b6e35fca428029040a16ec029807f0f0a4a1c9188873269a132ca43948b0b323532a45c5bb02da17b43768d631f2a358442b814d19c5521e2b780890b6e35fca4282050052521aa42c089192a323ca428c9b005e4b0ca458c909f6735fc044856f0b6e195c7d98c95190e326c01692c31922323ca45c053040a4dea7d9c0890cae35fc2b782050b6e00a4a458fb300a64d7c03f8787233a523e1f08cfaa917022410285370a6214d4a4592c31a0e4d7c02680f323a1522ea458d009aff02246bf8661192535fe044856f040a00a46bf86611ace354ca43c05326f535fe03c856f0052022410285b7291e5244a438787233a19846a98d83252e1c946bf549384d25142a48c6611aed523e04486610cae35f2a46cee101f93ece10285e10a6e14c429a921d26be195c028804d009e35bc6898caf19ca1f547d983090445522e102935f0cae01440268d891a2e51546595489999205560aa815719c5521e014937500fe0144027815519b65154651456f8ade31e4a42c65701114cb60798c708adf16dc639808900f2182499681f103f6319c63585d70eea1f548eb938505d2317c63e8c6300aa03f49618c6f09aa215c413864310061cd42f3856ea65b01e463f85b718e6022435b816f258631bc2dd8ef718fa4cb4a4380e718be0164a425487a90a017c02c8c6704fe317aa42c16d10ae0fa4631938789960532996c82910e6) (ReplayFast.packedGroup 6 0x16de20b85b712311a16150804900f20d9c1ad85a90d0a1824985820b0e094c2e2d483d50c1249141b28535261646a436293258d2219f298ec19b041e3272342c0790b520a8402485310a6a1a1410784e7266a475c27a940111314b969728d57082e35da972c41b0842354a342c0490d0a35026cdc20b0bf11a1604485758cb23522150c0490542173c1ea853702da14d40b785750d0a06640128475008e366c21784c28d0b01e415085750c1201242d4853706ce0d6c12f86848aeb15d40248c71011246ee32c8c78993b16a41b285350c1246a42ca87130e1219f22bac079054216a4044857503e207e4a1e8d0f271e4cd4661815d1a2d15d604480490542173c03c85a907aa14dc1b3816d06b605bc2ba8c8900a246ec23a80a5191e01fc3c38785233a457440f8c9b0c1218b412f8199252e00942ca8c9d03621a448d452ad80fe490c40f51bb8aea01246498417191d15d615093250ae9467e6be84171ab9366e03c85a906ce05b41ad816f0c1218b42fd825f0362066401245758112012415085cf00f216a41ea853706ce05b41ad83650a6a05bc23a85750c1218b412f8199004a16540d891a90d2219f4381872e8aeb00a41ea816d02de15d40cc8025008e366c028807f0f0e1e148ce915d103e35f46ae8cd508b6467a6cdc57502de05b41ea8199004a011c64accc302ae057466d927d1a2d15d601485751a2a344467a82eb0b6f464c8f745758052014403f87870f0a47348ae881f1a0e0bac6ae43f59a2a344467a845b04862d4a150c0490ade022464b8c751af234646ac805103f200a422d841700fe1e1c3c2919d22ba0f7c2b3886303a2524c65a40498ade02242ba8049192e364463a80290b6e0fd41508d1903f2014440f87c90f9e4734943807f07fa0b9c65a8c950b3e011c6ac89191a050a861ea816d02de066c2ee8025008e356468181ff05d61f0c94382a1192b4c749ba43f5811215bc0248c750b6e0d9c2ba8361192a0b9c1438d9b192e32d46c88cd11ab20fd48dd8d1887eb0f34047804d0052065499f881f08361f246c2876b07ea04046754d9b83e207e49908d18992b3344214815d1b0916de2b780490b6e35aa481c16d02d6011c9b347bfa8c233aa2dbc56f009215d46c88483054303cc65a40498aea01e41b3835b06c216a4024825f0542317463c85b725ca31bc3df820b0506120ca288c5e8f7f31e42e08c6d006a0d9c1b085fb0bf210d42418c7318be5144141877505d21efca428c7c8f7f17e437685fb07fa133474f8c7b0f7e31aa2dbc59f0362011ca2784351afe17fa150c35b06ce012412f80790b5215d4044836101e60a1c95682a1086a366c40c85fb28a6173c64a8adc8543022407983670aea0d8414380a50a6e14c429a89030b6a17442e785cd28a625b4150875103f216dc573863523a1240e04480f306ce15d41b0828702de05b41ad804904be066403c85a90a6a4b9415081eb28fe514c4818c9583f225b668e8d130fcb120c65342a18aea03cc956808906ce0d84143816f02da0d6c024825f014a066411c816b03e206c40d7820b042a325401294530f1223244ae896d0fca128c2538375054225cc4c083910a7e0ed499cd20d07754b960cc816d02de0f5421592e4a55b05bc0b6835b06ce012412f819900f216a41fe92ad249e0f542e792e5804a06c42fd52ad86b60d9c024825f00f20ff42d493391b3617ec2e7923b9a7e101469e4d9b80f20d6c1b3804904be16a40d88ce98b3e180e91d85f685e30a0ca2841ef86b617fc3888d9a814b00a40178c8e809315d41b38361286633a430194510aea01e405284a30b5202248e581ef05e2514c02442f183e207e4a1e85ff089a0ccc68741ef82da0d6c298836106ca14d42e881eb041e07bc2fb83c90e061c5ca43404980f202943018575094612948e5945125ca0bc4956871d26ee4e2c024859ea55b0d6c1b083c904364ab29bbc5310e3a18449c58521236a1734a0742f180f216a4044816d02de493c4b6896915ba009410d83370c020bc2972c16d0a6a05bc0cc92e5249e25b4a3f52e586b60d8499c83c90e2e4e2c2cf804725c94ce610a9338a5cb14d494ec725098d33a6301816b094a063a64ac07f00a634fa301c6030a6a325421a84c0992b180c03c85a90c5a160c29a85f724761302301c0f30c0531664478c8d1a7e34f467c80530b4e3ca2447c1ff19f11efe38992e48c0701e42d4862d0b0602942ba808906ce0d84143860303e207e40f585f90e26343a301c3670aea0d8414380790e4a16a4316858301120d6c30181eb0bf2514c3898ac507920a7456d46038c0610ac21a857506c214c403c87250e9e05bc0b685a90c5a16342c780250b06162c29a85f50f7e1b8c94e888f09e60c3410d804728191efe2ba83610c0610ac21a83fd00f21c940b7816d0b5218b42c6858f004a0294044835b02d6129c17883c9031d0bc629a853109e2009c0b6816b041e0854a29818f029a0ebc178807f0f0e1e248e687e505421efc62c8c950b8a324262cc2431a0e329499f8cf48f7f327c6b089191a11180e03c85a90c5a160c34e85f68b6f013443187cf250e472c927807e814b02242ba8079014a3172154d2230169029663685a90a6a0294635821528464e3c263422b86b60d942e8820b0bf21134a1a87750d3e011c0e7c32905c1029663c85a906b6))))) (q (q (q (ReplayFast.packedGroup 6 0x22242ee80872385222629b84751112332c22d808716a60ffc20a8d6a9997332c6a8522f82da05bc0128da18afe16343164c938472368464988fc9b430104a1a4cf9992e090c6814c938a6214d464983f50bba36841218cf909ce475c8d691c3086213d26d0c661192d324e1f2888904861964683497380920a841b3836104221744492d46703d523f6649824300011a166d08c8e85431a1415043f58a6e14c429a8c9104864872150c36712e60a84044807906c20a0449283f528a611dc24788fd10da1f0c8e78ea7287d23f665a826b1a31123e67a826b194911de30492d287eb24941b0836705020d6c4b9825f02d60fd449188c5015e48bc4b743f585420224492836106ce0a0447e835b12e6097c024853702da05bc23a83f508ee0ff4012848f28764c2c1218cfb082a340a985c0851589123e29b85310a6a123c8e4937687eb0a84044892506c20d9c14088fd06b625cc12f80490a6e05b4298853502de11d423b8025261650ec1fa843326ef4ddc68943f5a87614dc298853523920fd49bbc1f324394c2e043808515b924961b08367050223f44b982a1009202246488c891902321c0f9826b1249482e3a9872e924b0f540b6816f091e167c01291c301162402247c53708ea021c0428add091e2b7a47ec2a10d0a249447e493b810a0092492c3670d0a14dc1ad897304be0a840248089241611d4492845b12764c2c121808716a524ee49d8243261711fc652520b87fe2492178c36706c20bc26d0c24319f525ce1508049011201e429b836702da0d840b78199008211d42cf802508ee1a1414088fd12e61acca29497392e6116c492c47f195923f623f8c808d0b03bc024447787aa01240448c911aa2116c07783d51a260d9c1b08281195e09ac4b942a1809205b40b782a11ace0f5423b81990082009223bcd1519260124044836706b60d8412f8001048607cc0778281196209ac562808512490a8668a8049011214d4150847703f607cc6bc80011a8215d69c7876d098d11de6498049011211dc03c456f82da05bc47d88fd004911de2e4805f02de039c65892c10f92120c8e68d7d0c12191c2e5859f1af201049bf800085430d9c1b080ef050101261b3836102de012423b930b009215d463882a10112324c2b7868506ce0d6c905825f1b42083c6a04da18002090c6b38da10a6214d46a083f723ae13ec6738d8109aa2b3a905c089009215bc15086850aea31c46b380a51b42174423b8d7d0b82014c03c85a90416354c3ba840500fe1e14918934d0996482c9bb831719ce21a46bb87070bf14dde0b6836106ca5202905c3f723ae339c42b8d809b4307fc0008d41271e0fdc666815719cd11de024857518e201e4044856f05421a142d4847703e207e40ff8d150002482c6a044779b4201e430480890ade012415086850b96191c2ba8c711ace014c052836706c24ddc14084771a294dde03c8609011215bc02482a10d0a172c323827f01f9368602482a10aea359c63884051aa528766a8805308fa11fc6ae8cad0c12172c323827f285634422bac4930ae922266d08c908aeb01e4044856f00920a8434285370aea222463284752376172c0cc85a90c12190c1b28535093231fc39291db0eaa19f450e8594911315d41508c6f11124dc623e8c78a617513407e488986b60d9c0d0825f011201e42b78049054222243424d098b5234222bac2a10aea102c20b8d509a13172c3014575854215d46848c909b4311f464d4d098112029432c8c9b08fe51cc6404575811215bc02482a10d0a01e429b836706b600a42ba81a10b6e097c23a8d51261a332e23e8d5c8aeb0224024856f05421a1403c853706ce0d6c29885350aea097c90e847d1a0e2226917930c8aeb342404480490ade0a84342853708ea15d44448913842a34fa444c16f02da06640b58889159a29344898025008e06dc665811d15d522260fc93711a2515d60248d09011215bc150868500f200a46d08575261614c41b0847d08fe4ddc30485cb23521c643848888a6ef14dc1b3853106c214d40b7828328ad4c2e2d4920b8ba220642fc871d087d15d60298029241607e4687930b10361e54a3c8cab0faa15d2985c3dd1a79482e9428d3c9b43014c0f8820b042a343c23f85c9267a32aa684c0290112012403c856f05421a142d485370472090c98587870f0a46749188d0908ea4c346d08215241634fa6d0c6591aba352494b94231b41342629b85310a6a487467c805326ee083c1fb91d719b2215c684537780a650f467a847f0b924cf4652520b88fa08e4014853708ea4c349058d5ca6170224024856f05421a14985805300a2013c6898ce507ee34fa985c029261601fa9b8cd3f07ee4e3c672815719954c2e14d8088954f341c6a4938f19a91a1629b816d02de325c63a8d791ad600a4205805309261a141218d03033211d42208d5913fe00940238cd124161e1c03f81f902ae34643df8d448d0b325c63a8d791ad6124c205853702da05ac0b786851a06066423a8441154e2d4c4ff8025008e06dc668811d179d1a162498053081600a40b781ff08fa01fc7948d910f0e159c3c99479196a4cf4073827f1a310a86044856f00921a146bc8c75192e05bc0b683d50542066c01280271ab216dc681804719a21c140b7816d07aa066c0128027192e35e42db8d0326e23512382c15719d5) (q (ReplayFast.packedGroup 6 0x34cca1a80e918ee00bc0fc933ca86b48bc64c816f008a05b4a058199004a0f54a1a540ba816012c985942b1a36019c0368c77196e356c0178d3304d607e4330807f1b1e1e142d685cf22ba07442e38d9d1a8e1c2410a85f8a6174c2ca1f8067286d50fe9178c99008a06640b6816f004a0f54a1bcd5b07fe35b2a15d42b00d601cca1ad42f196d50ce6a3938f02ae334aa17c47f1ad950ae9178c99008a06640b6816f004a0f54a05cd6d26fe11fc65b537fa45e03ac64c522f81424dfc65b940b285648bc63b942f03f234caa17d22f18ee4dfc65b80a100f200a4028807f0f0a48c48ae806d00d235b467692c78b924b1c72d542b9a3601ac024540ba45e4c2e9858c76a45f4dfc65b80a1245d4dfe050937f18ee11fc6b6806700f14dfe06b848d26ef02849b3c07701f94c860ad8ceca6330fdc2e885310a6a01cc8eb91c3235a10bc27a530b882e356a09ec19522ba07440e68571027a1d9a969c0e500914a9668d81fd1b1d48be0308078a38f102c98c51c19a5a35f440f8d14a37733bc0ad8d889f6b34ec0fc8d2299e3051435a8cf09d2b34d40fc8d1c9b170dc490a8d85a2aa0ed2665cd31082234aa661c41d084a355a64ec0e115b9324e62e8c7d890231ee23f8d6e98c71c542904c6180e64c8262ec5370a6214d465891d108fa32ba308c6111a1a081468c461183f207f469845eb9c86453490b459f8abe063a0f3cc6903ce317c2cf80f328ba31da2cfc5eb0092079c62f806d18de01ac63385c900d2318c634804b06ce0d842d4861118f20a0c13686590b3e31c463f85cd0e0617e42fb938b03e20ff4639881f254a21a2308c5eb0092079c3088c5e92e7476c8fe493b8b9a1c242fc4925802e00642e58c9c8c23172c30848898b52005c00c83650a6a172c7da46118c12039432345eb83ce317c6348c750cc24cb22cfcc6318ce31bc298836106ca14d463e832309f613541798b8483cf31a402481e718de01cc1b080d706ce0a0403885310a6a167c2e7861118ee03f4215865318f231fc323864907e615ec39f85eb0bed18460f38c6f0b3e173c634804900e60d8406b83670502184421586b3237631c2308c59f0b52079c63785cf009201c42fb85cf0a6214d41f98c7f0e0617ae38b84f48b3f01240f38c6f18d201cc1b080d706ce0a0463a865d18ee195c63c856d8baa1aca0f3c0e118ba31b401a804918d231742cf8c730bd601bc631861106ce035c1b0828711fa012c0f38889094615b2444cc6d0abe12a41fe84351d2a31d463b859b124a205c4444925a462215ca3e456d98da01246348c5d07ca17ac0378c630c2207640258133079e023c004853708ae11e44b9892528f21e443b3856d03260f7c49d8c64924b08e44924973902e206c3b38795032602d46328239279924ee40c91c118e923f606b80fc8c23035c07e859f18e6157c0b5818f009217ac0378c63090631e42eb8c5d18d20d9c1ad86b304ca31dc123865d026e31d458e8c6b086a1842444cc6d11260f8c1fe8457095117ae2cf8c7307ca0f3c62e808f01ae31a4024804b06ce05ac1b08c67050201d40ca85c904d604c407e848d0abe120c63c86490bd6053c17481d50f92467444483e711fa318425f8c6d18f600d494b48fd8f2600c43b58117016202cc11c82470486115c63b8c650b624b72444ca75175614f42a6885d0f3a058401891c68bd705ac2af818f0a620d84275874d078e31aa2cfc0491112319c0378c6309fa14c429a83e509e6167c0f185eb099e3174634836706b6099463b8247026e2cfa2f5c36701ae0d84143804903b201bc62e8c690096002447e85eb124b090c9e68c648bd731b42008c63099e13f4298853507ca13cc5aa85eb261a110a47ec36701ae0d8414386090092079c0ec8017001200641ad83650a6a097c2d89245038a501433e91db0e5d17ae22b8c6d006a1004a3c87910f2a48c440d928f07d1167e2cf848318f1167e2eb8c5d18d217ac2cf488989fa31a402480090a6a072444481f1287a07ec63a8c6b0b5a4e3c0e282d50989222606b804903920d841b3828118d2172402592c10f9e120c4148c790bd64ad463e86490e7e31fa2f5c40118d9167e63686b31d2a31da2b7c16d02d600ac6cb936719050a860ac8cc2841b158c39740f18b1a15fc251862c8093022407d80488113012403c82a10b3e175c07880891af2084449287748113012407880790a6a083404485b1008207146a0876d05a6131a044c0f10112167c106804900f2182429b847506ce0d6c29a825f11fa0004100856f007e18b42d784c6841b012415080f1041a3502078c0490542066c044816d02de222407881f1042208242f583d5127517ae3308d591a0635ac22d80350486169c91683ff23260f7a078c0890cc201e415085370092066c23a859f0bae1dd449287d5011222241b3816d06b605bc6ac845b006a25cc1ea8025008200fc12f8d0319a2090c2d380f10bd62d4c2098d8492e732d423f8d6a924b175c304853106c225ca444c2a10b3e175c03c86090a620d844448775124a325c4b9cd8b23512496330808891130124150820d1919167e29b80490542066c23a859f06b60d9c104825f00f20214917459f92e602242cf8d7d0cae35e22cfc04905420d9c1b088890082167c4924889811201241508973192614dc0cd847500f20d9c1ad825f245e) (ReplayFast.packedGroup 6 0x32d2492c56f0f0a4574481886b26b63642481cd190cae3472308c611083a338c48181571991223e65a841d19591c1603680fc8c2333ac481815719a115be03f93750add17662ec8d31191601240368ca900e6343402581b528f64cfc3088d348bb3012400480790b62070c0e2836100da0d9c039828100e201dc0da853106ca1844a2980fd0c56188438283f10bb22b84191875115b233c45734705802e00641ad85350b2a1a5c3978563095210a4260461186c20124036836700e60a042b6807883d3175432341b580f207c40f481b5124a16c42ba8049001213140e282d30c2201bc44782050e0a3342447c1e9036a18440f889250aea0124037888e924b2494698820319ed249610281ff1a0506d60f481b503e2079c6348c750aea0804632488f83d207c466e8d31040633dc2d885750092002469b8157198913166a282051a4907a60f8888f0aea06d40f3892503d2173426285a90bf21c1c699492583d207c42d4893a83d307a4262c1b503e2223c2ba81e7009201bc03880691a16249474a896d03f232a42418d2a83d307c44478575036a079c0f485d11a1613143438fb4898b07a42e8888f03e216a42ba8049001207140da81e71a160b549c78535098907a644781f10aea012400485a9038a06d40f38c7f1b0e24942fc83291f6a0d9c1b0806b050e07a263fc1f10b52223c2ba80490012071400c81b503ce06641b3836106ca14d418e8c7f1a1601ac0f482870c121654349867c9a17343c0fc8d2498ff07c47ee4575808a15d2447c1b503e2351c2e8888f18d6361c63f488f836a351c0f88d7b19ee223c2e88d0b1b0f16a46b64d7b8ba216a40f881ff1a4a34ec6b6c7190bf1356e1b3836123ca4d448eb4d47a87a343467b81f518d134ce66f815b1a8532660ae8d428aeb16c412d81c2836b06d40318088836b15d401f81b503e231dc046806100ce03ec6a08cab08fe34fa63bc083011115d62ba81b503e2326469980fb08760234030806500ce03d463b8cc71a8232ac6878d3f191a34f41ff928119bd34ce0da8cdf198e05646a145758aea06d46a24575836a15d469281fb1a1d15d6032808881d303a402441b58a6a06d4044806500c6336c66e81fb03e633ac2ba8cd89a0b079419141b5836a3266004803d009131f61ad862d0b5e1cba150c16d02de16342c78024836b326407d813103e214c41b083650a6a0224030806500ce06d42d48c7d054210ec38e92af064613ec7e5833e854304c4298853509e63a8c15081f3114531f6492806700c231f2044c0fb01ea022263ecd2d18fa32a20dad43b1a6206d46864c9983e216c464c81c499db174c3234c9985a61db4a344c77809201840338d2d195211fc69542a18542345a03cd22f1af632649528d0500f231dc21c8d8f19da08046994ced993248bc6bd807918ee10b46b684391b1e16ec21b8d871ab64a9468285a707fa05b499a8817233a48c443888690cde33b46ce80632536351a99acc991ab64a9468293218b4e346e01d8cd387fa224a03ccd5b254a34142d3803b19320ff47e980791ada014c6ad92a51a0a00ec64c83fd00fe07fc69940799ab64a94682803b19320ff49178d7b0856363c101807900fe4a946828c991ab6169c01d83fd1fa501e69908cd307aa012c0288d1b2616010c03c5321a45e35ec99a8c98a54b32649178d7b264201040238c7719a64a946b693358852510a952d321008231dc64c83fd245e35ec99a8d87086a363c2dd92a50f0a48c49a684cb2642011c669804118ee00240b6937aa54b32649178d7b266a361c21a9321008231dc029804719a6009c1fe807f254a055c6a3946119d94dee0ab814d19d94cd6990804118ee011c9bf5321a642363c99a938f1a8d4cd664c93211b1e48bc6bd84351b0e10e49bf8c76a64332649178d7b0a6a4c8463b843709824c8463b876d1a8d4c860cc8c99245e35ec0b6816f266a35b41ea8429004a361c0389320a66b4cd464c80531ab600bc1fe937aa84f014c017934aa6ff05746694c999932356a99ac2051a6532669bf8d33193201940378c7719da4cd410281ff1b1e50cc6825335a6fe32640328c77005e34cc0398d6d266a012c004836706b605ac0b7807f0f0e46748e6942b0ace16ec1ef8d8f08ae20646828261245a0354a13542ba6fe32640398d6d266a019463b802f009601fc3c2923100de33b49178d7b0a6e21a46c3855f095232de07c8478993334cc99a937f0096346ca178c77005e07e464c8d6d0b9250ac9178d7b026203cc03a4c999a66346ca178c7703f200bc99a937f009648bc6bd806d00e232dc676826b00fe1e1407c813d011e3262a15cced00d232dc88c8862a66b50bc63b841d080a00bc20d8d8f1ada361c99a8d050b4e4dfc00c80092616346c68281f500e233b40368cb7009634cc135942b1932023c98d813d0f754cd62d68d47042a4cd2a17d22f28b51e2605987950f1150ae91780f91af5502e8af922ca6ff48bc6bd931981f20122985c16d02de066c0398024a45f4dfc65b942f261634146ad85a70076123429b847326fe32dc9178c99281631dc20b804d26324d2a343c16b0d0d502e1b3835b02d605bc01e826101a94c660f8930b1a0a07d41018d1b1b1e4c646a3523f8b4e00ec91f922ca61748bc64c816d02de0664022942b1a364c2ca0580251ab60f546b6805f0b92))) (q (ReplayFast.packedGroup 6 0x6d40b6816b02de009406a81990472210e91f8cf68b3b19bca29859d009a01fc3dec78522ba496c481466f81ae167632b859c8bdb04fc06283d52616011402185dd00e6166c2cc81b500f23f542f68cc51982333432b847119aa1824a2a92c31942333c026866f247e335c11c91db18f917b60da80c5027e166c2cc8fd30bba01cc03f804d02ba17b4a2a859d0cae03cc69645ed809a210c658459d8a6e14c429a91d101da35f22ccc661027e16640da8d2926de03ac654804d26951666330870a860f33ec66485b10aea096c0e382d30441031609f83070b320314013802f005a198403c816b02de21cc06a825b19f5031633080c5036a01e42ce805300fe1e1c8ce85ed08ae2b7c43945ed836a014c03f8787239a467403c816b02de035411c825b10a2523a2cec1b500f205ac0b78d6708e203b406a8caf0472096c0268cfd00fe1ef442841ab809a03ac65740c580f2182406180c5008a010c0da81ab0f0e01fc0298051009e344c67294611a7d06ae0da8079239a3ef46648cfb0b3a06ac31682bd0b5e357a2ccc1b51a56014c385807f0f0e46749b78d98860f0c1c2cc85ed036a3eca43bc23901a921ce2388d528b3300bc2cc4307827e34ac69a8483060e32a2385c02f1a51176612d80d4860f03b4a16420780a20024013933c827f012409f806b040e0c1c4818d0c860f06d4024813f00d6081c2ec8ccb060e1c2c0148cf519151c2e024804b036a01fc3c2915d24b618e4024804b036a16f403f878522ba214c174923106c201a42988d6f19de46ec43083e91b46132c6a4870b0dca1a1c3a743078092012c6988c971a32364401492ac840f04fc07980790c12012409f806900d617640da830725a6081c6b58d1919d621846768d94840f176409f83070092012c0da82070f9e4a1c052807e840f06d42ec813f060e4b4c03c8609009201a40358ced040e344c672927f1ae5081e024813f00d201ac02581b5040e00a403f878524621a143308d1519ce21846c0468599ba215c69c4307a38e35e42088d66840f325c6428c89193e1044430413f8bb204fc10383071ad515be1f08c8723f90f86298836106ca14d443b4307995e34ac0da8c9100f22b2c9ba878522ba3f3468985b10092005c004801906ca14d42f686090bae4914323864303b207141838d74840f04fc2ec8049009600240da8685082222841f0802900fe1e14943923110e615bc65482070cae32e2103c06f194618bc103456f809201bc03c85b1002e002400c83650a6a120c1038cef0c12175c92286470c8607640e28cf3060f501439f867c840f16ec02583e90996215c10381c9290601e46ae8d6123b6358a103c1c9290601e42d88009003206d41b285350b360c1c3768d4b040e071416a856f0cfa13a46d1456f802e00641ad8d5b1f2a481a1f0c411036a32042b78787233a02941f08c8e8adf15bc64648a1814a01dc02480750b76104402581b500fe1e148ae923107d2132c66c88a1194d32ee65d85d3190e32f266cc4110b76012402581b500fe1e1491883e909964a1c439915d06c20d9c140807700ea120c66c88a11a1933660da841100f214c41b08fcd12da1824323864919da520c3a693130e4a347a56fc59b07bd1a16024804b036a34c464b8cb500522b7c03f878522ba1a14675806f1a3233462e488628d0b32d464b80490bb201dc098868500e9321e304873f0c891a1656f84831b22175c025801700321a12447c1d90c8d1a1603c8609005206d41ad807f0f0a48c442b89731b2904fe2ec8049009606d41b383611b2e332c03f87870f0a4734918888f079e1a1414081e300de07646438d311a06325c65a8ceb03263ca4047876b0ace04fc1f44c87879e012402581b51b2e01fc3c292310b760fa46688ca5190e3364047813f028a24143b34cd18092012c0da807f0f0a48c42dd83e9079e1e1c0c98cd11952322c66e808f027e1daa668c59d036a4d7ca138c8e911f35ac69583f510a233f2342c0490d0a01dc10f81e1009606d42ec8ccb19a2338c56d888f26be33d632b8c9a99c71acc03c4cd18092012c0da8d970bb2332c03f8787239a34c46818c9705d63562665cadf1ad62b2e20e8d508d0b491c2ec81b50d0a223c5658adf07ea32bc0708ac495bf1044a3a4acb836a176434285370a6201dc07e924702d614d45658adf15b64872565ca49158a2b7425384a306ee2b2a56fc0490096365c03f8787239a223c31c829110a2364256dcca50906341a447d45f1a551a162ec8d97248e012402581b500f218243428ccb1a6234a403f859b0f0e46741ef864708ae15e496e468580ee176407e92470c5e06d40b5888f14922b141bb83f50d0a0a742028adb15ba06342518acb95c6507c56f488f891a491c14b829115960e6c0c68ad102d6291c29e85310a6a154442c91532296485c0c193d5159204c409c8ad5159e1b7427d45d980ee012403985d9043e0d8403683670502012c0da80790ada223c68c8cf51a1a32246688d10911f0124025888f1a6a36446838c9b1aba334620e935e911f365c9238049009624943e7928700fe223c13a8ac518fe1a1420e8cf898ff51ec69849258b86207c0e8861184ea32a22ecc361009201b41b38073050201c4025800900ee06d403c85d9044215b43088d351a5234346548d311916107499f4611836a18444928cb90cae) (q (ReplayFast.packedGroup 6 0x1fc3c29231009201ac2de83e900d2457468e932f19dd16f62e085c91a39077602981b500fe1e148ae8049018a01dc03c81dd0b7a03f40358069238211f4918915d00a634749638cee8b7b01e4062804903ba014c0da807f0f0a457408285a901e607bc2e8881907ca17ec1078c5883df0f944b6945321ad077600b80190b5218242e585950bee190c298836106ca14d4360874d26b219f2082c0c5036a01e40828d2b03de0774696870b0c7634d430880490b7a171231dc1dd020a50b2308c1dd1a5a041469580eb08fe32a22e2c05300fe1e1423f9231195201a434245bd8b96476c69d41dd80f2009c0828d2b03de014c06285a9036a05ac0b78d290b7a10d40ee847101aa08e412d884283bb34bc0178d2b00a614c429a804900fe17143c2946f246a34e48ae92310b9a22442fc8d0d03ba01bc27986e68b7b01e40628d29020a34ac0f785a9036a184423880490b7a34bc44494768c2301e40828d2b03de031469485a9036a0bc469785bd805e014c03f85c528de180469c42f18abe12a20f7c4051a5104160f781051a5e106c694410583de0ff4082806d195203142e78079111234d42408d2d271614541f941ef820a01b41ea80272616343402880c5036a01e40f78d2f085e222469a89250f9e1c2c97641ef820a01c42de410587aa009c98580c50b9e01e40b6816f004a34a408281ef05e116f60ad8cdc8b3b115c43b42f19a4a34bc751933283df34341b083650c7649f42178d390646337417989b6820b16a41fe841b0c0634ba013c0c500f204146948027080a105c20d8d2b1a5a34bc2e79448804f04140628079004e07bc6924027820a0bc469580090092009c06281b500f234342ce8d35268203ac654459d8b9e003c00885a90c121672178c009020a003c0088079018a16a469281ef0b7a34d4103c2f1288d07be2e8820f1b0e34ea082c009018a0d9c1b0810503de17441038611050e07ac1078d3f1a92120c6554611801215be0758048840f03140f785d1002201e42d486090ade49120f7c1ef020a003c0088079018a16a42de80091a26347417887e483df041400480c5036a01e40e4805103de493c10382f128a618443c2915d103e07442e48d6e8c23009c03f45ed8a620d843aa874e840f003c00885a90b7907be0e48105001e004403c80c50b5201dc0da81ef02aa081c2dec6090b9616762ca856f8c12003c00883e186b6190c139c97307c1081e0e4802700120bc462e8051039201fc3c2915d103e31ec8e041558012012402285a908e210d40aa41ef8012012402285a900ee0ff409f847102ab07bc10d871d2716160c061862c827f04fc20284171acd04fea388d50820b002402480c500ee01e410381c902aa4af402885cf008a010c013800900f206d4972813f020a330403f923f0f0e1e1411c919d22ba4d4c40f8457261a3352082d2e500a2011401381b500f201fc3c38785233a457440f8273020a0f7c6808d8908ae48fc11c930c84e701140da80790ace169c0e88d0704d2003c00885a906b618242ca856f0c8904fe09f8cc8840f031410382730b3a3264183c5350012173c00880790a620c1a2cec0c5001201241038079008609cc2e780110a6214d46638307841e0fdc98e8d5b09ea46aa173c009239109ce00492bc840f03140048049008632520aac5cf0012012402285a902da14c429a842b23be47ac2fb821b0e120cbc38e814b09e904fe0ae81551aad031603b8079027e031463f82070822108c20e8d71198621cc6a882730012010ca44427387aa06d403c816b02de4c2c06a8d1101da08e412d85bd195a33ec431802d22be2142103c0c5027e356420b80f91af103160da80c51a62356401782e71a320c1c6b582730b92014403f820713f61e12139c0c505ce3464028813f1ab200bc03b81b500f209cc03f8d030f0e16c42ba825b038e467411082d5252e364a183c0c505ce3464028813f1a62356401781b500f205ac0b78307001201b41398cb500fe340c3c3878504b646748ae80d52582115c947430787aa031409f816d02de0c1c681859983320114012430785ce031468c81b500a23564017807f0f0e46742d3889285cf031409f830707aa4c2c1738d45009e1efa173c0c5027e356418383d52616011468185a705cd0c1e03c816b02de35ac1838d0304b6011406a84711af203ac247c47f19690c1e6ac85a700a60b9e01781b5269509ce6ac85a7005e06d40b5816f00fe48fc3c38239233a4db406a40c5827e01dc03c80c507aa09cc013802f005a00ac985830684e71664062813f00f20b9c139848f0b3a09cc1ea83e52616010c6a98cc902ba3532247c13f018a0b9c1ea848f2616010ca31448f827e166417381b51a523444337805100fe34a4a2987bc84e701e443980a1036a05ac0b78009009601cc03680d504b633ec03f8c5b1a2209cc65642e78b32031409f81b500f20d9c0b5836102de17b41738009009601b4140861108e215b406a823904b601fc91f8cf7091e1ef2308cd2d0c223452173c5ed0b32031409f807905ce16764358d1500a21672435c36706c215b407682808b3b16f42ce461199624464435459d836a01e41b383610ada4cf414042e78bda166406283d5027e01dc0da836706c20a0c2ce8d0d1a5a34d402888a100860114662821f02ba34bc21482e70c222b72450c07908e2) (ReplayFast.packedGroup 6 0x14c41b0853500ce020c032806301020a042798add1606337466d826b1945029609f80a500ce022209fc027027e02942178c7518d210a435b413f804e079c075802700f204fc63a81ab18e2317c6848206827f009c0f3813f01f235c209fc02703ce029403c813f18ea03ac1738c5f03ce03e46388c6907aa0d9c0b6836102de4c2c633828104d625a40128889040f120463c413f804e079c07c8206814b009c09f81e701f204fc01380a5040f1adc634413f811203ec052813f036a082c10386611acd081e0da80a501f60d84032836700c20a04298853700c601e429a82071962329c651840908fa218465d91d0840f06d409f80a501f60d84032836700c20a0410384030812354a105c36100ca0d9c03082811a5634b46548409040f020464e40a5814a009c63a80fb014a35ac0138c751af2081c044413f98ee04fa103c061091d04fe01381e718de07bc09f8c7083df009c0d5c0f903cd04fe23f80eb18bd031623f8c5e814b009c062843b086a01e409f80a50c12172c0d5944a83bb172402f915d25e506ae013843b02ab03ac0f3413f804e031421d80790b5231ac082c5d1041e4cc2062c0790b52009c06285d10bf617dc1088d7e818b01e468480c4820303d410d40c580f2009c0da83670a620d841b28535050604040828009009604fc030806328a602048f585ff0b9a1c743a8831b09f6031209fc027036a01e40b5816f03ce31e4633881f18da02943e48471239a035411c825b18ca043e01d85a72459041601380790092041401e81550149041603c85a919d104066348d2b1a6a081c6958d3500c2511a062cae715c233c456c40a598de4dc4638402780f2040408780c5249e009c2e883fd0b52180a013c079018a0404087924f07fa3424080810f249e0404087813f0202043c03c80c5004e04140ee81b5014a07bc2028d1300a2207c3e4879307fa0bc407980f908ae32bc0d58c9128f217fc1fa8215247507be0798d51090632b20eed4651add043e03b810f009201b407e80c50202043c024807100f216a42e783fd0bee14c429a81ab03ba1c2427a83f283bb350c20d8d3c83570d6c1b087170e3a0f240b5859e821f03ac03c83d5004e4c2c062836706c20a042de810101f24b948cf810f082e1204656410f9a821a1c6c14101820a009c03c80c50b5206d41b3816d06c205bc0d580a502020f542e7930b08564cdc14085f70ada514c4b48025009601c407c836106ce0a04a29896712d60d9403f87870f0a457408789251912329c66d8d2303de1c6418c8b80821f14dc2988535193634748e892ff19dd040603c80c5004e06ac0528101020a16a40da8d5104e6012400c8017009601fc3c2915d021e14c408085370a6a01e40628027035635441398c91020a02940da8049009601fc3c391cd123248743c2915d079a0d9c1b08caf03ba023c6b78287124a09bc689820b00de23fc7cd8ce484e706d403c816b02de11c407680d5195e096c02683e119f906ae150810100f20314139859d045633f401381b51aa206ac1f0459d82020a841398079018a167448985748b3b0a840808d1300a204141398079018a06d467e802d00fe1e148ae881f1ade18242e580eb28950f86016807f0f0e46740b5816f247e16749a942a184e603ac1ea802726160a84028804d194d0a861b083d5004e4c2c1b38281020a05bc0b685c5004a06641508273018a173c0da864707c1171613980c500f20f54013930b020a06d41b3816b06c205bc025806d050216f41f0857504b6085406a84571a7a170601792848b7b173c35943e187c219646a991c1005e44621f0c16b02de341c6ae802d247e01fc11c878701aa46749aa427380ee012438281b5020a0404024804b002e006403c80c50b5201dc648802900fe1e148ae80fd021f01ac689881f1ade18242e582728203031408080290056043c6cb8c83271e3232087c079004e0404052802d005e0f84087800084e7190c139859487c301e40138101005e05ac0b7825b01aa21cc087c47f01d632b2052c02d005e05ac0b780a519f611c42ec410180a6009c0da807902d605bc080810f07c211c407680d50472096c56d923f195a120c6ae43e1821e04041f280eb18ba324c2418d7c8457082c2ba410f818a172c03c86090202014c08280270b5201dc0da836702d60d840b783e10ae601fc3c3919d0c8e03ac14085c101aa08ac22b84710b7a4d4c08745bd80f216a430485cb0ae60f942de45c180f2040411c825b01f2041406280770b82043e652847f021d170602981b507ca01e491f85bd943a354a2b9c01924990f862e586090b22164c1f042738c120d6c1394101809201e4062810103ba01a403585cb0c12014c0da807f0f0a48c48ae86470c8609a486b8cdb10ae348439f8d2283bb172c304836706c248a402480170b52172c00c86090b2a0d9429a81dd23524c9400b85a90b96006430494590b2907be047919483bb172c304888f009104060ee8053036a01fc3c2915d0f0e01241e78105018a14dc29885350b7a07bc03785c50ace15cc2e08c9b23a233bc794808f0ed6040455345c580a601fc3c292310a6e14c429a83e90b8a4744677847f099e35f421a8d888b8b11f42418cb1194610d42678cb28b7b014c03f878524624574024806b00d216f41f485c508fa207c68a8cdb086a133c68b45c580a6)))) (q (q (ReplayFast.packedGroup 6 0x368e3b481749b3b1e9c3f582be85ef00540974145828a0bdc9b081829b331fac3d94d97814211ea6cac2250ad5364e1328261008a4c3a6c8c20103fe380a6c7c3d909813626022804305b9340e6818c570d62314a681c6af0d6a314239bc6350d5a452c39b468f911a1f92344cd03101115a634785690d1136061c993289aff0dbc12549678c7e259a6bdc38318ca1cca6bcc383002250146b9c2e1008e0b7a6b8c15b206535ae1cf81829ad30e0c35487329ac30e7c0c24d5f8c6a29026aec3fd0f79356e2c285f89ab3455490b40bd846602f49124d5788fe414a6a8c62f0509353608a817c9a9718bc06b82849a931e743d942e3895e130a0dec127037a0b8a6a3cc9b0e7534c639f8d309a8706740cd82829a83078c9d08069050934fe43f86649a7b40dc7c782491cbd34e69b082f49a6f4f541cf914e8407080c6f44d358bd62722699cb4116d617ac5b446a18c5e1cda349c2ab0d421a4c4474d3184f60c6a671c4af0a261302177d14b19c61c841cb91532296061417780d70ad6089414342ef8732460c17781829a5f0a1c14085d70ee934ae1c1869f24153426684880c9a531a7c3a993ec9a47072c77c4d218d62392268fc36f076d320e3548c829a3b1ecc68cc79d02c534363518d0c90470e7c8a9914b1045345e1d493be9a2b0b742d982e09a2701c40a84d11844e33d2687c2df06d20684112824a9a1b04ac67e4c6585be16c46324d0b8f6634263ce815e9a0f22bc3db83e09a07452c8c14d018f52093a67ec51522ad33ee9d887a284f318dc13c4cf9872a0e746084cf58c721f82662c5cb198933ce3d283b499d333a47cc8fed1be533a667481fd04063e12030c06100ca0a02678c37f05b6096c0be4cef86fe098416a8732994b0e546524ceb9bf23fcc0fa8fa099930dfc1648cc899d3371c0fb8dd699cf161c2c6864299331aac0988c989983173466086e299cb08140fc8ffa99c718bc9ea4cdd8ba2088a66dc1371d31336625a86c30d26319a635c39f24ea4f52262c4c518d533562018e1a996b0e7c65a4ccf9bce37e40fd8e3e999b0aac18c4ccb82b236d2664c25506d1331e031814a998b17343a84cc38bf248dc2e6874a8f7f0e7c3df814524e933062be85f8997b0b341b44cb5845a0a048c480d70c5e32d40c24cbb80ca1dd265cc5e7214532d68a693d498b30eac62c4cb3826e0bda658c38d0769329e08a8ca6995f08c41304cad8dba1d42655c37106de2992654d3a3004d329e0508172994b1abc9de4ca3835e098a62cc6410c7e316264ec1cb193932868b691fc993f1c941714c9d9fce377481a4c9b923222c264cd2752305208e8c188230305325e0cf8c5c992b4f548df81849927117c8404c9184620da2647c0d302f932360b682ad22c91ea63ec87a899170484093802499130d8c1414c878cfe1bda642c3911b0a0f82641c38124c932068aa818498ff18241304c7d86fe0d8c166825e98f715e49824c798276058a63bc36306b20d9c5704c7586c60d6416f4c6982723022633c2af0cf9319616f82e1008e070a62fc949129a165262ec2ad0049316e8f3880e98b30dfc8b2917f055e165261cc89109811f8690a839b0fc12c0e2ba82e48dab1b6c36a4237889e114411b4ae1a2fe3a841b44acb871e2b2a56fc7a507712b6e0d7821e95970e345c34aa7855e0da250ecd85242d27ee8aa83b08f431e844244973888e10f403391ac92db08b41bf802722d6097a04cc099046d25ae164836892d304ac0be49678c82165236ac6d50b29249625884c09233204c1da491387220612481d1a50ea123fe31f8614914305140c1489f90260ee2448c53308e5223e2ca86cf03ca0c6a367c6c50d9e1652444c22d04c121de39091f890e70ddca0f486b86e64eba0e7c6a3039d16de01685b690c71244a03486186ea3f8242bc37f25a9214601991ee908700ec96d472380ae4b02303c7230c0d1f961bb86108f7f0e6474842e787060b9a3dec03b26a51eae02f90d68f2716cca11478f88364b82385c039252d1c160fd8fcc82a70f540a946c180ba215a105c5b104151ade1be93c88283085c0a046b380e6227a342c39f22a6452c3424687a73647dc1dd4685a306060c355813109e919be1d5864103b6462231dc53b093a1542308c53f2841180e29f83b50f4a50822ecc49921f1171629e83750a16153c8cc94128b7b04a40be41cf855604ac0e7459f83ae49aa2cec3930d5a1eac1dc45998a860ea43a6456da0aa056c7a2448f826e450a238c53d0a9d0c1e24c830687eb480c0c143e18272060a183c5010aa50bee390855123f22164317915324c2035c0c242f98a9e47dc39c42f1874e1e3a173c69f0e59024e1418287012644ca150c62b0e6109ce36392d88417011412d81c6840f16bc27441efa516224a0f3c2fb06960be20aac487030104fe286850b0a0a30e2074c16d02de1662062c6090baa190a052c69d0e5d022603480e6804f01e41b38361004e02240748c5f027e31c40aa80c518de173c052828109021acc63c40a5814a009c0448155018a31bc1ea930b060e31aa062c089004e04fc63880e9018905560448027027e31c4634866118e904fe04481ee81d3009c0aa8089811201840744089814a04fc044806701f606ae0d58d691ace104c6a841ab8356355c2038d52835710041ff8d76827f02940da808906ce) (q (ReplayFast.packedGroup 6 0x3d423d54678196098a950c4a525421592a32c37d0e59518e09b83971901455e2889156911b22340c1546190c222341f04f959f2a0ee2a2fc29d1a3d246648c8864a8bb1d849ec545b8cd2516643f885ea8af142c2a95455876a4c4e9898810a55b1d84956545387561d2aa28c5cf07e548362a9920d2355513e8fb85528c2b187c30a544d8c4a1a94399544b873e4c1aa24c36d0769429e07090a6a88f1d5c1654cf581c233d2827d04f083a104482052c1870e4b02933c6fd24cd23fe11a88fe839f0e040e7541386ea504aa21c367004e185c1ad8264a88300b400042fb873e0bea049cd43012504f602a813ca7570dcc9d5480587322012975c37f25d50b061b982c09d3f1bc474f543586e250d29c5c20103e6404a9bfd37f27154d4e9d79353287f383c20a8e34a87b142c2808b64a8770ddc0bb54378026002406a543599e605daa19cdef03ea3fa2a17c53d0a762932a16c39107c150ae0379268912f0e4444b542790b615421fcc07107f14d2e9a58550a8470e7c43b54218a161424621508f9bf6100c6fe504fa08e10148275085a10a101484753b5a75e383c9da8e349be737cc6f584031bd9507e1bb8174a8370e0c3994f2586ba0d5416f4e4f9e4a091c72754198aa648341dc540783e607fc6ef53bf83324efa4b4c38112d13cbe2598f2ea7c3107485d460386ee180a9a0cce526814f261b88176a75f4ebc864840521d54efe0ce8260a77b4ebc70793b5880638729d7c411083a42ba9d2c617004d3a1612282431d091ad635786b518514e8e1c194050e654e2e7cb8feb03ea37c2672cce5271607ec6ec538b99ca380a9bfd37f1bc207cc6e8537f83fe07e47c5535b83324d6a3c1c78303014dee6c480d4a6e322844f14f2f855a3cba9b7c5b1021509461288180a6db142c280850918754d8626182db0981324e6499096a6bf308c5a787e515454d6e0cd821aa6ab0e6c5c75353a1ba440c2088e26a6a30ea43a8534b8f5e060a640c251030525ae1c88c80859f0b3c4b54ef585563bd2582c50b0a122c129a0cfe71bd207f481a533f80d201ac666533d85aa132299ac38102d631768bf8c5d06d1399673282491f2d4cce1c885510f5e0612998cd8503094cbe1cd93f8a63b0e449fc5313906e154a2b6c56d1bdd4c3e28586f89dfb40cc6f4815d1df94c2e280850b18514c162c885870dcd32568a59153045a0e9c64a4271873609c23d2c7e50f4a347a308c0af0c3a184297fc189150d4bce4508be09a7304e4282839b1a7134fe69f88aca5db4fb49d293b2a5cb16bc3165271a78249c423d5119a23206d2970c1a305363e82685d2130e5d15ae152811d1b3215ac0fa8d0a9b330a941ba811d242e366415f456b873e04dc2b5528b8a0a04e469ccd1d07c11f763f38375023a0b0c33f872e8ad734e490b4271a2a61fcc2b5817f04e20bd213bc637054a0e64390829124fe089c45487b104ed1cf6257868484ef1f7439e928b04ed49d633f927485fb0da417e8280a5b71ac45f04c69826e31a296cc39725094b563239204a5a70cac19882b4a58f0cbc0eb81ed05e1196e32d90608fa70e343e952c3833e008400b814d06454b06313869b0e5919e633c82b4828b0e5c0a248ab91561be2647c385191d3f5609b8fd48b7b07f47f940cd870a03342de51b780de46da77cc3a71df14af66df93c10e59342e1cc81371a16060a957c6d1029947261d091c8a3a30df41d091d0a55b0df405252a584ea3fca94dc33b207d4a3e1b682c2a5170bcc0c15287a42e1abc942c7b30fee32ca940c397073e304293fc22706e61dc2659c2a5196549d608a82c29a0f0e7c6839306a4cb1fa41614c99874e075c1cf859f19320c6a92dcbe70bd62ef215dc7d70ee20aec12542a1870e0a82926c3870d221cba923c38706d148ee04d8454a3831b248e05235822a131a917c5e100ee087a63cc50518f11fbe1ba87e70fde15ac3bf852710c146468c888609b3b0dd408e8d9d10c148a633d84b70569364e6c9872ca43b045415f5219873e2872903c1d7074e32d2901c1d7074e46226a3c3931a8d47e6152941aa3df16242c78642a3cf454c8a58c94a3cb0db48d551df8d3a45828edccf310c1475e0cc819b043947463b091c9865a0f228e3c6350c722eca87cc76121f103460d880d104c5470628a9290a37f22a43b48860a37745743d54f959f2a20228d5c39307694696404914b260d3f861e78fe0a33f0e341c98c10a32b04e40b1516b8a4e1dc28afc76902e53f2e10e8fcb04414536110948d050944ce33986e2a233185c9ec50f9866e0f2286bc6250d361caa656c3a919593ace398872f0c3e1894759468187420cac1e445778d021a0c2bb47a98d3a1caa308d3b50f5218427f6c1d7230134c60eb82f1050a0d8c6984fe180be48643d54fd3874e075c1958fd30f6e22bc8c193d50d5618bc9f04fd386560e7c6b0818301ae04c47e982f09913060409893e30b3e1cfc6444fd5872e1fcc8a982f502fe072406b82809fa70d8c2cf4d199a321e9a7e6c5c703a13f2e02093e69e5316c47944fbd83c60a027dac30f05013ece15883689f2b454c6b04f298082071277cd1532296208c1b18c949d4717e4750c5ab09913a562d682628fa71f4ca0c83b09d23202c6584e49895e392264ac39f1929392635584f49bbb1e8c4304db5807e04ba450c3971141) (ReplayFast.packedGroup 6 0x539408a83d9098e53142728c630e221482631c115299a531428a8a3b07b2131c33f84fd134206244f7839106da0ed499d86fa89cb05ac08a858707b2055c8d284c729ca282ca1883d507ae421425c8c6309ca3d842028f66a9cb04541ec84c70a2628b435489a1031227bca71c36d1909469608a94c49c070e4c8d247118e221c5470154e191d60474a6689a0a9bf03e4a6ec38902f9536e07c817ca9b306241a054d787564622756c3251d5953560638968a9a70454a6654d1831223aaa5fc379297d533e1c182e0a11f423c208841d20fd53361ec94cb8d52131a8d2c36d234a46aaa64c2a50d620512a63c3d70c56032c23c54c587b2130aa61c16b22d95306863845f1d1152fe155832505c152f6155832507420c62a5dc0d7030152de8be8646a9630e4c17c54af82621aac27b54ad8a861592639c2170389074e63981d2a90b14fca3041d383a6161c2bf83d50bee17e42539484a92f487c0974eb79d6e120c23e8eb49d6f405c23f8eb6a90b022c21f52ef82d652526b1c57f0b0e52620e9c3d51ac6074c2214d639ac64bbca40c0192631358e6368d63142a35f62a187550ac9358e2c685870e6a18d43218d629adf124c4ff4d639ade0f54a4b911d1ac644026b7c3d51afa358c6b753af840207cc80f50518a8213ca730d0511f2609247305239874648e2636d3af18da0ff41ea94af295a52ec20394b1290252dca4254bba96252b4a5793af18da0ff41ea948120fe52de2c3857f296d52b69d78c6d07fa00640088401082652c4a56808ca96f086438c85fca95f52c4a5753a985c628b22d0c5a1275152be1ea83daa9030f54a4090b1083e42b2a40c40d080e42f29d7d4af2962520463693af043252daa5cc0ef1da552de84183ff212552d6122810ea96703d473d54af87aa42bca408c6d2962437420a94aea96303ec6364d31875234c2a40cc6d07fa0064008808ca77b090c74553afa75e42ec2019102a75f10241ff90c8a54703e48ba4c6da54631b29a5d045080a4132636d34b18da0f54846840521054d2e1ea8c6d081e5204951c3d518da493c1fe857f0b0e17dc38c8706a49f4ebc2078425083642c271ac5450a71363e200840d1c2131ce34e8d8e98db0ff42c383d51b1e31b49de8c731c6931b66c78c6d07aa0ff42c384010832387c639d3590e0d31b663683fd0afe161c70783d51c1610347088c6fa55a17da636c58707fa383c1ea8e0b081a38443838deb18da4a8c9ac850913de0a744a69161095131b663992a318de10042078c6d25dd47d620c8e1e98df31cc95183d523ea31bc97751f598e64a8c1ea924f25dd31ce63992ef07aa47d47078e1d07fe389a8fac3d523ea102c20b90aea3eb0f5485d840521b931ce1ea924f18e535de1cb934a9aeb47d40b14d63942a11fc23e8d369aa7354c1ea83d707b2358ca5185610aaa0ffc6ba85389ac7354c1ea8d63035612342b18d77080235d26b1c3d507ae0f64a4b83db0ab214e26a9c3d507ae0f646a9848d1ac60f6c2ad81ab0a71358e2b085551ac645b2a56d2a307aa42b420c90df0432422a951d2a307aa52b2a57d0eb043242326d4c4831b51335620e8cd4a95b52ac70584071c1952ae20984011c354a8e20d92a2a9530f5c23c54a78a12154a4dac397072226d44ef899512ca459c3f28934a94b454c90a54a38abe15842aa8d8d9b0645b26bbcd770ac63632a50c6350cc5527e251847492e7161c2bf801912e65264a00549d894611eaa49c0d72849354e6a985632925354e8638d53292d526e2b090c6a933022c2fc54978ab645b2519c50b0a0228caa4ac54322d9524e6b192ef8ab245b24dcd21713714a8e1ea8421081e42b2181c3032545488e304860d050d46ce2bc92eea09f46cc1d394289be7413c6f941a9848600cc22e81a9244651e2a48c2012061523e070897ca91b216c1dd488380be19c495a88830d15522e0b8818ea91307e4028932b08714d76023935ca90f06547f0487190e24674974c59b083a4ba2a41c82b0f1a10e2a3fc5cf044151ee31a8ba0a7530914916531b8026115272ec2451cb94a9e2e585d7043d4a2694484c69f6b0d8c7da524b8c6e21da855c391242134460708d109f630e0c9d44ec3826e347490b4e7386fe459464886468e0f1c1c7398e248f971e543e543db87b643a485c841321e939ce85c841b21e91c1e3838e3d080a4342383c401081e38621edc3db21a20ffc88643db87ca101ca4140f78e061c2481f90890e0e427c37f90ab01ee38243c788210f1a00bca3d84391ffe0f6c029804f21223d6c3e385f5062d0f6e03f81f107b510e602881f900fd0f6e0ad83171eb503de3818709207e51ec38486ff0e0642ac84485a30b9a03dc84d80f51ce6116c1ed8817104248c43bc84391f623b0c8488067254d3b0e32c90a924963ffc3ea847f1d85492e2e4924a9f63132c081909108fe03bc761443983e2085c98d8fb081ef51fc2e684390bf651ec3818709211207c410b8fb11086090c07b547b8e121c0c8448707213e17341fe947aa90b422c2009080a907431c20090e8a903423483f841b1bf906b601d81aca8ff16a438187a8a8fb466c8a24c9b99364e7aa3dc40108363824920909081ef03dc73954779bd610046f651f78aa247dc8c1547583463e3a65bccb708e551ce29984c0a8e315048c6546f898251b62968564a8d3))) (q (ReplayFast.packedGroup 6 0x8b467383ab01da22cc0a880ab09fa18bc2bf83d5056a0bf4220843701d60a040828a0a886f17841bd82650c2e154ca2c866285fb03bc1bd822d05f90ad61bd822d0756054463185870afe17dc15a8f1101de0bf607a88cd05010ad663180230b22283c3ab8a0b1b0644541b485e725a6243213fc58d0b0e191a076c58d0b0e191c1168ce70756520401180190b220e1c1b480ed14164b4c07982fd1a5d03b667388b3290216342c391450c8e0eac0a884a3139202ac27e854d10b60e1c8d28617045a0da4151876904d210d421b862f0e8e0ad406b827f01da097c0d088bb15b64ccc46c8d9d132922ee4e4857f0022071415b8cc919ca22ec4da93f8856b339c2c685870c8e0eac1c3822d06d215fc00c801105020ad496792a381f2097a15ac22d0046164417892a30569469611683690b0e15fc011801900221644132826101da0a0496781d7035e0ad28a2c8b32902339c0a88c63015644ae290854522d93e6e05084789b1b1d5c15048cd8b0e15fc00c8011009203f412f8209259d22cea5180aa8e8f516c2a944ff8b1a15fc3168d69119912ee1c193a687970f5c1ec84bb0972131a055c8b309fe12340e9815118da0f2c05584a3298e276449c829d25a902ae27f81d309520f2c27f80fb015617840e981510a7a22cc246862f0776216c42f876910fe198c33586171f361d1c6c64f9b86ee091c0bb4d8d83a605448a28934879713fc07d83cb091a074c0a88c6d0c5e237425180ab139223842f083bb10be21fc33186170c3a23043a3c3870e8d22ce2c685870c861d5c1e580230022525ca62461186ee18423a3c4ff0b1a161c07c94b6879716342c3864307961b063a194c28797074c0a88c6309fe0f541ec80f301f603e41e58a330a8a4eb427843cb87aa3b7487a8e3d1d1a016404794c321a200bc1ea90f518da0f2c01180190a8a1d1c0a6912b1ef61b0426a882511663e6a27fc1d302a2161c2bf83d519ce318ca4884fe94170df450544ff83a605446738c6d093213fc8d289d90eae36328d2cce718da074c0a8849909fe318c507949910b61da48d294c311b913fe0e9815118c631b450785450e86281427f910ca34b074c0a89145a34a4512a4cc49928ad524621f9499087921ce30e8872a75b074c0a88c6307aa008c00c83d9146613cc36e814a98c7318c3a9854927e6063a9d4c53d19494c168aa94449a6b0cbc9f14a3b893228ea4e0c13702722702631c3a50eb628b41d2875b18c6008c0c48011025e0f6469a84c2945b0de451652d58a7a0dc4855507b8eb647224c0c38513013c461ea8f1127ee100c815c4111c193f963a982a09e230f548568cd521bd3c2e1d7818e9477140451d942c9e03140409c8c809ddb02844314ee78a16153a6cac3911231357e50788dd132e142c6524d35804600441ec83330e2a04bc2634d23a9224252466c99912521f94466495d9192504c4ae4cd790b2154a65fc545260932962a68c5fa332504a520cfe520f607cc8154a3b8f5e1532516c333079127be24889de939314f429d88e093431ebca2b4981818e45f24a6c34103460a647c7491d82d21e7440683b491d750b409c8d1c8fc30a3c11387dd81c21f821e1c0c908e905461e189ef02a253421e1c15111d60f0c2c685870afe16441b6836f1342535462f43c382a223ac0c483c289cb124c9d643c3878627ba26fc0c912d10f0e0a888eb29865114404914b09be15141e144df990a28b21e1cd8114810546a45817109ca161c01180190022137c0a8898107861f7419b832d025e24740f589c9052a348a3eec5870b1a0f0c0a8898109be26841ba817109ca28ec69a87dd129a0cac4e482a5072a0b0c3f3914b0fe632946908a41145a1d5c2a292d4929b28ec2bf858709ca24742fc82950bce3c023eec3d909c719fc26343c382a2260426f817109ca16342c380230022191c31c812f1e1d05462718a410eae0e8c631817109be34d41e184e314822684272857f00460064008815106560b2c48e81c5145a053409c8cbf1dd23b940f981a31dce2534116830282a3054451d817109be34d44d089c909ca53249d484fd1d8505460b884df1a6a138c52083a3134213941ea802300320a241968a2d02a2272409d82a51d863bb4266814489c70e8c26f89a109c61f746318337065a24742b589c898c70df41e447dd9476138c39a87210746137c4d0837502e213942c380230b220df4631891d0d02272415a86e31a6a0a941cc86af19ae0da46ca87dc98c7138c6314d35804600440974c6383e228ec39a858d0b0e15fc2fc85e71abe190c89844e389be05c427285870afe008c00884e3123a0f1c3b08a3b0bf2179c0978f0a89c7137c0b883c70ec23f4c51d873509ca161c01180110b22272437186af025e3c4226fc37909be24741988c631482534c2718a3b1fa634d2a69c98118c62904847d3d7210b22bc3db921498c7137c48e833106f20e94505c7570791138e1d187610791137e1ec92ad243e35a435487571476130430b81b514820f5c1ec85390bd6341c4e48a2d05560c941d084df09c60c72272c11529c204541ec84c7031227bc27285e10afe0f54008869d07125334a6d817d018e03d44a681c70882282c8478df329b20cec147821f03ae2602272c4e5022a534c4d0811d11d603d4a6e44e5822a1394a704711819205f2272c115298a) (q (ReplayFast.packedGroup 6 0x151c47089d90f06277c4f7853b066e508a470c39f298a04ac0e9815118da0f54470880910b223e4a24899691f31e0c1dd853b23ca2662470d1532296450ca57939e91b324642a745478022238446c85470a36354c50248e191b223840a8851d0a36354c5078d071429238600885490a8d236600881d30a8f063c2a394c28bdb00142f694949193150c3a44783894602aa3a5c37123550cde008863513f10c561d4874e8023062446488d911c206340a883370aa221648a98011242a23e2008c8d911c206340a883370aa2216c3b4885922a600441bd80050746498411684ff05f6035c3c18185242e504c098834313a626b40ba874b062a055c077932c91f3452c9cd898a91932364470818d02a20cdc2a888592296004447c93d705f6232219bc33711c300440c681510a7a14ec0c494c711c10cde3ab88d9031a05442a8885b0ed221648a983a518c600441bd800503ba0cdc0c483c901da0c2c27f921512b924361cf83e10a024ff2478c3a10e95239e19291dc91bb142c9d448cd873a492a3dec3a51415161e75e92a520f113fe1d1918887b33fc413a907681e3031c12f401f826e35da008c18d02a203c429e87bd10b2216c8a587690022504c494921f299a1d5c08a895702ea0d0c9944011831a0544078853d003e12340c492ad0f7a216c3b485870afe0f5400883d906ee50ec0ba80a1022a131ca6681c709fe128ca5485f71abe1c9407d8df3048637547e384051f7513fe29e837702ea0454a6284fd275213fa3dec01f091a06342a8815081e306240c68151000a03c446e8c6d0f7a23e463185210a8a23063ab92048f7b06340a8818901e22374284801f091a154c42f885d06fa4ab443f877b11e217943de861729411ef639987378cfe1bea078c189003e12340c681510046004407892ad1ad223c49ec812f28ae1d5ca06885911f21cdc47342e78ec20b9a3a5c325269d170e1cf83e088730f1c81a43cba5320f2c10081f31ff50f5e1be90f8866f00141d2874f197e07761d2874a803f007c0c488c103ba06340a8800506fa0cdc63183a50eae25443a7872f0b8a15144b98929097e533219bc01f12ae06340a8801f03122304115c53d0d0d007e46c801f07ae11cc19b81dd07fa115c00283d501ea03ac22085c30872438c860905b1dae38b41488059005e01fc3c38785233a45743de87ab000208ac80b45c387aa077422085870afe006400881f1038617e42c891d10ee910e621c822b0002170c6d4800100a6510403f84830f0e3b1c8ce87bc8b870f548568e1b1d9e1ef401d804d269110e61ea88cd215a386c805904b1d9e00bc2e18057087209b499548cd800a24346d4802f119924362418ec6919b014c03f86391d6e46ec3c241dd803e0cdc0ee8939014206340a8818911ba14f41bb81770f46454c466850b1372474450748cd814206340a8818911ba14f41bb93ff02ed077646681dd18da0df448641dd83ba3c42486c5870afe4f142fb48cd803e03d419bc3d708e907760c6849f02a1007e0c68151003e0f0c00f85870afe23342fd88cd003e161c2bf81dd066e17da0eec1dd1b42425a466c58d0afe18b40ee80051199077648681dd0c2e001432e9262921b007c2c3857f18dd077600291110ca6415a00fc57f07aa004446c81dd0882007c000808b0385007e2c6857f0c5a236400f81dd11b200143ab890d127e44444ca863512ad26561229056927f243446c8005127e197482d493f8c9e24362c6857f0c5a23641e39096919b445c887865720b1077646c81dd119a0f5421f8141000216342bf862d0ec2007a466c3d51ac610fa459c2490486416200fc011003e4ecc88d80d5298222cc74441dd83ba062421d84fd11b206340a888cd01ae154c42c885b22a61da43ab8d6111f228a43f2895691b3063424c8150919b004400f80fd0312035245dc0eb050d22ce124893e8d8310242118e0a8b230004a039432886f3e1c7c781f91b910f2e7f381f720690f0e248849513fd0bf64fd942c820b42548408403211503b61bc8eac80f33e847ef81fb1f19001603c815109320012055c3d7078501e6002848d19ce01e4a0493a5292901e6055851b000a125c6b78005800a0f2c6738079292a0d6c39840798796041407680ab09fa18bc0a8855310ca204c21b8079126a225c46040798aa6216c3b483d700f232dc17e407987ae236403c83770a7a3e6c0bb454d8722517a21bc00507964eca002c3cb020a03b467380ab0e86001217ec55310b61da417e87e5053a164217ec2fd0a9901e646c89350fca277a002c4fd0032004400f916d02d601e421b80d5000a1d540a8855310ca204c36089350c3a277a360c39125aa347c4604591a5aa238221bc01907ae0ad21e5cce70c2e10dc3a183ca8a9b0a743a3443781da16342bf862d015610dc1c493ed097e1c4221bc61719ce10dc0a88027292910de082928c8797009c8b642fd8c3a2382082cce70eae041215ad31908e5041608280ab07964e949ec410599ce1d0c076810503bb16342bf862d27b104162c6858719ce150c0a88c630156151429083fd004600640a68743074a03b42bf83d500220f5c251847501ea11041be921f141617e434081c7020a07c400082b51ebe3d942d392b1102e077479d42b58a8a2702076cce701da1b04055838527da12fc13fc0c702f903b6459818f04fe) (ReplayFast.packedGroup 6 0xe2c39d83c104ef18bc2c3826f04da3ae20c3d2ad056a0e841d2838b030e254c493894f250e24b20c3c67f056a0d540c383c10e59061e2c982b5074a0e842c486e30746185c0c389a31486272c13b8982830f19fc1aa872f074a0e841d1838b0b1e16240cd83bf24b209e44d489cf130e0dcc1528291044e40f47f390391a4e0d4c13a82f30f6e061a13cc72104f2263c4af829127ae0dcc11382bb115109e60cc86af1c8622b43ef88050336256c113829107b209e2402c6af06e6201481e823b1f5d14de2c485810bf10ad60ce819f06fa0da40138617117a003c00e80170092035429b82b49483066c0cc8a4083f73e2c0fd8fd680f3066c0cc80789ac73eac81b82431cdd357e21b81f59bd207d47f34d53833a067c1bd93bf274a0da2697c62b1a3b0e1c9df439987324a1490b4d0b86e245ea673cc8511c533964059444995314746544cdf99be339478c84171e253396202840b1e29337e6d88daf07fe36ca65fc4a10ac932de9b889b099531d7c007802119521594296869d27ea4952654c69d0ebe163c2c0872b26d612943164c9f8d3a33f2351c6a306320084007812f033a005c0cc814b026e3bac796818f0a3a3d4c0ae8dbb01ea3d0412f8e51048613fa18cc0210632067400b819f06d2052c09b83c11eb52bd61b69218943f0dd48ed49db8eb2063a4e0c54523810c6600b80210632052c4e0813719bd27060108319001e05ac351812f11a251ac4c7431986c2066c00b8021033e0c62351c19f03321a8c16f48bd82d60e248bf45479f9e202227fc927023a22f2262c7030bf10f5650b8a1f13b6167451243c992d60ee218cc319255e0c6a1b2c6d523d10b6e36c8ae0859b124c89c40dd83ae4772035c16d02de00942b7941480c30e8c1bc83c9045a3234166806b0a6a0d94298816b2886362416e82e1012606640d780e90a8e037403082db24ce13140c680cb01d603e4140806f09f613fc1ea89c109262c2a4e0c49115ea293409b8501072e14f464044ff96122c4424883d59ea23c1c0ab8dfe84b70a1c274828080d701ac16683a306f20f246b4825b193d01ae8b383a322ca08b41bc917504be06dc03589c101c634ba035c379045a0e8c553806b01ca0f52035d26100d613fa166c22d06f20e8c1668c7d28860da216dc06d00e60a02166c3a3045a32dc8a48379059a0da416d8ca8996f189c65b4cbba49e4d4ca5584399b1e382a101ccbb0872080c7c74cbb9b223ea41028dc8996f0e8c30b8027045a0de45538043191a024c304894701d648e2652cd850305325e8d3851b0a66130a645c53d0a12329263bc28f0f49185611a861498e7455490a4c6f8a02153a636c9390e99318e36c86d30b2911c62808470819f0e2409480ce87ab08b41ea4c5d845a46bc1eac28122fa0f5412f4c598c2e35a2570c5450e912b6e34e857e94670e44514cd1d030528561c1872e941f150c3a689390e9d282e853921490a70db4a2244e1882e138212cc02d03ea0144a05885284ab095412c8368940b1724a41934c93ff150c32449f983f2207a05ac24701691e26047878926e9223e35491a08b0b160c19482ab0b0a15e444749efa6de11ea4f3c387249a4b0439886210b2924e62e987310c1224e24efc6cb0b31276603691c493a718242ea859482f715040bd46e78dce3bd437040978c16025c22a4005800a45624e4c005274527060028c969373001462e49b5800a4cd24d6c0051a1526660028c8a932f00147594693800a1a4a4b3c00512cd26560028c5893170014570497b800a31da36ac0050da9024e002809284e7001413940e9800a03a2274c00509d1081e0028206911f001444746cf800a1b3a4b9c0052809259600291b092bb00149cb4957800a4d0a4a8c00524a1251e0029244927f0014909446b800a11aa49cc00523f916560028594804b00140124935808231ca494d1cd10d92466084916891f300840a548518ba2084465d44e190a21ae427048e1a36a0c9c93747af80763a7a3c1c6390c6a2eba3a0c63928f517b610c85fe8b1b15e4370457f895e14442604547800a0e9c11682ab22ce32340b794431b12009499f8fbc849b068c12640b7800a030405b43d5800a16c427443c3800a03a40244337801a49e20e9c1d3066e3a0422c8e76866f117422f90ba83a74414745845b2195054630e8a6481570db4906409186e232c2011c8092889006624c855280230e4c24c863510ed00160e983c325de0544631816b22da151451980ab0f0612642a9885b10b2454c0118019029a0044002858d0afe0f5419b89e713be48541f08139284a14ec2258965069e035c3fe8389273a18b449a87310c3a1d0404884d31ed10cde0e983c325de0544631816b22da151451984990aa62194409885922a600141c88185285a035c070897b0a9a4e744a340ab83a60f0c977815118c6004419b89d90156283a1e1c1d3002217b40c740ab82d64bbc8b681510a8a142c0558a050aa61ebca16433783a600446368d5302a2063c631816b2255074e2a381d30a22054400884fd0a26063c055855310b2452c9cd83368157123405583c2866f151c0e980110a2205440c7851309fa27e450a8391092a154c4328813076a0db44d6812b2999074e0088c6d03a605440c794c502560cdc4fc89ad142a0db43c18a290a764ce4a2243378022074c0c7815118da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ce41dc406b84521a74035818b030e059418c833b117a0ea41d3828d01b228f4396948f1f2903660b2806b0632061c19d88bd07160ea41d3828d0d120ed4404914b22a6202c174819b032206648a1818500aa13fc4a788b51346290c4c18c8502661c849cf873b051e49fc06c85bf04ea0a9c35d8f85111606943b544ff82ca01ac18c8229030e0e2419d88bd07160ea41d3828d0d120ed44048811106e452c33f84ff100a1c4408a83b5101a1dec0cd81990a16247491786fa900b28949eb896e89ff14ec77343198d5208a2035c22902ca01ac18c894f0d520084007812f13e20dbc0c7839110d50c6634e8228856b141435886f680d701ac0c384ff064e1a244028021002e05340b2818f0dda08a433f85890336164c0cf8391056a0c643aa83b5190a1b844048a350646452c9eb83a712ed0c661c88021001e04bc00b814d06320ea41d388f9051e31cc1d848f9930e341c4bb43198336067c19186ab053a3c147a58159063122562528d7c89ff08a40c386ed02ca13fa402c22902ca063c35488048e5335846a593d480d708a40c381651262003c010806b09fa14144f184af0d5204bc26142798f461f92035c18f11aa1bb42c485810336003c0ce80170042164c0cf81990d52264c19d812f023a22544b082f1074e01ac07780eb1316087c39482791c9e146ca1848958cfe225447c86fa900b003c010812f100923e60cd81990bc2087c04585e513a92256a52889491a338f47bd81571e4d1cb64a4828f12f913fe354833a85cb1504288856484531cb4114818702ca0b944a7836f09fe23443aa9277148523460c5836f0722003c010872f070604bc435c86b053a0ec2435c80922a650b451788058a220b8a27fc18f06de0e440cd88bd07121ccc30b9445194a2024405813722a6452c4e58185064e0ea41d389a31486260c39093d5051e089c13a82bb1fdd0b96114818702ca0b9427f833b03164fb445e83a90ec913fe172833587020cd2172c72d030e05940cf8199031e13fc1938383243e0b943aa81150f2e15fc4de85eb14691e5e28288ea89ff1cb43448021001e04bc0b2818f0452455c15a879719cd0ad627f82b511d6250a3cbd157100a04743cb84fd09912016642899a8f2f066c0cc88eb0f2e05a403b821f100a1da46724805a2ae16242c087e502e6285c0508c970bed1e5e3ce880d28891cb6114818702ca003c00b8021033227c4498872d13d6062c46a83770f2e0c9c4c9812f023a455c4f1814d027214147748ee502c6090c8af879a8f2f0cec4f88797022a15fc4d889e3196e352463c4797833e06641c182e48e5b15240c78389117a0cd419d835387520e9c1464335833e066409582e484df09d41378fe88453061c0b28335065e32a43968931132626c415289eb072e04dc90b87b10f661edc3ce87f7232e0bd41b981f103221e5c4f18f010a02149c291816702c60d4c93f84d9005604641148fe08e5b061c19a8689065e1cb464289bd0f2f12bc28a84c08e5b061c19a86890d5f32c44049153091d1a261b6836f124d0f661c8836d14390ccea39847486331bdc99d83b885db10fc10c843c85bb190c14242b5929e14144a1428d93ea423c4b042799de639341248f02830f061c120d35b23ae16242c0827883971a243a54187a6b605940cd819d0396061c0778281050a0eac8f741cba3ae17d40e5870d0e064d6c00b802101f609040a591d703961c0c2fa870d26b603ec0cd819f03320c6c7928ca92062125c24c8a068483066c0cf8199063e21ac4db824107060b7a120cca9138a127c81841cba6b605940cd819d033203bc34e903f030e0a047928ca927da063a0c3c18712460a744b0418785220a5c4984165856a0e840c3816506aa0ccc18c83d882cb0f640c382b507460e841d2838b06aa162400b80210b261b8c3578953130e290c0b2814b033621ac19881cb12410596113819b033e0664146892106624d6c04582dd00ee20145088115026e143479b8f2d1eb233840b282ed04821e743cb46af8b260ad41d283a10b121b8c1ec818707460e2c0cd801700421cb4198814b11a223e4480891f0d5e04dc79e826b04da4f0a47cc19b033223e435781371e6207cc79e48f9929e0a344c148d1833623e446886af1306072e0e581371e6923e648f86af11a304dc7a4486ba07a3d041798fe6900b005c47c472d83320ad41aa8187033e1cb23efc19b0332260c48086af1ffa07cc7d743d9830e0ad41d08355033e066449683d9120e0cc4396c6a905bd0f661d083a312be0d540cd819f03320a341ec833305be0f2c386903e87b30e841d1895f051a0d540cf81990e5a0f641de82de8e5b06647d083bf1f1d0f661d089cb0b260e942c486e30746257c14681f1139e066c00b802103320f640fb83c119d640fc83e906f0d5a4a0c0a589bd086610ec27b43d983363fcc1df8fe684f3022c2fb4187830e0ad41d283a3130e254c14883a50742273c09b8021002e052c1ec4187830e0ad41d1827912460e841d1895f12b61c8400b8021029604dc39687b11ad51cb61d083a312be0a941b9838b0fd21dc443583d9877a3d0213cc2b5074209e495683d9131e272c0c68189138a171446843d980420e8400b814b0b260e942c486e307160f644d186af026e0ef47ac43d98e420a9493f9287129d09e60cd82b511520e2c3d8818501ae) (ReplayFast.packedGroup 6 0xde03581f10336003c00b81991e0a3e8403c903f19d600dc08086ed0e261c24520907d057a1694338868b110e473c04683fd252e4122080c06b03360664675903f00f23fcc7d081f10b12160400b80210bfa0ff421d8433209241ac829938d00be172440b923110d20fa495a8f4b09964bf483e406b80d60a3451a819b033223541de810080d701ac0cf818e80d70a34035819d033203c20cfc18b051a01ac1c393bf04021c942bf82010eaa0664146819b033a01ac1c3825f1a5e03d410f85e10d1206340cf93bf0c2e009c923838b01421384147859d11f20f52100c689051a01ac0cc819d070e097c0758241031a067c9df8617004e491c270921f0b1e162419d8a11074e1934100907889c30a34035823904b90a3e4fa89f11156278a146c28d1212059446a888b1a5e0e2c1d28901031a243c490891b0a761274925428d833622dc146892109c209741478187120113861468921116e0e440cd83b71012454c8a58729211e2402146c8b70722066c50083b71012454c14687530d963fcc483914305e6228483e86c912290a3645b8a01051a1d5448d84e1093242aa146c90b1236138448f828d116f06740cc836f06e223ec07888b69217247c2c485810bf2242c500c29d04b9242e837818b0bca22dc4858371190a129c5008d7c947b0b2c19f46cb87521b2a51ac19d03324c240b24347893218e40708347266528be90b9155227d1b8e34e8ce28d970b2c36586e2917b0db445e4a2586c214c43a742a9811e0aa250bc58f0b12191a508c3a922fd283e1bf8ef49403146c2888a00940f20cc43e86688e5b0eac39648ed895e144427a44378a8239220fac19b033210dc47681f4911306cc44449f9808e13224f5c96519f922ae35693070a0a22aa4efc75f0e552756810872520450c4e189830f06d107ae0cc80250466254499381ea939f0ac49ed413d827a1eea296c52f0a5a11d465384c293970e2439949c58b5616a439545478722151ca2f49bd82da2574a2149b78a0226c624c93a89353317c1dd49a3872232924c9c3a7282a264a4cdcd230001264e1d3822d0502078c1c3899312ba05b47d94993870e0e9c116944323c231724a1c5450d921d4c1d5874c8b830dc4404880b22a61da48a1815902e913861c883af0a761384a17838912861ccc9048d690cfe2c341a08aeb0a160db4a2494e3194a20344088b09026a1dec41b86fb0aa61704a6e80f5131e144c5808415084637ea4c7cf0902ae38022e0c115097e247484184230b8125261d383630566096a4a1c4e10a7650bc1c4839112922b34063896915d651244048811229620dc24c939b1285252630b84e10a7650bc1c4839128be0a7440888370bb212644a1cb0f28ae1f7c58648b39166398a270c3af251a1384069c0d3191e18ac8b0938104c513861d789490d524a340678389289a070c4a18391068203243888115097e263c5638ad306da51242858ca5102239b448e8fa7210604d441b84e128ad263e14e8d3d0e4a40fa349c3290d25261e2078d8e9307106ca55497d882a33524bdc35d1f6925de1488d1092df01444fc417b8a2205ea473c3a111cd24660218918835b169c0d6496186be25ea237c75913bd025e2378096926b16b449a42bb86e60aea349c3a70d251f4e1b687d292bf0db48fc495b872e4a1a4a9c00f1af1253e1cb8cb29293250c94683890722252440888371012454c1c883e1129e5264589494f99c62c1400c4943a51a0e241c8869d22c2250c4048949a8921534563812b0e21250e946869d22c20e243ef839122a64fac56a854d07c2204458a883719c62c1c24ac495294d24c62a291f10c2a318a493c54518c61d32491c5450fc70df41d287e2918b0acc33e47e38eae31b446047df8ea602923adc3a50eb60a221d9d3eb10110e3e25984c2868f0e3c29284890fc620f41a383b28dc7066c96146a3a94a2162322c755141d0b761c3862b22450976493858f0b12066c0ce819f03320b7412e837b277e097c30b8027118a491c32283bd07420f0435180eb04ef09dc771826b20511a8e1bd93bf0c2e009c462819d0332097c2c48593130e257c07880f50d464d6c37187de918b06740cf83a506d109764938d1d05ba249c0ce819904ba248c1aa838b04be028469780f1052e25bc47c88c49247185c013819d033e491a12ec2dd124e24c412e8617004e06740cc80f101d606740cf83690716258400b8021031e250c49183a90eaa26c40a58cda928703844b04931924e06740cc838704bd0b76493858f0b12066c0ce819f03320e1c9df825f0c2e009c1b483ab01d60b72496c3ab06d103c61c280f0924f0594498806b053e23ea0c3c18728890aa601982a924590d4e1a9858f0b12066c32189f5075a0a1406b9150924727d48a793d691f314fca1a4201833609dc31a898680f3066c03c82011fe607dc837420183e6080481248f58b1216046b648ed83360664471c43703e607fc6ec48d59aa6059245ec39113f62282325c2970c964f5a45ac2a5251d222e1d18d5290d7066c0cc80f519d5201616b833a8e5b150c3a746bb88ea003c0108c97025e1aa4a39459d91aa23b447a859d11c51a267d88ca889ff126496a431986e214fc0ba42a78bce34fc9ea428d8a16483a13ac4f502623292114c759295906461b88c8481bb0c9c06e41879012454c8a5872881b3)) (q (ReplayFast.packedGroup 6 0x14441e683cf1166280c518849b0bd617944df8427105a20c48a9914b102635846b593d523064f5c34980d7026218bc35589791fda245a469c4570316008a465c617117319fc4e545198316146245bca37133a34ac518451988ae008c28c84fd1166158429f8391143e144490f899c91671b3c900942c8a3323dc24588db09360e441e783d10a320a5c14f829d118e22e445f83ab045a121c06b91af05e218bc46988ab890a456c90b45198916236c24d84570046150c24588db09fa0f341e787551156109c2f288ef1a56345c28c88cb11a622f447248ab872220b4418915310260f8447282cb227e234a41dc3cf07a2124c41d93289117124c2424887853a2b7c3f2486b86e2466c430443781c2121a011c391086e008c443921f11960db443588f71116287446948878eaa21ac47b40238916221c45580230e42284c24d8563079a3552455c3910a7e487c0118721143e26aa443c53f06e235f42468755079a222c844921f075e0f341e8833b288a1ea44058617110d22961b0835b06a5222e3aa848b079a0f3c1658599204e42e2011c53f06e2008a21bc8df06e20e4445283b71012454c8a58391030604c4445942d242e150494884370dba26ea452c29712e20a7c14e8911127a0e1c3b18a27240e48644dd476387560d4a387d40d19c604543928d9702e514b61e683cf19c6113c85783eb00d5122e296848b0a36129c6be870e8a5b146c29684a71af9121e1e783d1090e0612296c391094e122c28d818b11ee0dc429681850306485490b83e101ae04c44c489d1146e15042b283b510161da494886df132625543f28a2719c61c948a0806a8a5b122c0c588f706e24c12245c52d0ec6122c9cd88af0f6e18d463581310ebe27cc43589dd094e146c90b8d07136627942a08ce325221a9434a87250dbe450401b448ba73622c4409854d0c6a31ac1e883cf115a1df424580e11a1604dc0c58693117e231c45c920711a514b6253851b031a15942a0839f0a5a1e8c8a9914b07c236044f2452d8a36062c0c685650a8221ac1cf88a50f6e22bc455852d1b02235a455cd8113b914b628d8565031a0a84296837106ee24ca452c88b05420f844f288e5128a0dbc296488b87c22862443c83308c1220e41d8d8090d70f3c1e8849310d34e6c41dc63510751fee3be84848fc71ee40c147cd82721ebe31a8c6a8e3b50b428287b3232e1b3a373c3cf0a0a1b9c38e4437944e286421b939e8e3b0f4c1e885050ffa21043674717822a5032011c3d307a21ffc011470f831a27da373c4d7108e512a36ac3a906a51b3e1e983cf02721362365c37924910966179825883f74ebc0fd425384a60b3a364c50b28311aee6b486a916051a4e14f83b88d130aaca6744d78a461ab426b467786da047467981728c9b187c01b46458cd622949ea45fd9d0a22ca2cec05f08024ad4954938c8b2b1c4c2e6830d0f9a44cc29b833a89ff0a7427f45938466027a2c7c26b00ae07322c4c5cd0e0617da007c00f13d5161600789bc8b03003c3f14537801e248a270c00f124d11ae007893086cb003c1b243d5801e274a1dfc00f18c50ef60078938875b003c4f34353801e191219ac00f0b0902de00780b6800b003c0024301801e2722147c00f13590a36007899884e7003c4cb425d801e1a4a120c00f12cd080600786d483eb003c650419f801e09ca0cec00f0d9d066e00789728333003c4b240f7801e257203cc00f12ad01ae007893e80b7003c2354037801e1652012c00f0049008612a81c2803b016c96f40178cee1cba007c079004201ac0f888f5003a062c035807903e2067c00e8689068203dc00b800f0332066c674808d094e00842b080f51ad201e40cf868900d607c41a080370b1e160435d862c803b01e40cf818f002e01ac0cc80f7033633a403c80f5009203ec00e819f0042067407881f50eca0e2450841f580f200842c785810e361c3c4e583330c5900de0ce819922e50076010807900d607c40cf833f0e1e0ce400e8719006e08041d68759066a063a00ec06b00f207c40cf833f0672003c0ce8017003a26d40fa420183360a146a183ab00f2067c035819b033203bc1a98a0119d100de50b803723dd07d6344818e806f008403c806b03e2067c19f8339006e276a03cc06b00f2066c0358199079600841208717040207c4007801703ea40cc7c78fe7207a023421983fd205a40bc9c6805f25524ad2120c19b00d606641e581f10a6d08060cd806b03320f2c01081f10b121604262419f80420efc46a416583fe379a080c1f91ba900860108165047228d4035825d10d5008601080f780d601e614d825c806f003c0ce8017003a0eac4da402180d607c42c48581033606740cc8037004240fc07b8341067e0b4469d807919d60c0497885fd087610cc18284f681ef40fc010806b00f21c4c38e8f38804300dc03581f10b1216040cd819d002e00842c98199235a40fc07b8341067e053416b82d105d234ec7d08ff300f233ac8298a411e961b9c2e485fd20fa0ff421d904909aa1ebc83540f7a07e162400b91ad00d601e401b806b03e216242c0819b03321c4c384871d0bf63e847f980f720a6290483e906b07fa172417484cd0f5e412207bc06b03e20ce416b82b70dda01ac0f8819b002e06647d08ff300f233ac07b8a410b4a1c743fd843320fa41ac1fe888320a5) (q (ReplayFast.packedGroup 6 0x14fc0578493140e11a2474c023106214b431780030eae27b41b8824112fe1994919483b896a319a332c80f10fe202c41980230a5a1d5c4f687531472000c1e683d10e66185c332829d1296458450d853f09261182332c0230cca17946718a08906318bc011852d0eae27b41e783d1070e252c2a688090fe2338c504849709091f4e296800300461d5c4f683710c7e1b9e4bf860b98e648ca2b8c4af282d14b613a85450e9a0d5457083cd079e1cbc39886a50d2a0f5485c41f58e9e28941aa81f50a72182c39842758046151436e89c70b0227b400183710d5d00160358ce2800720c4011883b147209d43738831004614b451f854511d205ac257853904ea13f400186dd27f604c447789ed072232941b68487133d000e4778831004620ec51c82750a1a2824a068023106227b441d8a39138e04dc13a850d141214b451f854511d212bc27e83cd000615c41e781290256267c19d88f503320fb4278918d0d56018c03780050fa637f47fa8ebf04d6522247ac013236a3d32373c505145514b63738831004623bc4f6921f0a591b9e39a8831004620ec51c88e904ea1b9c515850d1412338c0c48cfe8dcf008c418872110761b9c51c48ef804620c40c488e891cb0f4c1e887210ffd09fe1c2827e91b74e6c51f48d7846208bc6cf483b804620c44748389255a1f7c4f68a3f0726235c41d8a1a91af008c41892ad13da23a41c487df147e0e4c34e91611296517c183c307101120c641882750a022394257850b11de13f446a48c78e7e0ef2441c5ab0b52272a418c275110620c41c487df0d3a14242808a1319c628da418c88304ea140428484fd0d3a4ab44638ce310622792463cf39140522ae2518332910709d444188ab1062236a455c50b04e9223e2808a30910713f42858501148a28c42438537134a27cc1b6854507223294098813725221b744e64839893220b6a27939a860f452c6c0427584ea0c1c31a849910590c1e13a8883060e008c5158023031227b4243852d933e10de1b6917a84eb220c183802311ae10dc5158a3f004628e4011853713da0e442a28487133e0db41da880f101a20bc3ce852d07220ed4406877b004612bc8d0867f0dee1bec35585e51412144c13a452d8a8a008c08a8163026204dc4e386dd2522109e28984271411121e095888e886f235c4638437148a220c2a2853713e60e2424389cd0dba32b4317852d02624a442898a0d093e20b641c88aa8a5b450c3da877d1155121e09b9463146614ec08a8711144110de44188f50a76062429689dd072212642a986c9086e121c42c829d12e2035c8a9893d1326485c4dd452d918e12bc4418189071205aca2688f70a8a14e422783bf1212126441689d70a2614b2484c45107121c440cc8115019212bc519813109ea13ec25f806700da272c23680fc920336542a948fb8c5645f247bc883031227dc1c4839101921c444b4811513560db4a24891d1012204403b9153106e06142a980d7091a03f247ac8830312231c24589f70a9e21643f8854528c626cc656862f1155231e183888311ea27941c8848b0a7628640648969118e267247ac1891105236e0c489f291af220c18393f30ea622cc51b8023147e0e4468689ab118f12649899448917f045438848b38ec21d4c4fb488391060e7c459888291570f3c1e888aa9167008c47483cf07a218d439d88ad0efa22ae24c848491070c1c47288f70a8a220c2c088d6910723dc1c8802311d20f3c1e88499086e154c24388c710b2219406b83ab0fe2204c242854d0c5e46bc45f48399072154a424c85d0aa521161e983d11d550c1e09c830689170f4c1e8854f091621641a487fe90631264441471b8c564c7a245c3d307a223641a78eaa860f122c1e783d309b2465c42e83068917008c47480231166122a38ac243057d1b3e38a871b0e5d1a261948688891706244f640239156008c0c689e5106227dc24589d70a061b3c4228849105e1ee490b89b308de109c4f9478b8e420f4c1e783d10d5a1e2a455c511115520b61e783d1084e20b48a987f1242e12144d9862f0c6a32b44fb48ab80460f3c1e8818d106227dc46d843712c623d42b182cb0e5a26cc31788aa886f0e6c21b48f5831a008c4188d7d13ed236e0c680230916125c4eb4869a7aa12046b048318046122c0c689d70a330f3c1e8849710d1008e0118519091620c44fe88f50316129446d83910e3a0dc41da8a031012150425786851afa284a47ac0231062122c288871d140520c61e68497106223d42b190bb0a1a008a47ac023092e20c428683cd21a120c62af85611061109e1e683cf0bca125c21348ed8a8223b2418c3cd218d008e28c80231442129447a8a451afa14640118a21094a122c506856105ca20c247ac023091623d450648df8d524582418ca31106222ca011c5190316237c28e8023045223ec5134023894a008a47dc4a511be122c50989010a0623ea480c8b311f7241c51b48df91f61cd446f8901120f1d7c17249019166122c47a8a0291f71cd446f84fd031623ec2a0875f0ac923ee39a8519091623ec48483710ebe0a8448389009213239428188da920f140c47a8a369203284c93b893691f727f42818a1891eb125c44148df8a3212342528883144d235634e84c091070f3c1e8888291a714fc50f48318a06143451845198916146446984fd0a3a) (ReplayFast.packedGroup 6 0x32b41558ef5024e048473989510bae0524485499d864e06bc8ee81df133927464e78bef026e485407086391aee1ed42929390939f14ec4e6c6a30aa121263ce88489393142ca2a49c7853a1b224dfc6390c3a0a44334428d851a53724dec1c7008e0114a6e49bb998a26b249fc93f1c6926d628992909367173c278445386f60aac3658c9112a20524229934e83ef07dc000499d933a191a490c0370f5a24824d6c8830bed26ae10281f92049005e00b93b28b0f197488d427784ee161a4a5c94b20c12696284850b173d267e2858ac2802f005c3d641f7a7163fa40fb9056933b08c463f49998a8a1cfc27d497383ca25ca4cbc6211b3d0b3e167825e932b16a474a4989a6823184222497f8a8a32b24bcd463180d25ce36f831e92e308bc04f4965a52625924b3c147139d2596a3f8573844215cc10d49638836210a0fdc1fb1f2e3fac0fb906283fb428c70481fd1ffd257629a893e8f8b05b43e249579e3e389c0ab8f6c92ab09942d8825e929740740fc8e32928b078c0a492e2927f48a41b4493d854a04741614939884a106470649378a1630c2499c6a3077524c62a286210c4e26541df91f0817f05240a380be925b12bc27880712521249e120846a924715143a98d168ae716b42fb40bf8ae602fc01249218462099248fc22d1259246e949901084b3171c2d38258922f04dc5194915932a024a307c60f2475243e676874e8d9b05240a380248d871b3436183ac92170aac19146238c52188c01b4573921e0092229c6df0dae15ca1e7c09f27f6114c1e746fda7ee25f481590ac8d871b0c37e890a9223427c7ad815b1c11243e4a8922492171eb44e544b7803612dc6cf4909a8922faa47bc2b1248d23d61f284fa91df0f9427b48e98eca4fb2472ccc51b0d236e1f6843e82cb05947c646a18d561a8414248bda8262f8a45bc1af22ea098c3928c74916705ac1468c7d045e491a105d3e70416272a447c4a10a3610fa433c67f26d5211e1c380a4908b075c191419f833e514a418c1d7043d20be1b8836d1509200e15880248fa70e243a993ed21ae09cc34887d290031d4c96083ad249a1f4e12086c728a509d625982748f7314f429d8ab08f5b189c31080368f43128428d8c388f170e4c1c68c0c8d171a2c442878a8aef200c3c54003800615da3b7c0030edd001e00180068eef000c3bb476780061d9a3c5c00310011e0600188668ee7000c3b9476b80061daa3bfd21517591d2e2af8e3c8e3b158c2af90d08e2f2a4c4308bba8dcf075c69880d7191119f609886ab11e22dda336c5e70cd918f62f38781279d14ae1c383528a0f18e4070921522b60b3227fd2d9242d122e116920305e20f4e31783cd81ae0b321adc63d1a8d0d1e14b8346837f06fc6df89f885b70aac1938c9884eb048c26141f58f6222a48c18d6b00471aac09888f0800709d433e80030a7a07d4422854f0692216442d91530ed205d408a802310c2485c4d589d109161aa4a5f89f6804713fc0018537004507d627f84af09fa14ac1e6854507a250741ad872f0d2a0f4c57082db03e90f4e1de83d509e10d6e2a2835a87a31514257872b0e621a941adc35506b61384a0b874e879b14ac27f82750cfa1b9c522850714261c5c001867d243e26ac1ba82750a7a0f341e983d102ea1e8c6b287fe8dcf000c33e921f13560dd427f8275255a327c05289f7022a0e1c1c8947d053a2552295c52b075e000c011c1710046063a295c67d11661c744f98757148913fe3a586e704ea223c3a584fd04ea19f4001853d07a60f4495684ff0a561ee43d6877f13ee50b451b477f8d3a000c13a853d0fbe0dac0ba8115099113fe00182750a7a0d3c78092ad0cfa09d40018a3713ca1f7c1c384ff12891d2e37382750cfa000c29e854f10b61da43a59413116d1d2e00182750a7a21141a78f008dcf19f400182750a7a05c4011871d108a0d3c640818f0dce04e451b471d8a1609d2373c3cd0eae359233ec275000614f41e983d12822523228cc06b0e55109e1599324879f1b34361803684eb008c1e789ed000609d451f874b1012452c011827511b50f3e0118275147e1c8400183d307a20f3c50d853f084e14ac3d187b9242a485c43087e512fe271c4cf894b09af0c9403043cf804609d451f83cf0a3228ac9568a390d5a14148c1878b108e135a28cc02304ea28fc33e8115281a1464504467d8046000c33e837506ee267c46f894a8cfb008c13a8a3f0c6a19f41e783d1265222b4457877d090a123424b8a090efe000c1e683cf02e6028438790b908f6031486d467d804609d41cf8a3e884f008c13a88e5147d09d6011842714724ab44f687df070e252c14e87530d3a34ac4cf82751456000c1c888bd138e25dc4bf852d0f4a286a332c2b3048114b6397872b06ae189430f820106ca495c120446986fa1d5c3974427804609d4515800307a60f3c21389ed0eae487c4cf81390a0a047426c87a102c5109e01182750e3a28aa13ac0230006151413a852d0eae27b41b8842723e21b9a213c4690d4a11a434a87d30006008c296875713da0dc43a98a3904ea1514120803712fe1754919880f105e12bc27884fd084d11a63178003004614b43ab89ed06e209d4418846911d212d433e82b3138e19946584469804620c4296862f0eae27b4399800300460f341e886170c4e18944a58a1b053a)))) (q (q (ReplayFast.packedGroup 6 0x7aa460c67f27a1226e3438b448d1f187433644eb853651d221ac85910b6454c3b4921710c21f9459441eba55a07aa1ddc85910b6454c3b4921708690b3643087e5166907ae06c853b03d60d2416684eb0776142c29b857689d7511c5348ac30c3a127431d850b10b2217c42e87f110fe1e743bd866d14aa075c19583d306c608cc11a81ed09d649ac36f8a8b0292051c4a943d383ae0e8c17883d3050513ae265836303da49ac355813109de13ac37c816302ce42347fc90330bca047c502466d853619b2166c53b01b20b341dd850b0aee153c44d88c0877714ec54b849d003d07ae06c83a30a760d241dd81eb0d1e142c2e294630a9e216c42e87690ef61f9421a8b290a8a1d5c3de83310e9a2b2435593648d1f14dc34741eb8a760df4a2389c10a16153c42d885d0ed21dec3f289d305560c940f586cb02de4dec0248149274107ae19282ab288e0df4119823503d6167c06e8149028e1b7c4a9c953004907ae19282ab0a160e8c56a85e7261e1bec355867f23ba23c463a8d7303c6051c0f549c190e62db21ddc0d9074614ec1bd822d059a0eec285854f10ba1dec46089cf00c225b66468cef0c2e189c013896d154e03dc072825a91830e8c2a2875711821d3432086ab0da627021ddc53b077604dc24c8d76877714dc60942cd845a0dec1d1853b1326035c0728585248e478415881bb03ca0a0c31782cd0775274e43087e5166d273e42c885b22a61da490b88611781273614882270736112c31c93ca934b01f46e3442990b2216c8a98769242e10a2347cc130d1e2db24c2c7e5015e34024acc50917fd1a3e34792168eb714f429b8ab6840b313c3ab82cb1809036610280d912b226145d484990eb62e9ca2b885922a6511c90b8b82930b24cc29284990c72282a4acc0d9255a08148478ba70932239ea2b93eb10b1230e5ba886114e521de0c48ab68f1b142c53345bba33218ea166c8590fe20b32196c3a1065a47241ab88228aef518c54c426f81de273c1378ebb04da3ad2229c0fd00ea03da214ca6d0fca2c721cec8c327522562102c0d9255a08144e6853b085212744d29421073a21dc284874084ab0b7c30b802704a906ee07b87ad04ca098c1188951037600da21aca990fca2d12214c205139a03642a48499095210a432491ff078e18d484c4429840a27342a484a901b2062424c86490a7610d488e8639085110d621a8507078110d624c837d0a76278c5d089d114f6322c1d08b7d078e35a435482ab0c2e189ca5f8d73004e049422943c1964e21cc53d4205893a036495689cd01b20f04102442993a229ec07693a916f908164ee850b06fa277429d84cb11ce192407c80fb01e608142a9885d0ef6274c174868101da18d431c8576840b0ff489490791dc63a4c7238429086a013488091310b760fa4102882b0f1a4dd2473c51322190f064e680d90782275a2bbc50b130a2b9c5be86310c66179c98786fb0d0619c42bb43c193ba142c0c483c701f20f0447349dd8a76154442c914b13ba141c9ea8bb491cf279c4f2853b13ba18e42a9885d0ef60df431a8a7b10e64ea45938b7d28861b2c15588b715ce179c98786fb0d5619fc9a788e7297e31d46b98109029207aa4f3c6490a2642724f2c55310b2452c29d89e3273627424f1c6a30aa5275e4e680d90c9214ec4eb850b13ba0f1c84c49dd8c72276e3438bb493af036428983c72125274e31c863513a3518c5c549cfa0b6405c1358ed6939b14dc06c49c18eae1eb46439464937f124c4df46bb87061aea010c5b10041170629e85c08f1300a43c44203878e080a49ec37512790b6616c8cbc8417011410546cb87421b2a362c36f24ed0c3e18791b6884f1b1421340dd874e037219ac3a7066926761b789678a16236245cc3711a8d22ce29e837111b11ffe03589ca824f0e0c0cd872e81b312643ff812701b24a34459853b1752121c21b8b7491670e442a8886510265124243801116f91ffe09380d9171e2e5c1a4c53b0d0d049e1a380d9139a14ec8478c248243259c05b40d981b20d240908289174d048606c8349024e0e4428589c90aa60dac1b7836d06e221645918b7514e6454c063848f29ba04845c14349868e049a06cc127072214ec2a8885922a6060c09889c101b214ec2a8885922a6049c2478391030604c4432881306921ffc36e83a9072251242a68b1b07724d3c14f832715891ffea2f8b1c8693036409383910a7615444328813289221648a9848f10ba1dec2a288b3195a1b741d483870c5e0e4429d855110ca204ca24885922a6060c09887f1089612141f284f709f613f425587ff0692483c4e4829f16f6267457248b38a8a2e245b786c90a16272414f837115b229b40d7816b018e22e407894dd06c60d7c3a888b31ce6020495342898ea60a241aa87de81b3049c14b853b01b12686117823108a91afe90b8bee89131e4405841ef814225a2093c9a1171e14ec2a8885922a6485c5bf8923172a1514656862f10be21fc42d88330fe2132c2258489090a037c0938b1f0c3a218c9b48663015a166c20185e303dd049e29d855110b21fc42a29153242e2dfc656862f089612141f28923172a142c36e885d0f3a15240c780c729ba045409381628aef15dc35f48b98d561b6436986f70f5a22e24d0c9d11246273c61189a12429049e098940e824305ac1d486dd0a8a) (q (ReplayFast.packedGroup 6 0xc9459f4313873e3c02145cb9701b230aa102d2ad031d06e653c80d9157504865da8c5501b30e6c78040ab928625fc8d18488813b0e4c1c68c06801f02ac06c8943040a03642a880ab0242027400781b916c20dbc12e41b9813a154409080ab040a0a2c68681b8851702742a8812101b20814055800f07220ed440491530d8a2792007c389074e05ac25785150d3a327c9048427024646cca0e862d12c218240f5828b03c60c4c00780b7079d09761c88a1d180d06f636883a702d60e0419483350556336444489450d7a00dc0a3825d1a2a06f401282df04660b62102c0d90156250c06c855102420274066820506da027405585510d7e23646868bde91b304dc3d746bf9a1a2ee2102c391076a20248a9914b273625720dcc36f06da2cba055c1210aa2081404e80d90a9202ac35f850b037223641b7836d090e2cba4aec48f180d06e61c4816b045a031c484826529ba18844f58545075613840dc893f077e1f144ae845523e2004c0a58999136a13e24f5c0c729ba1d94474880511eb12fc84f46bf980a1afc477836d045a031c5178bdd053e45d458648ef96be0dbc35fc6af180902ae0908551013a036406680ab0d7e0dbc477854512fe1b74317836f09320e4414e854d242220244d185250fe204c424284af11e923be62788d98722239a35fcb5f16c20e444c68499165e0db44e440ab8a9203642a88205019a0e24090816b013a1cd43b293ed276616bc3168235122a1b145af8b2f0a161264055412181b2027410281210aa223bc5f786bf0f661fdc6868bc5129e1aac46c48ef8da223664a18c2509324e6c31a8687115a31ac292877d0262121428a88ee870b179484a4121840a02741c28c23024227aca4c4121840a027461183851692142c2a880d90a9212642a9885910be048443f8c2512fe18fc611816b095e122471a861708aa183c336823305e22be21c2c551018e0e14102809d1846142c46c8bef026e0e5c6a68a2891b3033406c45c186e214f41c885c111b127ce3e2812e93e321845e249ed86de0dc453049eb90b221948a988130d7e15344f248e7893227223adc53d28c51546102928c89771d8425d4205a55a062424c88e7013a03643ad855110b2216c8a99217040a14dc6034205840a27b44f884d701da1da43ad875713d62d824f6c9ed13e3511c55b49ed91ba511c5ef49eb86ee27aa473c499013a062447349eb82ea279e08a86a9297d239e473822b1569279690b8b3c87a350741e849e38ed252324eec08b01f9275e1c98966938319a4317897e931b0e240b583ab0a8a1b744bf8ef50c7e08cc13d84b71216052405b828c896b12d4992497b83ae0bc4142823503da1b7c321431b83ae4f8c18d8131297625ea495c3c71df124561d3924892130e1411680c712a9241690e94dc91371d9c3c24489a766272c3b286950d4a09044bf41eb8252048c056c0e301ca009204ec63b013a245429d80d910b221948a98813242e127405681eb0722450c2a6933328921a4c244894311351226099813510b2454c90b849d10b620cc0b88385045a031c8be8617121245d448284889213263424441eb815a027442c9153242e452c0f580d912864e6c5fb40ad922a027442c9153242e1274432881310ba1dec42d883302e207ac29d80ad228615349998135026624245a1892b0a161b244d7c737091314ec06d886326d200d43b384888e6f185c32e87371395242642d885910ca204c42e879d106603642a48385045a031c078917d29ba04540238909037233c447449098c2e0e44a24853b093a4ccc8a9921725f61a4c5df850b131a14ec2a4886326d2036c01a89c0815b02740f5885922a6485c4848b3917ea245442f887f093a18743368af30a1626bc42e879d10b620cc29d854910c64da405080a7015a537408a848713830cec0b18169026a04cc03b87670f0a01fc1fe840509522594845490990b2454c90b81eb013a245406c822d01e2031ca6e8047070a45f4310895502d614ec3438bf70a8a0eac27081b9077e25744cb872525f647c400984c10cde46d428991c31331027631d809d0722245406c885910ca454c4099143030a512409880d7126224243688d351112517c3498ac69213036448a809d072221648a9818501ae24c48a18131074e05ac0f585490712242415586bd06d2254c3b286dd12fe09ec485490981b2245442c809d02420e448a9818501ae24c48a1813110ca204ca24853b12121b74a2f83a70d262b1c4cec1d724360bc204ec91503d6235404e49818536068c7cb48d5895e145446a409d813a18ea4a9d3b32366049a04ec49901b22164090885d0ef6217c43f87f107120e9c0b584af090e033422589370a8a1b744bf8e350c5e18fc3078455090a02741f2836912f6503a49bc5490eca30c449b8b5127664fb430e867f0b5e1bec33689bd0bc2179457f8c1d1007075ca1c40cd874e05ac1168993248e033407180e5100524261c894491212267459b4931874e05ac1c2822d018e26048f0895504b504861d391532296479c39483590466078c0cc812102f924560f5928c91130ca495945c186e21704a2244e1875615149ee863f09c21d343698641045a0e1c0dc87ad1112364a0dcc387075608b46468915004e510c30b80c322921ccc04981b90d2e090248ac3ab045a24c49919149018606e448a41eb8312) (ReplayFast.packedGroup 6 0x3c24c8160859b0e243ef41618a7614042a7885b106621743ce82cd027205840a7833b1ea20f3c08a94de82c314ec280854f10b2454ca1280d71e020d3c09c885d0f3a217c43f885b10660c0c4c88bcb1656112c06f80db0c3a3aac23084670cda12b401a80a115d21ddca6e81d71042045414281610c5e4ba433143038a7614042a7885d0f3a216c41983030c3a218c05084d6860714ec780834f0a02153c42c9153284a04e442e877b0f3a216c419892f169e112c06f80db1d560f3c0b384ab095a045408f84c729ba1ddc33f80a110421bec974884e859b14ec06c83cf163e045430e8eed29b9073e1fe9372814f06e40c4800f003e003c05881b903122d2c30e8121178e18ec42d87e90fae093457d885d0f3a217c43f8833093a0ba41c4853b137e4da44318b91006a028405381d729ba04540e7875324e60cbc9058731261a3f2a0e7c00f13c21524985816302d204cc09a876b0f0e1f2403f81cd07fa14842549010837315240c780b10242003c95681cf0a760b343ab87bd0372053c19e81f10a02153c42e879d10b2454c2a4813928c650941e781671ef6233c53e80df01b600ac290811907fa0e020dcc1cf0a7614042a7837d0eae0b3418e81b90f7a21648a9942501ae118c43c41b990be21fc29d81b908521a0452b8a4909221a3a166c75706fa14ec280854f10ba1dec42d8769086a1f9443092ad0d020b3423488c1158d073e3ab837d060618ec42d876923a21a040e792bd06f6298c54292e1149d0dee43985c5166102c605894d501624a3417dc12105171d5c90f40b18162003c17d828b0aee007e29d8491003d0a2e29d828b0a02153c42d876928c62edca098a8c85f702c417d83c10a7614042a7885922a60dec0908757284a035c9ce84638c7e190414743c1801e0624181c53b0c76216442d91530ed2485c38b42fb831202c429d800f05f614042a7885d0f3a140406c9463079e29b408e8b6e85f718ec42c9153242a0bea058c0b129aa4a3405883250f7a0482058c0b1019a02c4007830307820a2e29d85bb05150c0e0588121001e0f04116837b20f618ec42c885b0fe21da40e784910916118c46e830315d9118e1bd822d149e0c0e4c987570f7a446407780f30606252a058c00f016206242318577818e14ec280854f10ba1e7426bd4dd022a0f3a231cb910d4618ea1cec53b01c24cba058c121001e02c21c0c89b00fd02c629d8381073a134c058439d8a02153c42e879d01b20f3c5b8811d14dd02c629d85010a9e21743ce80d9079e135c248837b04721d5c34085010a7603641ce854f10ba1e7409c816710b2454ca12804d079e00ac780834f0ef6216c41987690896036c75584ad0ede1d9c3ca88170162218456b85e70df619fc23440b18056292405885e700fa118c38586fa89af2dec08e81b887030e0431d44d386f641ea1c0c53b10b2216c8a9876905160dec83d8491039e142c90a838085172a7c4308bc6839f22f455d41218242135c145853b001e073c2bb8a3b16ce0dbc3c58a1d1819073e09084d7051614ec007857709a628ec29d8b6706de0e444b381cf18a9134e007828b09ae14ec51d8be50722134a2bbc53b1476031c1c884d312d22f92269c4d32891152e3018b668a5306bc8e944d7851614ec00844d3902220dc31d44278d3e1a221e9c13902cd0d2611282f085cf0b9c34f8c648517003c0908349031230ac280853b093a152c42e879d10b620cc3eb8859107e454c1458f010272518ca12834d06862fdc06b893116a20e2430e83d3079e04540be80a1049e119c14d852915fe136c35592c687a704841a48189001e30ac29d838905161404a318bf7093a152c42c9153284a035c498885d0ef6217c43f816b0a921d9449b8953046a24521e7c5012329007e00f8bf08777075c35092c6849b0dcc14d81a3049a092c050835112090cb60f180810435093614d824c85f7485c5c241218a920bec0c7853b001e0484280854f10b2217c8a987f110fe0cb424e8f0101b250942bb838b14f6035c1be91d113262b0c534861d0cda2954340832b03ae0c6c1e9828507f608d474d857d0c5a1cca196c53b024214042a7832d079e273c1dd8061078e487a1e7c53b0242140406c89d0866b0f1c7ac432d8a760484280854f10b61da419a837d07820cb44e943c18a7614042a7885922a6524c4c943358a76048419a80d907810cd629d81210a02153c42d876910c20dec18e8b7d065b3c04192834302ea04543549392863b14ec06c41218a762af431d887310b2216c5b391530ed2485c4308c0d17ca0e8426b8325055647445d781210736142c6408131297a0c742ed86e10afa1a5c42b8b150bf248f217dc00f0a92063c17d853b0a02153c42d88590fe2452c24e84d285f714ec196849d0c7623348fb885914ea1aac8a9914b07460bec6b592170e52479c53181311526075c1ac88f11256293c54292bd25c10cb629d832d084e142c24e863b119a21cc42c9153079e0bec90b8b3e865b19f431d885910b624ac77c8c950ed20cb419a467d8a76127431d88cd10b2216c8a9876923ee35ac430867c8aa3022c3368a5489a71c8422586352306121426987fc884f14ec2a7885922960e7ca3193f927aa2a4c06b862f093a23344398b8524c22cfa1e7d2ad17590e065bb93a914e90cd629d88610fca50f45b28b312806))) (q (ReplayFast.packedGroup 6 0x2d8c39c8d6b27aa187435581310c5e09347f68b1089130e9c4ce41518aee176c4bf862f0dba0e441b683b5101e21fc33e848902a218ca33ec391076a20248a983a70a42075c4d181850262035c31dd301064512261d7839106da0ed4407887f0aee18cc30b84888c67124c334463187124edc4de45db87220db41da880f10fe202c3f487d71012454ca718ab916c6124c30e829d030a19a412680d70c5e4fc4588457786da0e442bb83b50b7720248a5860b1b022eca1adc35b18a515de1c8853b164a1874249829d28be538c4078bab10fe270229dc36d0c1514a68478ac084b70d8c157825a8a430a7c14e8ad089af141c5c944d382a2299414e889c898f038c012443994ee10e453244b58a0e2ec2256c22d07560e1c4c980eb01ca15bc8be895523c21eb412081e529ad0f4625783d0893b02bc248c5071649123e31986310005122e24d84678bca198a231c32705bd118631b844b092611821a9c38306a511860708f7e8873124c4e643bb87760fca21ad16f058d02be29f861d015e1f9441a84e486bb0d7425a442984021d42213c56321290fd61c386270b561cca1a7c34f220d0f6685e9103083638a21e0c341122a0cfa1ddc9d906850e7632c90a8870308b41d388f686f74ed49278438869f260c86043438baa4a4c1424313888e173c21f42f98012039a13fc75927c9048609c80228163134c090402381622182007c011013a0be41028023003e003c18985011a5204e413f834312d2031c17d88ee8687140417d8c2284ff2fbc64288eb06de045413f8b3c8627300460f838d143a0dbc4b480c716b50c0e291916285f34a34102c09d0516004204ec0230022007c007814f013a0e240c482f90ea6081428081391ef61b3c7ad42f9803e008c00782050a0204e417c8bb917ba0bee18e852328c50be6a718bef2992308a102cc0117b20f6460f416786da268a04ec023001e007c2a48205013a140417c81671d862a442e28c0485f32ee43ad8a8282cf047454894c9156902765588bd90b8a311a011c09d0256008a04ec01100460e243ef800f003e004401182f905f614040b3809d0031059e007801f0022008c17c82fb0a02059c105d15310b200620b3d42d26aa0f8204ec00f003e004401182f905f621648a9942d178a04e442e877b0f3a140404e83cf02ce045403b94dd018e03e41058b490932000415e81a30df62be42f0883085f70e2460f8bd907220db43ef88e7188d0be60c4802284bb126436440238a92008c0c7801101b31d5c07640238022007c007802315622a0c28094e3153a1d5c1be92ad08d22ad433f84990aa621743bd86810df6179c5264023803e003c29e80d904ba31bc42c885b22a61da4430802284bb170460f40d98a7a00441d4801f001e1d5c1be825d18de216442d91530ed20364a1288c301ae1604298846927b21a543528993129246cc4c5425d8a7a26a45ec409da85a308a011d42d17890046008801f001e31242808023184a0be404e88b3156e0974a71836f17be53545b042f98022007c0078c4900463094a7185c117be04ac55b4023801e007c0088c490046301c09d8501180e003c62489790a460c749568c4e8047003c00f8011189221dc29e84711e02216c1a1876910c205d44f38bde8023008c008801f001e1f3460f8c010726170450e8a2f0c962ac41b5836f06da0a7c5d18b5b17b22c24063852880231f3400f80230022003c60f82f9003e003c17d812b17b10bee1c98389003e003c8f2836d1012202c1ad915322961f5c3f48ba3030a033406b8b5b07764824584861704990be60078023003e307c1c980110a92311c3b2850b27da19fc3258ba3019a2d6c4e3836f28be351c40686551b6d004600882f90046007c28082fb084e045409c839f14510bee189853d153a538c54142f98046007c00785490eca487c17c853d153a2ad47018a8285f331bc17d919905f10046011801f001e307c3dc801083df1aa46bd4023803e003c01181ef003e4ab418141ef980217ac9568c468047062400f8023062614f495681ee8047007c00787b91562008c8e88c46863b0e5c35883f486071efc6838c0485f70bec2808c6f29622194356881323ca2f7217dcbd9188e0db44eb42f993e22a720f7cd071569008e1cf850b2806171417c8c811802008c5ec416186da0ec2090c37d241649cc34d92dd27b102c608e8d18803f048405882cd0162007c090853b001e28ec0b041b9864e33320b0c53b02c207bc285854f10ca204c1dc829d0a76142c2a7886510260ee442e877b10b620cc0b8894109220e4498e8c8101be06e20f7c53b16ca0dbc248829d215505861c4816b0472031c31d94dd10b22174432811522a61e7440981610a1605a40b1804f03de033448f839118fa51242478bba83df18ec24e86c9052e142c42e877b10b620cc0b8853b12ea4ccc0dcc133135d0586247877f019a302a058c01f075e4a32053c8211125007e0b080a703de007c05882fb024234a429d800f2616153c42c91530606187442d883303710c0e4508b3885f7029c0f7812b855604ac4b48c83064e1aea00fc00f02c2048405381ef1a524c2c0b58383016214ec5a58c29003e153c1d482ab093a187442c885f22a621fc3368afb064e0e745c886bd0dce254a0f7c161251906e60f7886282c30bec053c121016206e40c480a7059a) (q (ReplayFast.packedGroup 6 0x7ac6a8434982720dcc1f08a290f6204543eb87e929ba093405080eb15fa0d241274527833614860c484d789ae308227dc38d06de0ec4180880a85630ac4296861f0c4a1a54120836489a7128c4ee449d8d52338a096c0eb01e626e4354812d25111246607830117cd10de11a918a86b7140c2828c3e8603047415281748127024c78542bb92ee2e92158c8ff0a5a1464352864106c909ee13d861f0c4a249c1df8697107509eea0d88ff06021a9c320846a847f1a9426041758fd21da40ba8173057e0b0c2938249047e0aea139c8c70c2a08020cfc1d70912231c142419b92ee29da0cbc97715c506161d5875321ae06141398357032e090430a8036832f1d4c34891fa830b160c320819e82fb4bcc5de4161981e2284628415f92ee2eaa060c61f0c4a0802049c0c101262dac46c8b410d1e4e6c31a88b11a8e204c1b683b916660b6c29040938182024c5ae83910192057c2bb9153101251244b48b3282bf03041c4809316ba1c4408a815f16c60e440b583a912fe1b740b08b2503362ccc1b689a3026208dc33e827a82c30a5c07083c882bf0e441f0915310121e5c5b487d31a522c94599829702c1030604980c102be0e44a2f880922a60dbc15883890722517c40587e90fae20248a98711022a03241b783af02fa06140c180d7026204d40998977086e02f40cb8765037a1b442488d35051a1b1458c428d849a068c1ad4197822a0a740b893b327da185c33f819709220aac14682d7274112461b7927717d1065e3f4836f0b860b1c9d58197034a023c3b38791016510de1b79277176505f61c8945f1012454c1f0836f24ee314a0afc0c101261b1462640c18712057c388811501820e4414e836f02fa1f4c3a98d2927da05fc33f85c3054a0bfe4bb8b8682fb057c1b7829d01820bfc1c883b11012454c248817d03370eac2a2843703361d420bec0c102be0e241b7829d05fe0e441d783b11012454c24883ab10160cec318862d093a11ac320863f00d61ccc30b817c893b03243128d3c89230dbc90b85ba85ff0e44344415f81820e4414e836f0126300c6ac83b081830e243ef838909221c44060815f05661b744bf83a905fd0ace4bf82b3289a090217fc16b06d208dc1198149033109ee15182b30b86090433f86250e6508de1b4827b0645057e0608487018215141c4849101921c441d4816b02e2024c11b836902fe057c0f4c977176105fe4bb8b7882bf0a8c2a6880d0f3a202c3f4880922a61b741c88115053a0dbc0f485c3057e04c417f81a302fe058c0af850d0de21e24738423782d608dc8ea41e992fe1b742a284af282e07a427d40c1872212442a680c11012454c1f0812b07121534404915307220ebc3188be1093a06140c180d7026212244a68b10893b231c30a944d040103061c8836f0a9a20248a983e1018112461b7817101260ebc1c88977174a134c2a68809190a454c62286dd131a2f6c31881850306035c0988489129a2c2a0cdc6410c7e0c040cd86251076249a21bc3890da61b6446389270c2a1894180435b91960b1a049cf0b06b61a6c5b5809311b22d02049c35b0d362dac049864b164a0ca421b8b3286530aac34f832905b635ea1adc49d06b60a7430e836f113a467c50e8c1086b70d6c24e84908b8745c40b0435b86b612741c88389053a1874049945f10161f5c2ed82ab0d3e0ca40de82df034235fc11385c28bb712741c8945f10161fa43eb880922a6024c1ad86d1053a18741b781830262176c69a86a1049a22745f446a1913a2c622edc60b0b8722745d9435b893a0e441c4816b053a18741b7809328be202440591530fae0d6c155869f0652343c16f83a7034235fc1138bb30b862eaa1adc49d0722517c40587e90fae20248a5915302e20dbc1f0835b18a62f846b080d70bb512761d7869b031d10e624e84388d370b34049468993f60f840a844d38ea634ac491927325da2a1ca718ab88923221c26940938922024c1c8868916d22d042bb8b33143a1ecc1a28cab0fee34842438b628d130dbc443862d0d120e4450e8a948d130dbc642839128be20248a9848702a118b61c88a1d177916ee3058b8689231a2404984910b762dac5998d8105b622c4290889e8b770ebc22b868909221d941c8888728be20248a981850b76134e2698ac08b77035c1d393b327da16bc911862c89230e44248836f0b76517a347cb250c962daa1adc35b17551a261d480930722115c344868f12fe1b74317869b16d22ccc249898d01ba29942908ad1112e179c62d469b92fe18bc30e829d28be203c43f86328d1f1a3c5998b63190a04ac655468f87220dbc30e945f1012203c8a9887f07c22f846288493134619b40988b1103ae06e2344c39109220dbc30e829d28be3214407887f018225fc31786328183182c5d5409387220db404980c1076a20248a985770563485c93b8c108183024c1b68391076a20248a980c1056215de90b8b408563538c1c8836d076a20248a981510756202c1d7861d053a05f615b833b206e4a6c693903b004e1c9c0c782bb0c6208947c7893f047e025c72f4151a42e3022060c39106da0ed44049153012614ec90b8b8681270e444698577074e0db41d78457072205443b283b510161fa4785816b07124ecc9f68695236619fc2d7806b1316258430482a305620b0c08a817d0182024a2edcc531572) (ReplayFast.packedGroup 6 0xaac192816103ea208c3eb887b02fa0a445d881490d5235a467186170c6a2e740bfc49708cd05f61be819b06ee1aa46b48617004e343a0b0c37d07ae0b9a05bc005033d02c6053837d000a05f405b91d101623f4c0b08be715de0a6c0bf93d30e6246a4374417f87422a1c8e88be71fa62bbc14d817f17b6341c5f085e706ee0e7c31a93290c8a22a424684970ed21c3c5e9417f86ee18743f289850f4608948f34161a3a202c47e983a106fa05fc95e81970e62187c312828f03ca4b840b086df0c6a454463580d7026225241914197a5c22c2c0578a5082ff47440588fd306fa05fc9dc83c709d63be43d1837302c2294408e8173014218d4635813112e6065c12182471f5a46f47d541979a7a40e430f864282ff3f4c1be93b9078e3be43d184eb16161f9452840b186fa2b045f480b10e621a049e092e1163102c65f491d118ae02bc62680b118a60f1c1be944d17d205fc58c81c109d505fe25781d712f603cc07580ef0436071c23d8047253902de00280a7033e0df405b872f0d0236fc0bf86490c6a065c0d18fe2816f02dc053817d000a067c1cf837d078e51340bf819b0c920dcc08e86350e7640e4454876902e6090c7d681c7008e3c3a05bc17d016d067e4bb8bb282fb06240534161962e341c58841499756341c5d840a7800a024c61780a70291049e46c8c2e81b330bc2f58c2c814f029c002818f05560e0c0498c2f02d603641d386bd02c2309c0de876527da254c09387110dbe079416b91dc82c3341c1948c2c81b3024c06c40a78126001461780a7029323645f940bd848605ca053c093000a30bc05380bd031d03664bb8b92817b024c5e48c2f017a1b4406c412b83ae0cbc96380ef043503664bb8b930c6a0e241b9939b18d622a409887d70fd234d457e824d051a187408a8711184102f61c48093179230bc3b293b30c2e25dc9cd863522a22e4c4548c6b01ae1f5c3f48131049a2bf40eb8489077a0a12053c7cd184d00160498005014e0a2c5a640a7800a0a2c05340b788720aea053c0a7000a024c5f98397026e25dc5c980bd1842061413d8c2d016e309a05ec093017a02bc55040bd81262fcc6948c2d017a121c61340bd826e0e5c05bc50525160c7408a84ab2995029e00280d9000a04ac0c740058126029c0028b4d166606242348a650cfe02dc5a0819f242d02de0c48a65023a0dd4234867f0eae0df43408ad1016e0ac459240b7a42a0a5467a87b106a24992002c0a70126001405b8bc9177a14dc234817f17c205f433f81850f662f9c3bd82b4816f02f4234867f0eae4f6430b8537074a06240a480b7030a05440588c0f033e05820a8c1511812067e3d8815f8fd224f205bc15f016e0f5c05881e882932a5455c819b09fe1ac40c28abe817b2fcc0c782a506e60e24388811512ee2e4c90b84ff1d8606143d88c2d0fd21bc41614005814e024c0028bc90eae0ac40bf4005814e0014a4584690cfe1d5c9ec861706fa1a0429b82b1016f04741b9815f032e0a6c0d182c70fce1fb48a987d907c20d3412540b1823a0dcc09c85052516008c0b1834b0a461e643cd879f22a620fc3b487e910fe509426d84d902e60afc161847f0906090c12486ef0ccd00160028189016d001604980a7154205ac1c486310e2225dc5c98185185a02c44bf863f0c8200140cf8115026205240b1879922a6060406b80bd0331001628680051831067e36e897f07520acc11b40b1830a30b41c48711022a03241b98c27027214140b187990f36454c3eb87e9284a0a3406b8afd033e075c75880fd050a087c25186411359029e04980a7169a2d7459981890eae299429f88610f46454c90b8b41288e02c45b18b69025304e4083c5050045029e0538129020e04741bb80af18060e5c15292170f621da43f483010e2a05ca083c107025302bc5ed41078752024c083837d0eae02c434092bd015e312c585918f138a330a083c0af1841029e0498107014e04a45508ab3152a1d5c21c84ff0d56077431f93d925ca11a2094c093014e06245f98137184218c40838129034a30b43a9894325da4ecc9f6814f28a646cc3808f5a834b0eac5f982a5026e0e5c30e86ed29920cec6138545034a0a6c57e8493242e13fc3da87b30d5621fc3fb875105ea18bc0e486630bc208720d2d4c9184e15141d58493242e13fc3da86ab10fe240a094c0930a41029e04980a7020f4bfc5e440a78126149c0538aa1016f0df43ab8681257a4b8452840a78126062431880a7185a1d4c9769272814f0624610861d014e309c4bf862f092602dc24586630cda30642f0880315f902de0b5854512fe18fc25b862f0312308430e838910f621f43f887d70fd20f341268afd033e0bc40a48233016e009409494dc814f062461089e902721414127829b15fa08ec1a5810702c6029c3cd410783ae0454a6e80eb01ea0bc4142821f046a190498687fe814f20cc3f484930a0a04e430e837302c60b0c15f87990d06090c0d29153107e139423294250a46037c06d810709b21ddc1f380a68477124c09c861d06e60f8451487b1022a20cca6e94df01420004272823b057245aa127c505027218740c4837306920d34296879b0f62210443e8163284a0454a6e80a1049e1f6c403863309ca120c29184d88a5b18740c483730fae1fa4126824f15fa02840eb94dd022a058c3cf887f0c66))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1c6078c1115ee18dc14a82a6820f0cc409382ad020d049e19888b7035e215c97586970d4e08c401b80f519ba4e52083cd690d5222dc42b80f7055e02043d681e1272903c600180170556031c19283a1070e1aa412a8d6881b314a453b40c7831e005ca6a8002802f005c95680170006031c1c380f101b22ef45f385eb17d21d5c2708be10d62051415185810a62247a06cc0d901e2005c06383a3000608b40c48107024e04ec152895b189614fc7ea8ddc824f005c06383a3000608b40c48c57189a3044049853f054a049c629413b980614fc8f38ddc820f2a5409d8ac081b303c40638003002e06243ab84e118d205240838c4b181e03646284107823a041ca6484ff1d861bc40a841079806041c6044149957e2a54a648ab881e3005c06383a3000608b41c38993095a03942c2838123c206ec0f280f1196a2fa2078c003002e062406384ad074608b44c980e50b0a491c1518387070203dc12f81a101e247840dd81e5196903c65608c4d0a7e3672063c017255a031a06cc53f072e5182063c0c701b203c45de80a917d103c60638017031205cc0788161033e256c0a48c0282e7031c06c801703122ecc5608c4d182233e429f8ac110c204dc44640f182762a5206cc017031214dc06c40c781e2031c5bc8be9073605ca0a4c53f237e4f5a063c0f1018e31348478ba4818f005c0c480f1018e14fc0a480f10349052643087a32296471c9ea4129801204ba093c8610f4e1fac08e837500060e1c6ce82c3034219fc12f80c313e64682078c0170312511c06cc0c70336047406c8c4b174a34e462240d98a7e12d4094817e818f2acc2838a76802f05d400b8bc9031e000c0668bf3018e200409340c7800603345f982a5026e08b407881a1018e537408a8c2d01b20eac7ea87990fce058c16286f109fd005e0c78175002e000c40080c729ba08b4078804712120714066838722fa05240c388d917d1061e00180c7045a03c40d094dd022a0db415282bf0fd23a420a4c801072208b45de8c1106da061c1da94e303b6202460487ad23ce1b0c1ae4017800605d411680f1034203341c880c729ba045419d81c1002e23a433f81970291005e00180c729ba08b4078804712120714066816b070e19bc1d5891f002e1f1433c81eb235e0a043a181c904120c3c07e84a9136a04dc4af8f5925b62f9a0e0c16b070e2ef41b683b5032e202c33f87e911d20afc151891e82eb05d426b41bd8a72265c309417582ea066e5ed850716f105d60c7819b02ea000c06394dd022a0db4565944910161fa42dd88b50cfe4fb43a9860b176648645c3419b831e000c0ba80c729ba04541b68acb28922024405880d0fe61fa43ce85bb033604dc45a894f096a1bc40b1419786da10d41da4175832e06f46108175172506f631a864b1a8e0db45bc4197832e000c1c387df034b2ecc2838c4c832f135c0cb819f896a312a0cbc1970722066c2838a7711a62de20cbc003018e537408a879702fe05ac1c881970a8a0b2c4bf86dd095e505c32385d5133213c409884fd1451066e5ed853b1749065e5f4853b176505fe5d585071889041e29f810682eb0e7c230417388c22f6a09dc95b157d024e09d809282bf0dcc3f493c70ee105265f385eb17d1008e08e802302c502f658c8c571822179c64e40b7a3663f72058c32f0659029e28f88aa800b0a6c0d185e70009024e08e850518f21ac4011c02306061e62002d035089a3e3a001c093000a000c5a692ad01622dac0498b4d1a660aac1928149014d02c65b58093169a2ccc05883a3016e47441eb818916822b442b58a64816f024c5a680b107462ccc1be8b6b16d2341c6998b631fa62b442f380b716ba062431a93b914ca31ac9ea8375023a04c445488af0ed21edc0b98d610142035ca2684af017a1cc4397861f129201ac36f8d04817b0f1c4b985f91a8a428410183cb230e190c07d84e926fa505a05bcb33073e02dc532853f19f6218205bc09303122d32058cb6b014f423c5924003814e000c05b83a301621d8451640b1800600140589281017a057c60792170f6e22bc994415f9a0e17ac6048635273622b443f86a91ad2338c30b817f17f902f60538003000a02c49408c1118ae04dc354921f017a12bc6718c410a1a48d451440bd8dca053c6818334816f029c95680b1016e0bfc054d2170f6e22bc2f593d71761000e05880a7000a065c956815f0336496c0c4928106e6000c6078abf242e366408e87b10ed202f4248400386e606241d1826925020df468385eb18122a544e1811d0c6a4ca48a88c6b115222b406f80db02661da43f4886102e61494054944d0ed61ddc3e4800302ea0cf40f881cd078e1cc439790791fe61a54103400390fe270c1b98243047a091c16386070cfe000c67185e324562ff20bac37304d2349481c8175230e0a8c4c585b50bae07547f3419b82be0e8c0c4925b06e6066c4ad82ef157e09e4625419b980602bc54a415f98222fa40c48ac102be4ab462b415f823a485c27f8ec30f621bc40af41978162029c05b92ad12ee05820bec11d1e1d05865c38b7912b62ec20a4cfd303dd02c605380b102c20522076c0ed064a0aac1be86a91ad252fc6b98ef702123504263828482c30c9407682ab06fa1aa46b481ef297e35cc30b80dd024a009c3658233004a3bdc6a04149814e02c405b81890742) (q (ReplayFast.packedGroup 6 0x47542358927118e1a544e58ce31d5211b424c89bb06760e145f64235801e04ec5f8849903c6154c0988d74813b048c08a8389289a033c0b5813b013a151425791d5089e11441df8025125a12fc4e593ed22c208d44bf86cd1d520f544cc409d813a2e4211dc3cf0f3a217424c907084270db400780c907121c4408a850b0722084c4e4891d01ae12349b34235847608d211bc3ab0dba08dc4bf424fa93e114412741e384e6078c0a2d1810cca0512127d40d0a2609d404488db0331087e4db821e82934a3409dc00f1b1a003c0a4818900c21d5c2c081850a8a09541278a89150a04ec1588a7c849f05240078757030a16042a2825500c214f41278be30a16518c1588bba849f14f40a4800f06fa1d5c0c2873104aa11a430f80610a0211c442e877b049e518c1588bbe84ab003c234867f0eae0df439886170b0215140a481850312041c12a8abb14c6142c24c855310b2216c8a987d70fd2485c1608a930d02293a12ac00f02920614083875706fa1cc430f84690312140400c885910ba454c3bd824f242e0ac454b424f8cfe1d5c37b86ab28a6190403542058a1619b42f3861b261e1bec338868c82a30a6c9e885e7091e19aa0a4c7570292026400781270b020a842a2815112ee2cc20a4c2050eae16042a282a1049e06240a492ad03120814234867f0eae0df439886170542093c280815114f2126452b813b0aa629b442d86810fae1fa41608a48849f4ab44db94130b021e8c2a291530b8a1dfa126c50b0139041e0839412849714041e94149829229d2124c0ef114508f64bb8b2a847725dc59c42359d862dfa119c0cb0c560e1c8be422f990a1e5c1b588be843f538c551421d92662e5a109c391266108262928a0a837f4d840df420786da4eea068c4fd01a105860618160824f0adc093420383e22622100c5fd000107d60fa8e65048e39720facfd9277a41920d9c1b30a9d07b61c493b30c3e0a3a0f4c4171c4507863d18769284e454c8a5886883bb485453c41db8262268a0ecc09d1729050e06f814304a107063438bcc83730a7414f8ac6828b0ea419140d38346034a096cf4520aa133c82541259eee442c26790e681db4ab453740dda12e0914818407589ce0fdc22140618a920adc0938075001e05141bf822d074601840659443059d01d60078075243d02ce3e580b2817703942b740758a920adc09384df031e01d415583c7074607bc0eb80dd01da06e204fc23301c6114405d809e80eb152426f818f056e049c1bc83a3078e04940a7828b1e5e35a4354812d0c2e07bc6b982e105be009c16c8233004a03940b38074824b0adc093854909be063c1bc83a3078e09ec6b486a90c2e187c013812d03de35cc1708369024a08cc01280e5010207648a6412d9ad2185c013944d06c6096c07180e5025906ee8a0864280eb02040ec80748367368c42d41a5a76a0dec927898723e9067e8868f79099e43a20cdc0f513dd065e66789ab0b7a41ba0c3c2850502172c4b0417fa0c2355c75e417d9eda135486e41759f460a120b9c5ef0be600da0b3d2d7050a0a048c391850baa25820b0c22d06fe288a093c12701320546280809c828b53540c74127824e237c007401f88ae007a093c099024e05140a8815f8a7a24ca0a8c189029325dc5314145824e026429b809d210a12ec24e93d7284104fe2858aba813b082c90a4099827e4ab404c8b7b028a2ddc04c813b16de341c5be850b013a04fc1be87571b1a11a49ec8b1b0c2e16bc30f849906ca18bc340874705362b5a0a2c099027e14dc5be8189045629aa09fc099027e2dc404e814516fa026436291df1635051604c85c1059a29aa09fc09916e217045358b7b0712142c04e85490e2204544758a3316ee04c409b8b6f09321b2414e8b1b054245843b285450dba12bc25f84f48133026425d81268133049c0c4809914f214f414589da81330a2c10288df0a1606243548d690c2e187c09f83a105560c94a5f81ef022a009c365809904ae134c0a2853d0a9e216442d88230ed2507c593414594f629c4411849f19ad04fe285813f0a7a518c3438b8a827f29b42f58a7a827704e428582fa824f003c26f928c820f14f44f140f187220bf206cc2a50e42485c0af87b081a700049e0847a818f031c068c0d112720f62068c413083e108470840c7a87e389a05fc071029902a600582f88113021c0418024802f419c88f8661220d000e00180170c5635a4001801701120a841e38003002e02241c380cb0c5645f46c691c70c92062405f80a902fa0362054c003070e022400b80cb0c5645f46c691c70c925174a33818922c212f49c080470e3612fc93784a301f611e44b2852f09e602a484e40bf96f2423c5f440bda13a3c3c0ae8e0681530d6c09f8c508113000c00b82a122c233fc001801705421d4c0018017019618ac0448ca3015102260018017011202a6069818e8113000c00b862b0196458416e835f046208bc044833b00d6063ca6e81990102078423c82210a5e3312044c003002e032c315826303660b74117823106be0d8c068838722c245f4100806b03be07b41918213042a04c404484d3017e03f41e2848d0bbe18bc23c844914162de40b38b92802f005c0018387018e02a41168061074625b2054c017243e000c06380f1002e041c3b0875718b2049c0548bb316320a541e380bc824f) (ReplayFast.packedGroup 6 0x8cc52c809d0d8a2a2a00fc09d0a1214042858bd717ca1b8c5f54019803e4ab4083801f001e0264119801900220134280878d027e142c2848aad273618d4a068ce3115231ac08a867f0fd204dc9e78a971fa6294a026c09d133d012e9d88808803320e400c89b10022027454c820b242d006641c8018803f0044946401993620274008800f013208cc5348373003e2a941be92ad1586006455e84990aa6216c42e87e90f3a1dec025816302d204c403b804d0656075c2cf89730ae60a8c059404d94d229549dc807d1302144c557404b895e027408a940d155e179427186fa8033006442e877b0f3a217c43f885922a6132c04e8011003e2a949568ac3001e02641198a6911e60e9c1748269284a0f3c12580d7009a047c08c81670932036c3bb876b02a21e1c3e48a5500fe073419581d707ce3fd200fc09d00220264007823314d20dcc24c89008023027400880610156007c28085090132029c02582330d8a2cc40918b2c80972f940918bd6803f033404c80610156029c362809d00220324a6e81150466007c02589171651012e1198393013e0324a6e8199071218c40c4809d0a92012c3b292090162185c0dc85d8819b026404e8011019253740f58233014e06240558061003e152459b829d0a9a28bc4048bc122a6012c8a1942d0eca04c406c8be4814f06240558061013a004405385010a122f1c0918bc2814f01840c480ab013a004404c8bcd0192033434e80a71786127c41640cd813a00440c4801f0a921d9402580ce815702ac1b694451012452c6c080ab06da5114408883707224cc406b89a302621abca71809d0022026406480cd01a6048c06c89590031036628a8123074e1b4495592930c75034e04e80110932154c27e8509187a1a7445540cd813a0044055836d288a204441b94e3019a048ca108018819b0274a4c8c548157062405540b3a81a49d467140ab8166034c04e8011019202ac0308099071208cca6e8115019a048c06792090c2e1264055839f01da14245f68b4701b21762076c82d0155033e04e8011019253742a48765067603b447a93ec819b02740088bf107323b0c35a85090d3a029c60b40b381a602ac04e801100c2026405980cd0192027c1c48631019e5134a6e869d2412066430b861f01620674754803702560e7c093412b8a2a1b341f892aa824f2d2c57d829b0bb102ce00f809d002202642a4876501da012e064809f05d205c413481ed27da4ecca6e85b503ca19fc25f81eb0332012c05940ed813a004428585092616048c60d40b3a1a23a344ea8edd011e00d405981d481a704d4055c499013a0044055818901922fdca6e81151d8609542848c2b02463072055c0d300c2027400880990312032461594dd046604545a8863101da30c436880ab02562bfa055cb5103460a6c05584a301f6269460e40ed86e6027404c83a70a921bb428594570eca216c42e93ed0fd21e743bd867f02c61bdc161863d02621aac151884515fd034e04e80110192537408a8254815707c40694099824e02ac04c80ed0a7a0784a0940ed827602ac093809909324e6c45788b1106e204ca2b885301d904ee05581270132003c09a813b024605141b688531022351c41b809d092a1d020a2c00f031204d409d8123171a1264284882c8277062404c809d17220db43c18d46826b126448640ed81da29e2093c0ab013a0264093810714f5049e055809d0132003c0c48b9729c6214c5d78811106e048c24c94a7174102ae0af908f01560274007824d1586477c4bb8a688157423c0c483470155048e06484a3049d02ae04e8639043a1264104409d80c2048c09380ab001e0614119809d02760a7424c81348277170452c4135a5aa04d2055c123001e08cc0c28127013a04ec2a48391028a2cd414e854d145e1264404880f177e454c43f83e101562f8a0a2c12704ba049c1c8800f07121c4408a81230466027414e81b9045e142c5148b31026204dc59481d70dba07aca268144826b1b2454441278276048c2a48127031d037e09a80df0301049e09d809d001e12640c28bcb28ae21648a99217176e21743bd879d10be21fc285823316560324a6e8631022a049c5e3897f0c5e052414d8ae903ae05a439b807727d2198a0a4c13b093215240554127801e0324a6e811509320952091c123013a0d1c04c4123813a026409d8123001e049c7f2823c8247027404c813b024e09345e5409d82920b34007816b06da048c04e813b043e0764119823b053a0ee440588110ed220dca098abb0d5e268c2a28499152e04c42a986dd09fa4a420ecc3912892202440591530ed2504c0ee416b8246027409d81071545048e04e800f03b20db41c48711190a048ca26816b07221abc4d193310262035c11a84fd068e078c2a291d504264a420f1c4fd289a2eb49b68c0b013e078c2518089280108d60ec836d288a204441b800f07224cc41c48711022a24742a980770469076604e800f071251343888115019204ec24c81d9169e25dc5ca809f0332095c12a8c2884af151425789270da61a5449688c509fa3b0c5fa42558a0221241e741d9801e1c6c47d84a303b2142460d423b8b82299a109c44f077d02762a4813b031e084c04e4235801e123406488fc813b003c1c4813b0e22048c08a944d019e05ac28582b71d8608ec04e83ab013e07ac01282350a8a))) (q (ReplayFast.packedGroup 6 0xb2c1588c32830b000c3aa80b2828b000c064818b110e0062059c3910162000c05980c9053a347c40491530a820dbc28884af03061abc1e4813101b2035c27984f5074e4a4c0dc40c98162000c1d780c916b2062c116839100320e1c1198c37028a06145eb88f90142510c8ba8b070bfe0a7c0f183c120690616001818b072202c41198c3711a600620a2c0190162000c7d888d317ad0326001818b0756000c2a1801906e21d5429583530e9e1d3459685d30c7e0e4428c86af11a603640608b528163342c0648002814b341c60b405b814a306c058818b0032016c6858c42814b0634058405b81621d54058818d18360e4402d8c35016202945ab818b0a5600641d5853f173e0a5c435921f17a9029605880c900b602bc61a405b8162016c0c68c1a80b702c4252805b188602943aa82e4814b029400c8371028902960c580b080b7423c5cf82330d8a2d5a025cfb10ebe14749fa938900b62b6c059804b165a1b145e1404ba7ea2b6c3af869d0a3a006402d80b30096305c1cf94610a7e3054252946e809714743af93f500b62b6c0598393014a0dac02583b4828b321461d40b3987a051400c80b303223072059c18d016505160c580b281e315042b240a781e2029a091c14f066e018c197808c81e303c478d83ff1e2d03c620480f0823705147b78f5f08063d92078c4151e2503260c5801880b700646be80c92712129402d846f01b20e547d880f1052e13ec435853f16a503c65968c77179d016e02d80f1168e3f942838c1481e311bc06c805b1f622f0c1528395044e1fbc49e867f13be1cbc1ab835523f644dc36381770c223052064c05b003203245c68801030a2d1c0578c14819300647d88d7d08de03641b8838d094a03cc064880107561d8c13f809d06b24b1435582810392079c3fa87f90fee1da43db880d076203c41f08bd081e3047418c829d16a503261c68fb116e62e6429f860303c2219c590401980322abc07880c900b62a6c08d8aad053a0a5c52f880114e10066064811b155a3ec4540839f01e2076c54d812301b2192c14e944914e2006452f41238192046c5568fb11502076c57a8a9a81e3032409180c902362ab47d88a8106da03c456d8aa8823703240c68209155e046c54d83b30771046e064812304122abc2f580d9052e0a7414f8a710236297a104c0c900b62a6c3aa86ed07220824540836d2892538c4048aa90fe60b2c06c833b054a04dc4a78d4f0d5609c404e8a7084130324102c755243d076e0c680c88247063454d411ba40e292a06cc11b01b2062c5478123094a2fe428380af17022cec1c387628247046c06c8d7d02462fb406c818b151e0dc4642851117f5046e0918bed01b2062c547837102362ffa091c18d01b1046e0ed8c850246046c5fd41ed97da17ac60d41eb8cc244ba088c1110985079681f909b0cc2428a036c06d1d5d078e2f385e91886342c55641e1a32224f20eec343248107661119399043505160a2841508123d720e0c137027230020ddc57d0b1906e61408437050906ce836865520e9059681a8659214104060b28ceb03e6040203ec07d1a7906760c6800283330e9c31d4181a11a3d3c0ad8dfc82cb05947f941778c4a19320bad42d156105c62fc83130bfd05ae7aa86511ead059e7a88dff02b6424a0b1c62924d9057e719847f1b55054619f8a0f068105261d48428827704ec37e897d0d8105167b78f6707fe3d820a1d087212e116c737413f8c6a2ed209dc6fd0276105c1ff8e1e8277384420590b0826b0d9c46b412b8a860d7c1168231121e44da093c75f0149048e1c98c9a823f41cc32d906e82330464a3b8df082334d2c20d840f208103360668119031a297208cc11914ce048c534811f14b217ac52d864b14ae0b6c52383070d25048e53381270246298a093c391019a50b464287b3068a0dac3fb8d210daa296a091c0cd0eaa033416582e514b6129453085070d5e295c1b58762823304640918a628233538c08c8a5882472b6c066411f86da0e4406694e32892268c53188090262452c8c1811b8d5623b208ccfb10199045e7aa8f0d02ae3812083cdbb1ea6057477540eda37a06ea003ce131c560ffc7104003800e000a06fc0070a1d03660038bfc81a7001c60740d1800e3062067c00716b903360038a648193001c55540c7800e2ec2059c007188102c60038c3e815750b455e40a79e2a3c842018f188147130c21f84b3017d027e4b08286813b0eac89b40998b5a366a03ecd63048a091c72b40618b5a085c2fd404d9742141c61b401f8722362a00ccc951011004606380d100220f6420b90c88023108c9f0400f8ebe0eb2003c061000e08ac0084007809a006400f807d0022027400c8099001e08cc59b837706fa269c1d1853d04d2153ca3181b310b2216c42f885d1782045408d811722a61da443f877b23a205dc5f5944d281a028c5eb849f0bca037c3b580070f9222141028af1039a1a0419581d712f60c6c0798589202501f6008809d003202640078233166e0ddc4d383a30a7a2f9428084710272518c0d9885910b6217c42e82511782046c08b91530ed221fc3bd80d723a205dc5f580a30932050c0038885040a2bc419581d702ea0c6a026c0110a7a006404e85c1038100460088019009a29fc03e850b255a2a2203ec011013a006441c8a8a809b00640088099001e) (q (ReplayFast.packedGroup 6 0x6140c58093010230a43e68c3081272aec3e68ac2810306046848896802f001c04b803f002e1aa407a80850006156c04980ef030a51cc4b88089004a006492980810a1a17942ff8144812f005c35484c8802f001c07a80850006156c0498d7d030a062c1c38db5002e1324352872504c609940e2808112a1024ea218387003612cc0de40858006001c2b28541010a022c00c925307b5021600183870e62189ca368d7d000e03d40c68185227a487c1a081c504be08b4324806ba1360e7481f401f8c7204fa00bc0c3010a021c020833704be006492985ff045a029c08d864902b2078400b4007830a000c1c380971afa00441fa806b003e132417184c3071e51b4392800701d6068404940078006025c00f84c3099251b4392838f05c6038c07e80f7014a028c03880190232337c32f8006814b025c00f838f05c604340c2801107ea01ac04d820f03225144229409b820e263c0ac815b1b59024e0759383015a098c32482150179007e04b810d0006061400883f500d607c4071818b070e08e406080e5003e4e3c10781910032514430088a7013612cc25e8453014a02a42d2812f056e069c3e088850ad21a342868671012638ea04dc09709821aa40088003030a0fd4035801f271e062c1c3809b01fa06848e981b1025d026e38d8097098200441fa8003030a01ac00f810d032217dc2c180e528a200640d583870172115429c809b0ab61cc204dc09700220fd40c2806b003e04340c885f70b960394a28801902321804107938f0182038c11c87250135043634a892480d705c4008401f8006025c06080e500220fd40c2818b070e045c00f858b0b0617dc490940101860bda00fc011021a130434a806b02e6173c00f8018821b12c4086817303b1045e6b486a9035e215c31084c103b219ec08b40e58182038c04b801107ea000c2a082e50afe12bc06c918d11da1a547e8858902e606441f68585282e03940b58d710cbe196485240e59bd2196470340e3812e00441fa800301c6030407282e50afe23b434a8fd10b1206440b340e581c6030404b8011047215b40b3938f000203940738e0d02ca0ff4a28898282cb000400c8843087e4b5c2c840e782b607fc4b18f5e81cb004471390bb1eda013c0ff923f07fa1014a2890dc8183030438d8003070e15042bf84af01b21aa409a891904c903060018097030a062c1c39269066e053c038926f087e1aa415580c108c60592071c09700220fd4001818509920b8c261946d0e4a038c051801926ae489c08c834f19be194c00340e392ae06240ac815d1b81026e32c8e4721b644ec7f18f8304b240a2003c43f0032001c0ae90cb220a0ffc876409780060e1c04d80fd0ac21554398872f0c2e025c01384b8809717742e8804a8137026c07280e300061c6c0c285110a360eec02583f50bee160c22a85550b0a000c1c384b903b5026e00185110a362764001838703ce1614073809b0ac215540f141e780960fd4001851b030a17dc2c1871b070e004c22a80eb0ac21554a2181e389721cba0f0c1390f05076e2b0872e8363006c00a80e6822f05cc11140bd822e3bf432980bc8153030c05441a1836202a68e980a883230e1c10a81730c4232ba0c4cf1f1dde056c6d94185a712000a008c011088e00620c0c1391852342c62a4165803217fc00840d181a2059421340d18302034481841818cc2195c84c4145a192440c1ff90ea8277085c2ff412188ba324a06cc57f0e4a0b92068c655207103060d781b70bfe0c8402540b387ce0062058ce61016239641228e7c8163090c1238fc2814b02c40528e150816430a058d0e503d242d2052c3ff080a38ba049c40b082e42da02dc44519760062026c1431cd21164735404b888204ec00c401f8302059c203840b1c0100660268019003e067402d8c150a7e03440258c1d0eaa487c5e1809309fa14440908c168127007c0ce80d1009630743aa921f1786013400c805b182a14fc43087a322a6150c058921701b1016e00f819d01a2012c60e8895003e0674068804b183a22943aa8543009a006490f85110a3a2f0c60b805b0abe024c06c8599062a030436d8891282e1462025c0a50096016a052c01f033a029437681ec814b012c02d819d003e02940ce801f01a2150431a908f22a231ac5c680d702620e9c28884af11da463411f86df0dae4a4c4b082808163007c0ce80d1009a00642b284a501e6305428380af171a264c5a3404b803e067402580d081230474945404d8316007c0c480d0803f000c0c58091003202cc058804d003e2e62064c0d702fd0136001804d094a35f428884fd0eaa0a8405988eb16aa25dc5cd40b181220064001804d0eaa02cc08e80b105420324596897716e503260268205000502c6001804d0eaa487c5e7409180320dc4001804d0eaa02cc048888716420e4414b83b710161da418c811d243e2cb2048c38700060134295835f0eaa1cbc33f87310c42189c30b807901b2006429f85430122202c40787690fd221fc18c93c9022a028412f81a1040e02c414b904908b619a4830862f0abe03ec07987491dfa09dc1df8dce816301340018755070e1cbc0598b731f6206bc16a805b0bfe32e456e4091809a000c03c80d901220062026c0b101662e8414b8639009a1f843ee8b59044a0b72059c145030a02cc064836f190a064435780d88323) (ReplayFast.packedGroup 6 0x30c70c41af9c4a041c85c407180e2439471780bd218506ae5b38abd0f4a31220d3ce4521f602f486c4143803202f487641218002510401d8e0c80e301c485a80c31c2901c60838070809b050c090804c834b0dc41b780cc8347158488241a18342434488681071c7906860d090c701f238620d0c017003238ca09ac011225a04d20ccc093208a41540838df0825f25ac44b40a580b6158c09780a501c60394890418d9c6602f487441818cbe07aa052ce2521d243dc2af80a521e905f614d81a3005105c62cd803519a50496092817d09a213347b2413b9c3202a4712412f9c7a38fc0688e2481a73b5408d8ec6818f39d4741811b1d0101d686290e7017a38c2038ce23014e38ba027c04f28a2045c027809300ea4a4c9ab933700e21c2425784c10b561802038cdd71b7236946fb88ed05e601c406980e10332031a049c0931bde005c6f5409381f2006482140758032056c9ab8f42809f013c07180a91bd501c638c8df8809f37b400c9040805305c47cb80931b8e00a400c8f90805301d437680931b8e05c47cb815d02b63bcc7958f8f00523e4c0278f9f0de61bc44378f991f423e7441583f7078e0b5c95b8f85100a0d0417481f11cb5013e014809302e2110c0498dc702e23e5c7c7815b1e560574779804f1f3a0b5c2ca404f809e00a47c98075034205c47cb80931b8e056c7958f8f07ee3e142e48129104a46743c78f90805305c47cb80931b8e056c795815d1de604247c780291f3e13bc1868d128053024c6e38cf702e23e5c027815d1de6056c7958f8f00e2025472a802900ea1bb437986f11f323e847ce842b078e0b5c7c880010682116c0f8812f0d7201fa027c0750126371c0b88f97009e01440298f2b1f0a3e4c7c783f71f321bcc0d240758126371c03a8f2b02e2056c7cb40759f1e01d409d818d1f2501d609d8f9300ea3e641fb8f850b92024c6e3805302e23e5c7c88181003105867e48128827705c47cb80931b8e3e4400c80751f3233dc038842b000205747798f8f012a395422d8160812b04240218919004a025409d814a82c3024c6e381711f2e3e4400c80751f3210ac03894010126371c0b88f971f22006401784cb02c101d60498dc702e23e5c7c881a700ea21c491040758126371c0b88f97014a17840f88ce900ea3e3a0d3c5e1012605c46e38f97014a110c2dc81a5a3e63e7a0c6c4cb031a053a0c0c129034e209a049c181011605c47cb8093030206942198f990dea3e747d086f31f3e3e3c3e88f2b02b23bcc3769310834b3e4c07d800108fe03bc74e4161834a037a049c09301f600040c081711f2e03bc07a8e9d1caa11fc7c98161103a069e42680de8127132c04941a5909604ba0c6c1711f2e1334267818d1f3d06060c081711f2e005c7c841a182e214147cb4191a8da41420c6c30d1e5506262538002830b007417992b8830303ec00041719f82000a0b0d2cb1f223a9c7cc413b860a4bc2067c0cf031627b40b08809229605c409d939b16c105c64f6860a8277033c5918c8516b614443aa83d10275058644b80cc80430aac1bf9443045a058499183a70042097a0b5c47302cb15d423a4151802e38020a2d0e1015242fa09dc7550e5a027412092dd0ce61caa058c20103ea02fc05840ad815a164a09ac1fb03ee026400b9007208e07cc7dc407f87fa01fa097c3fd07b904ae1fe83de81bf0ff406f412987fa0fa200cc41b0031049e20e80188237106400c4119892e006208bc50d0031041e20b8018820b105400c407b80f6006207cc421003103de281801881cb104400c40e3881e0062068c40d0031030e20580188183102400c40bf880e006205ec405003102e620180188153100400c40a787fe0062052c4250031028e21180188133107c00c40978bca0062049c0fb049102162e8809881033ec4001407986aa1cba035cc2916ca1b1462a4015802a04a200bc413003100262e684c4800f001c07d800880171c4c2f640098006001c25380190316002c03580170ac6487c38391c5078a0054004812f013501ae00180070abe000c2a0800b000e129c2528387024e12bc260813501020b8c035896527024a8a035c01909e218040d2400b8006001c1c3820d0006001c2ac806b0d52005c0018007094a062c26180790c2e1884013853908aa002c00dc01b025d01e60018007070e01e2040c003000e12941c386270b661cc41308557026901ae0038003070e01ac03cc5630e6101ae29a819d000e000c39280f9010201ac03c812b02a245d419d40818e4a211a035c003000e005c39280f30cea1eb40ce84a70032487c25784b3097a0cec1a0899303be1924035850d0a0609dc5d6406b91a202fc38340178006157c003400d801a00540464007800e0614001838701ea005c2b0855505421cbc0359443087604ec042406b802e001c1c380030ac21cbc15087310c4e18842aa80f5288601ac1de85110a361a5425c92530032251c4d0845504be004c00d876d029a0c7c040406b870e000c00b85610e5e0a842aa800701ea510c035808584be268425c4081820a046c24d81c080d70e1c00180170ac21cbc003876d0006005c2b0806a802f000c6be8007010a005c315823322c2519c32488df0eda24d40684017802e0214001855b000e03d41c384af026a03641324017800635f404b8115002e001c001818d00ee)))) (q (q (ReplayFast.packedGroup 6 0x437405c9102847b029c08290ea81c700040538fbe8007038c001423b8f42000a03cc0790005027604e8002827f04fc0014235a8e2000a0c8c1910005036606c8002846732fc0014231a8da000a078c0f1000508be483800282c7058c001400f801e000a115d49b000508a64648002844f08a4001422585ca000a111c46f000505ee0bd8002844327fc001421f8afe000a10ecd7d00050856a37800284274a84001420d8d6e000a105c541000508262888002840f147400142058a36000a100c517000507ee2a1800283ef1d7400141f5894a000a0f5c4a1000507a62b2800283c7156c00141e18ab2000a0e6c01720fd060600391b2823f047c0c08587222900b66ae86b9005906c62e584772282191a076c5cb01d9062e0c58002834f23440d38ccb1b85069e0ae815b1de1068e2b0800283430a0c0368280831f00ec9a3418da326334a052c00300b612340524185911e000a0bcc0ef2681054e32a9078828b17fc01485f68287040438c88e31abd011e10d8221008e4f7a09dc0f9002e372c0f98dda81e703cc049412183ea074c067411981f202fc00b8e0a821f17fc014860081e703e400b8e1481cf06bc07340e3894210ec2b280f50a5e469a06ec0dd002e046c82b40dda0860264823407581c6434403a8e3c817b02f40a28017017e42ca05ed1052196029c876405183f201449b1896e805b00b40ff807e812f420484980191bfd024e0f190c28053025c04985f301ba4a4c10880290179037604b8093005216a484b80dd012600a404b903081bb07c42d480970052024c2d6800101ba1eec8ae85790be6086c92080f3021e09bc32990e30f56405a087cc7b04d2043c0019003201602a42b09010821f1eac84540dd81ba4202079c5ad012e024c00080290b5217cc2bc81f101e6086c920911b218e407483090e901ba1eec329915d02a64472079c097012617cc108929301cf063486340dd81ba043a05ed081211602f46ff409381f6000c2af85f301ce4a4c2b180e30125039e01485f30be215e42b940e38276038c00c90b881271d2c38e8075817a43d2027c5c7030900a60148119000500a601481ed00e900a62f985a90b5a013c03a8029012608640f881a7217238647dd802d0b421eec079915d19a23b32049c20f2012083c80082191bb6038c0f59004805300a404980e7005e17cc05e8075009e16b42d4859703e207ac4408fc7296a43ea073c5f3012602f400c804f041e08642d685a90be207c40a1900d1f7e52d402887bb22ba25bc87790f51f4a31ec39f82691f9a43ca049c2190b5a024c6e6804f03e216a471094b50f86473c01d859702f1024e027820f043216b42d485f30b2e07c405480e7012637146f1803b031d039e40b80750b5a165c01480e700760f8a073c21903ce3742049c1f10b5a0864027805f22ba1eac40f826918f6374c01d804f043216a42cb81f118f6063c720407580ea16b404b821902420004027820f0b5217cc2f8857d0b2e07c404980e71c56063e2d087c3239e05e601483e281cf024c03d8019202244142d087bb22ba25bc8838ee11da6163c39182e90b8e442c92e81a0812701ec85d90bf1c1a400c2d082450f7645744b790c11dc23b1c39185c7218a1f1c073407b80f642ec70680e3215901ee03d8019017a437203dce1b0152389a03ac0930b5a025c00081f1009e086409085f30b5201ec2d087bb22ba01d203dc1e9217d01d6027820f0432025c2f981f102f217c42f980970432013c10781f100f606c44b7818f18f609a40e881cd0b8e0ba40d180748363400c05e900a834715f44b7818f18f6497413487ab21d1063e0d890c082f3383470d8ddf0346054e3d5826918f5024e93e85f328a2054c038c8ed0005013e10c80970be6013c8218d2d03c208642f9804f0126025c82a90430b5637bc038927d1e8a055c77f85a90af211ec0bc945123860054198857f031d013e0f382190be6013c83581ed8ac6000a0f5c55d0005079e2af800283c738bc00c910883c315ec2bc809320aa37bc05e904b28a2470c98d84dc8347068c70d8ddf25f238b20d1c0bd036225bc80540719bde02f482540298006078c1078219012e16a42d585f30be215e40f880030e5600a4038855d07e6050a038c2191c5600640d140298af215f42d585a9000607843708883000e115c22f861d0c3200a403880751d0e50dc44c40718b5616a400181e10e5615e42ae83f3230a01c4329804f20d101c689380a921fd00a62d585a90006078439585ad0af200a432981e700e200042ae83f3230a3f6c0548fc480e3171c00185790b2e064c08787bb22ba00743c0867100e215741f99185224a167487e40719eea0fe403841e78af20fcc8c281e68053000c2bc80290326043c3dd81eb1fd2375c2ae8019017a0fcc80641eba2ba15e42cb85c7003a1e04338905d1e8e37d42ae83f9003202f487841e9a1c202f47154143828638840548e3683cf379405e900e83c716ac2bf41e18eaa1caa08cc5ab0be615e408c41a38346446a0efd2931bc104662bf83f2819f033c5a440978be6046203cc7550a86025c1dc880d0ef61be437d86ab0cfe01e43a641db817e005c7058daf26ae05646de41d9834a451a0dec6a9098106c605e810721c504fe3af87a88167046488e87830c7202cc09f90e9012e514488a409d8eaa02720d7c1af014e) (q (ReplayFast.packedGroup 6 0x87410591b9003610fc32183ed078615c200dc0470b96003c0a280130086080410e80070436006c13380fc803708040c5801b01364b24a1b927b2576052a023c007261a35a2021c007261a35a42e5800f028a001c1028043126a16b4042844d038e011c12340438316010a01fc013000e4c3410680f5007d010e2e5800f028a0814021807d01163a8a03ec013043a001c04d8337029e01f404b80fc80fb003c30780eb00d24e0c8dc80490966086c29c81d70441010e003930d0026083400d803f80fa00fa00dc04300360352007c00f261a04fa054c29f1629029e22584850fc620f2007c5cb001d026607a8087015a022204bc0d5286e4762049c47d09063b02046c0df1096334a031c5a7031a06b2030c6a9022a468202bce1901464352027cf79020a3df2026c2291ed500f60d1803d03460134053810521ed00f6115803d2229007e02b801f009e030c71f4057a22a43a40728e32809f030400f404d845642e406090d48097081c2ff403f809a033a01ec0b921d1009e10381a3033a487c1a08013004e068c0f24027840e08142ff401fa1ee028c71240198dd60e9c0dc40178682242c19f400d82f649a2005c0170032002c009800d01de4b2c07d4017802e007c00c92cb002e002c009807b01de3b3c0548ec6802f00640058013002e03e4013807b268a369a013c0bf002e006400580ef25963b1200cc00b0026004400c8027002e02640778eca804f00640098011001603bc06940198026004400594b90026004400580ef1db60414764400b801a004c00c80d100ce009c005848109f2447c08290cc8033003496580270016006423f90ae8033004c08c800d007a0184013800b0032029c07181f3017a52ca01ec0270016004c2e785cb0232196487780a72199009e006800b002600f488680270bda424a01ec0130016003406892410026415488185d50cae441a013c0130e32424a006c013002201ec2e7802700260044a28807a80170064009800b0022007c00b80f903b603dc009801100f6173c0a286ed039200346de8097271e1c24389813b1c2e024c338804e803f004c008807b0b9e051400681670e321c4c10a400d8b9e009c1fc400b802600f4005803f00ae018c00680a9003e012c000400d80263c540ac90811ebe086400685ec80c74b2c01f405780264b2c124404b842e010496583211e3205647b2401f807a00fc00c826b0152015c00981f301ea012c2da85cf03a2007c73c404b807a002c01f804b02b2004c0a292cb039a3d9410c800d8e320034091404b80264b2c78c403f801600f400980d101ba018c0338159049644b4000804b023600fc3e38f6e8097006400990bd0e0a03d43e48929018d00fe009803d01a2019c125912d000200640e4813501ba09ac02b811b2226171c07a81d1018e007e3e491cd05d5002e01e811701ae004c01f800b01a2019c046804b0f8e02c408d8eb12482077427c820b029244440c5801f24de238438f40b1807e004c068806702120094758924109f2082c276819902a20602025c013007a002c068806701ba006402590bd0e0a092c3e480f5225a4734063886d0001012e01f8013007a002c0688067011a07c400c80dd04d6046c7b7824b01ea44b40638001011e00d409e82ea807b00f4005d2cb0026073400585ed0e32085201ec099002e004c0688067090213e48694019802600f4025801901e6005c04c80bf200e02c480040f380260064801811b0152404c80580b18b9e009c08140198162400c00c8dde8163005c07c8dda8097004c025812125260342031cf1502363c82025c013002201ec02581450d66018c04b403d802600f448d803d016204140799293203d03ce01e80b1020e4b2c0ef40bd8b4e090c11e40b1807a4a4c80240638e3203c201ec01301a201ec08c8189037a401440c85d10422018c7db85fb23d6067401e899508f602f40e980b101e62d2414f81a8837b0624009807b01a2029c090900c8313004c03d80d1202204862e8821100c617ec01f8ea081f73b2476880a71da503ce7408e77014e39ea052c133032a1dcc3e7813703a90196099876680c7019498b400d841601ec0068231032213c4031814b061a073203ac0f50241009e1129359043d004e0c481e703c2004c01391cb28a2087c49684af0dfe03ca013c0fb03da079c0c48074802702940c581e70312004c75284f9095e130c0de8014802707840f681f50312093412780270302470c1f98013095e4fbc29c424f84a209341274251849a44ba127d1350cae41ca126c24d0c9e197483c424da262194c83740a58312079c07d80a48293160c2bc81492369091e19b809a84533d8c0538f78816705142e885cb050a08a4059423f844a471211ec45b05510346068823c8233092411f407b80f6046403d82471c1e029c70e424780f6030c08390ae8243098c09040d1848e02640684247848e02fc00b90b0848f091c85e424ba102425408d9092848f02a486f4199a18242fc32790bc81a308f4068811b215904ee0cc859102764dfa0a8c16f22ed03ce1058145021e26ca04bc09701e6041c0a840f39bf603e48414093812603cc71c8107219d0736123824b017e0732125d0810152422a124c249017e005c8204249a09602a48214247a11a424c0539082847f413482a80a7208908f611e90bb215e0304864423d847a) (ReplayFast.packedGroup 6 0xf60778045007a3b7a022c013006a03d40778e4b1db2002c2198ecd08b6011201ec01301de00f476c403581de012c00f843b010e020c045801301ea01240269115218e3b64744803508ae117c88d804f104205c2027c013222a418495b87790e0a21b480e80010b6206049674035811e00d42cd801320c204ac40d88210f2a1de4a3c80b510da08e488d93cd0001013623f803d1dbd012e00f84310876004c87490530cc243da022c0450876007a022c0a10016004c0778003011608c40108037805a130a019d0e91cfe116c85c402d844a3ac200dc033005a056c00f80371c6643a40778ed90906447421e801f0006006a01bc01f033a0644016815b008a2bec025804d01de00dc001849300410136025805b01fa069c4888e25271e11f408087d51c8d01160c8801f033a022c7198493030a307a019c02d02b6012c0ac81330322062c00f8033011638cc07e8e2501ae11f469b812f03d207ec55e4033809606440c5819d008a360c719909b20c23a2479190e901de3b6406d80e10906447402682d305a2000413e8033203a07cca43404d905e0d0419c8d47044602a2025c0f501d6057c71240458322062c0ce804507220dbc1da880922a6244c06b847f02fe03f48488e7f1e3a090c01b938f1f8d01160038acf16960334097829f019100860c8819d005a07040bf80451612307c011829305322f645d1802116b5011609c802c806f03bc017c02f006e00f63308ebc806f00a4017847f0cc2414a017c0291dbe11fc87b4029803e10b421980f500523a2474786611ccd00a600f842d086600b40778029222a43548378edf006a116c0478037005e409201bc055032a09ac05285670256019440b4029803e10b4219808b03ca067401480370cc201b201bd0610cae4472017c0f125ad00a60338433085a047c2ea91ad018a0a2451e401f8052007c0338013047d00a600582070026007c014803701de043c059401f8016079c017803d0bc2007c11283f2807b00bc01e81270146431a01ec5e1003e175471986551c8d00be01e8e33035e00f40178e3e807b00f40229114807b00f4022c02f01cd00f60838056805b00b40098f78805b00b47b1402f844a5142016c48d0096013c22b804d1e96000c6e1802f007a07c42fa8073085e3dac029847d005a01fc7c18f330f0a02148ae8f3f0f5609a40d8403d9e96012c32f8f81091a00f47c191a901363e2201ec04b009e01340018dc3005e3d2c01e847d00a201147b5404d80961234083804d2596370a025c04b1ef9013e0488f4b009e002c04e8433012d027604880ef1d3211fc7b5404f8122123404e804f2596013204ecf4b0876025a048cdc3020e3d2c0398091012f19847be4091885e3dac23e801b1f0501ce7a58dc3005e041c2468011034e24449c78f330b6e169c0ff8e5301d63a640e78787233a025a025c6611e95011696b8f3e807b082c1008232806f00f40684025804a02b2013c1fb26a1009601380250309009e0f88013013a009401b8027087900de0f880370096002a01bc01301ea11ec23a843b0a5e00dc0f4401787f6005a020c013008a0104077828510a217441d3809e808b16a4a344041848203b2012c0ad004a009ca4f852f046607aca4e80378e4a0cca013c1f1004d0096056802501ea02c4056802501ea07ac0084025815a10bc2e792cb004a07ac0f88041006e450430686090bf201140398c61209e22ea022d2cb028501062d585a9047500960f880ad017a01040f580910af20fac1f7935d008a185c2ba81b5293e14cc22880250022042c0448f29055a044c05c8cc8804b07c42bc83eb07de01149ae81eb040e00943c9927103462852012c1f10aea527c22885330c2e06d40ce8341067e06dc6648305253e0092022d35d03d652742398891008a03a422881c5038600941648253022602e6182814e812307c405681eb017202f401b85b1293a024421880b184024b5c05840bd83d6173c2d680370173113c0b29140808302b40f581f1017a030405f8203008202e498f92fb0a664d82060c19b002102fe05681eb019611ec0b1862307aa17740bc8284817b02b4218820125ae068c0fe40b983d605aa058c1a3032d02b60f8809d804e002a048c0f5002101e610c8340800b008c104836d288a2024011820b0e7a002c1c8807900260adc6278ab70cee001c05080cf025e035c07e808b06820014587407991aa008e011809100f2307c3e68c248123004c04d4079a9c60db48bd8c488047004c05680b9022e062c011839100f202c48f28e03101a2ac43ce811d025e19dc0b480d726ed01e605680b9022e062c0118007019e0a7403c4023953a307c04881391a0e0e6c0118c25171e1aac04e40b9831602b400980b9183e341c61280bb840a087205cc0ad00260e440038205019e087414e81d901632adc0488c48815b308ca718c468137081c113407b887e01ea04bccd3007600bc6ea407da06207b481f406da0c2054c837403f8afa356a014c0130449006e00785cb028a081400d800f000e4c3401f820f0052172c009821d00da082c32191870c9215c41b080bb030d01b6009800f000e4c3400d803f0b96010c0a282ed280201b407e818b286d011e5a88aa5015e309201fc5cb041a00fa021c20d043200fe8f1941b0681006e003801b028200fa00dc0130b96003c0a280430402))) (q (ReplayFast.packedGroup 6 0x17ac09888ad01ae003c948877d0032033c5c78bef074e06e40eb831106162be40df81ef02fa2f1200cc44b1115005e0028013044a0056001819d183e02bc0038b4a800b0054002800b0402004c10e400586e20054a2288090006002c100820b033a062c00b80050e7a000c0098bdf01b235a200bc00706e2511440587690722342c30188d30632018459b40158022005400b81a300220dc4001819d0026001c642944500d6202c3b4801b0fca0a740118c4917b228bc00c8d690d52072c45c8c01064e02dc92f862f0366195437890628037342c5b3401980060dc4642800703460e440c58013035640cc81881cb11721bc4328903a802f00441c88371190a001c00b8d0b0a95005e001819d0046487c5ec40159a160e440018007010200542a58c48802b0e44001800916c2521459b40118016004c05d400f87ca11fc000400d819a49dc55e4003801a002c0098205021a05dc189800301ea1c94455400d80160814009800b293a03d40088313042622448a0818b0476130c38691e302e61a643398919002a01c4a0040098272151a000c02f0002005c00981670012003c006800b01de006402e801b099e3fdc09b80328037004c8494019805e000400b807d0012003c00f801b001a002c0098e971e76016424185c90e463dcc3e788290252132c092873f00324b9a00bc009001e0004006800b002600a4041801720623fdc78385c900be03bc07a8ec11cd61c8c135808f00621f3ca43882901fe4e1c09440178212002c043808b198e062c93782ab000e07ba004c001003e002c0098009011637fa004c00900de005c2e88001005e50a43ba8317003a50ac088814c803b00bc00f80132606051c6ff80990015002600b8001005e002c00981670116020c4289429033a007411a8008803b004c0b380ef132500260058001002600bc0b3808b00fa003c00f801b003a0024381821d0375007627b8125159e0a7457d40178016004c017843c801f001c0ce8001003e003400980170e6a37fc00780ef0125003e0f8800b002637fc84c8087230a461c0e180251336003c8dc4017800200bc009801700fa0a6c10e8b508037004c01640178002004c14f90308003002c009802f087a002c014800301161c640ce8001127617342d480428003002c0148013005e007485d9055001a005c02f85c9006e000c38c808b00f20cfc15b82e9004246e40039107028209b4000801b03e6169c01d92be8043002c014808b00061c6419f801d007e00bc0fd80270752239491b85ad18f6010401a401d801600a4043808b0026007400085ad000e070a00ec017001600a4001871901160074010830d067e07dc66040218052005c015800d00260084821859d20bd0086006801700be002c01480030e32022c0f9803305d2008200ec00d00be002c2e4802b025220ac95b8013007216748218f5f03e6007201cc02b001a017c00585c9025220948ce801300724c84862403980be002c2e48129104a467404580131276165c01c82e9006607cc68d90428073002c001871901160082015c00b011600bc0068013099e00ac092812d1ebe24ec0f985a9031e09147b8402b8996002c0419269022247b200bc0370052000c38c802f003e00ac00680132022005c01e8039000100f600580030e32022c00985ad246e00f200bc00b00061c64045803f010e004c79d81591df6062c0ce80ef252a215419f8eb7246e46e43a28017046e31ea01cc0130016400c043808b001a062c01c85cb007b03bc75b40398076004c7f4800b23c63f7480c9015048a018c15b82bd24de3bea01bc00b0052000c38c808b0ba23f740214035802601d2014c02f005100ce2e48160805f007c00981a3005b000c719402b8016004c0b7816d011231c2014c01300f5007e03b8013003e01ea010c19d067d007e102800a801b002c009801f1c3600347b2815b040a4372006c01300423c6400f800d0316359c00581852116025400394368043004c00680eb1d9e007c70d904b001605740ab802b21ba422c7b2820125ee053c18490e72016171c0fc87232486073a006c013003e03f40108013003e386c86e815b02ba422c7b28f1900d246d4186800c8043068c874401f8006068c009804500264374005808b215a00b4010900b005200bc00f8001103a16b449a82d5110a0adc87280331276439a019c6710de24c52010c01321ba002c85680331e3200e401680870106022c001904b1ace4b342e892d1270a06746c38001024a438412280208067002c001802d0e32004c85690dd0116359c94a938f0002064c2d3802f04fa4b342e890e321ce06746c385bf00f24bd487082b721ca181433886f10d1500be01680132096402c0f98028805b004c8454029802600a4000800b215a412c0c7824301ea39e2014c013001610f449a938f2679007e009904b001607cc000908b126a4e3c16a8f1921ca00e42d18cd28017002c0d1801e8043169c031808d056e4de200dc7c9104a07540949011099a406a001c035002608c401b8035001600a4001801301de10cc01e80f50116006c010847f0065006e0098035001600a4219910d033e006a014c013006a002c0168029087900b6009802f222a418401a910d007a00b47918049213621d4863901d102a45e43824049802600d4022c43d001500be009803501de00bc01682310985) (q (ReplayFast.packedGroup 3 0x33400582012296454c30e829d0002062c00883910016004c6c08183092604c42a8856c800b000c40491530002062c0088175001e02aa000c0110006005409c8005033a00043d78c248003001400a8011000604e4265819d0316141c225849300020f9496b815501ae005c0238b97045a0a140d0862f0716029a00bc49300020f941cf8635014d005600c8015000a000c0ce800b0026005c60f4019802a00140ce800b002602bc0038b4b002f080410e4015800a005c0f181a300320052007c635273645442258493115a003c3fd4019800600140ce818b000e011c009822f095e1a143d1935f0c6a1ebc9cd9151211e) (ReplayFast.packedGroup 2 0x2000c0c5819d000a2a74008800f154900160098005045e00040c580070012002a003c0010316001c00881a500190016000818b000a1534005c00701990016000818b00222024407914b10fe001400a800b001e2b0a005c01122960054003800a802b0004001818b27362ada005c18b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41020 : (runProg 6 (evenMask 217) (s41020,get4 s41020 0) p41020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h39 h56 h64 h72 h76 h79 h80 h88 h98 h103 h106 h120 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s41020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,(R Z7588 u98 98),(R u1 Z3 1)⟩,⟨Z1002,Z4566,Z1002,Z1002⟩,⟨Z1820,Z5674,Z1820,Z1820⟩,⟨(R Z2680 u120 120),(R Z6832 u28 28),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u72 Z173 72),Z3830,(R (R Z7689 u28 28) u98 98),(R u72 Z173 72)⟩,⟨(R Z1195 u88 88),Z5117,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1987 39),Z6030,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2950,Z7009,Z2950,Z2950⟩⟩,⟨⟨(R u1 Z408 1),Z4258,(R Z7793 u64 64),(R u1 Z408 1)⟩,⟨Z1390,Z5373,Z1390,Z1390⟩,⟨(R u12 Z2249 12),Z6374,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3082,(R Z7232 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4404,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1532 93),Z5522,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),Z6622,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3339,(R Z7391 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,Z7615,(R u65 Z31 65)⟩,⟨(R Z1040 u88 88),Z4611,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1836,Z5720,Z1836,Z1836⟩,⟨(R u126 Z2769 126),Z6851,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z247,Z3868,(R Z7719 u28 28),Z247⟩,⟨(R Z1222 u8 8),Z5143,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2067,Z6102,Z2067,Z2067⟩,⟨Z2987,(R Z7085 u98 98),Z2987,Z2987⟩⟩,⟨⟨Z491,Z4310,(R Z7822 u64 64),Z491⟩,⟨Z1411,Z5421,Z1411,Z1411⟩,⟨(R Z2293 u76 76),Z6442,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7266,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z883,Z4452,Z883,Z883⟩,⟨(R u93 Z1580 93),Z5550,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),Z6690,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3439,(R (R Z7511 u64 64) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R (R Z7643 u88 88) u98 98),(R u65 Z64 65)⟩,⟨Z1106,Z4708,Z1106,Z1106⟩,⟨(R Z1867 u98 98),Z5782,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2831,Z6874,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z284 72),Z4132,(R Z7744 u98 98),(R u72 Z284 72)⟩,⟨(R Z1329 u28 28),Z5186,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u110 110),Z6178,(R (R u106 (R Z2183 u98 98) 106) u110 110),(R (R u106 (R Z2183 u98 98) 106) u110 110)⟩,⟨Z3026,(R Z7120 u28 28),Z3026,Z3026⟩⟩,⟨⟨Z528,Z4345,Z528,Z528⟩,⟨(R Z1465 u76 76),Z5449,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2409 109),(R Z6502 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3243,(R (R Z7332 u28 28) u88 88),Z3243,Z3243⟩⟩,⟨⟨Z931,Z4492,Z931,Z931⟩,⟨(R u80 Z1642 80),Z5597,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2587 49),Z6771,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3493,Z7533,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R (R Z7666 u64 64) u88 88),(R u65 Z115 65)⟩,⟨(R Z1143 u88 88),Z5093,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1945,Z5962,Z1945,Z1945⟩,⟨(R u56 Z2859 56),(R Z6973 u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4156,Z7771,(R u39 (R u15 Z320 15) 39)⟩,⟨Z1356,Z5334,Z1356,Z1356⟩,⟨Z2220,(R Z6251 u28 28),Z2220,Z2220⟩,⟨Z3046,Z7165,Z3046,Z3046⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4378,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1491 93),Z5480,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2480 80),(R Z6562 u98 98),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R u126 Z3303 126),(R Z7356 u98 98),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z972,Z4529,Z972,Z972⟩,⟨(R Z1736 u42 42),Z5638,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2628,Z6811,Z2628,Z2628⟩,⟨Z3542,Z7559,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R (R Z7596 u64 64) u98 98),(R u65 Z19 65)⟩,⟨Z1018,Z4571,Z1018,Z1018⟩,⟨Z1824,Z5693,Z1824,Z1824⟩,⟨(R u113 Z2708 113),(R (R Z6838 u28 28) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z183,Z3850,(R (R (R Z7696 u28 28) u64 64) u98 98),Z183⟩,⟨(R Z1199 u88 88),Z5124,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6050,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R Z2969 u42 42) u62 62),(R Z7015 u64 64),(R (R Z2969 u42 42) u62 62),(R (R Z2969 u42 42) u62 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4270,Z7800,(R u65 Z434 65)⟩,⟨Z1394,Z5384,Z1394,Z1394⟩,⟨(R u12 Z2260 12),Z6394,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3087,(R Z7241 u28 28),Z3087,Z3087⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4419,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5529,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2514 113),Z6638,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3353,Z7493,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R Z7629 u64 64),(R u1 Z36 1)⟩,⟨(R u29 Z1050 29),Z4620,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1849,Z5740,Z1849,Z1849⟩,⟨Z2779,Z6857,Z2779,Z2779⟩⟩,⟨⟨Z264,Z3882,(R (R Z7729 u28 28) u64 64),Z264⟩,⟨(R u29 Z1267 29),Z5151,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6122 u88 88),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u126 (R u106 Z2991 106) 126),Z7089,(R u126 (R u106 Z2991 106) 126),(R u126 (R u106 Z2991 106) 126)⟩⟩,⟨⟨(R u106 Z503 106),Z4320,(R Z7829 u64 64),(R u106 Z503 106)⟩,⟨Z1443,Z5431,Z1443,Z1443⟩,⟨(R u45 Z2306 45),(R (R Z6454 u88 88) u98 98),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 Z3202 126),Z7285,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z906,Z4466,Z906,Z906⟩,⟨(R u93 Z1592 93),Z5558,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),Z6740,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3455,(R Z7516 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3724,(R (R (R Z7651 u64 64) u88 88) u98 98),(R Z87 u98 98)⟩,⟨Z1114,Z5074,Z1114,Z1114⟩,⟨Z1871,Z5806,Z1871,Z1871⟩,⟨(R (R Z2837 u103 103) u120 120),Z6887,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z288 72),Z4136,(R Z7748 u98 98),(R u72 Z288 72)⟩,⟨Z1335,Z5315,Z1335,Z1335⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u110 110),(R Z6194 u98 98),(R (R u106 (R Z2188 u98 98) 106) u110 110),(R (R u106 (R Z2188 u98 98) 106) u110 110)⟩,⟨Z3031,(R Z7130 u98 98),Z3031,Z3031⟩⟩,⟨⟨Z558,Z4350,Z558,Z558⟩,⟨(R u29 Z1472 29),Z5455,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2435,(R Z6518 u28 28),Z2435,Z2435⟩,⟨(R Z3258 u125 125),(R Z7341 u88 88),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z936,Z4496,Z936,Z936⟩,⟨(R Z1654 u88 88),Z5603,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2591 49),(R Z6795 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3500,Z7539,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R Z7671 u88 88),(R u65 Z125 65)⟩,⟨Z1148,Z5101,Z1148,Z1148⟩,⟨Z1949,(R Z5982 u88 88),Z1949,Z1949⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z6982 u28 28) u98 98),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u72 Z380 72),Z4171,(R Z7775 u64 64),(R u72 Z380 72)⟩,⟨Z1360,Z5341,Z1360,Z1360⟩,⟨Z2224,Z6266,Z2224,Z2224⟩,⟨Z3050,(R Z7176 u88 88),Z3050,Z3050⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4382,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5500,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2492 49),Z6574,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3318,Z7365,Z3318,Z3318⟩⟩,⟨⟨Z984,Z4533,Z984,Z984⟩,⟨Z1789,Z5646,Z1789,Z1789⟩,⟨(R u56 Z2647 56),(R (R Z6818 u28 28) u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3564,(R Z7570 u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,Z7605,(R u65 Z23 65)⟩,⟨Z1025,Z4586,Z1025,Z1025⟩,⟨Z1828,Z5701,Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R Z6842 u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3856,(R (R Z7704 u28 28) u64 64),(R Z218 u13 13)⟩,⟨(R u56 Z1205 56),Z5129,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z2032 39),Z6066,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u126 Z2973 126),Z7029,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4279,Z7804,(R u65 Z447 65)⟩,⟨Z1401,Z5403,Z1401,Z1401⟩,⟨(R u106 Z2269 106),(R Z6410 u98 98),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3092,(R Z7246 u28 28),Z3092,Z3092⟩⟩,⟨⟨Z830,Z4425,Z830,Z830⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5536,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2518 113),Z6658,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3372,(R (R Z7502 u88 88) u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3660,(R (R Z7635 u28 28) u88 88),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),Z4683,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1853,Z5751,Z1853,Z1853⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6861,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R Z268 u8 8),Z3886,(R Z7735 u98 98),(R Z268 u8 8)⟩,⟨(R u93 Z1292 93),Z5159,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6138,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3009,Z7093,Z3009,Z3009⟩⟩,⟨⟨Z512,Z4326,(R Z7839 u64 64),Z512⟩,⟨Z1450,Z5437,Z1450,Z1450⟩,⟨(R u109 Z2321 109),(R Z6470 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),Z7318,(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨Z921,Z4470,Z921,Z921⟩,⟨(R (R Z1627 u16 16) u28 28),Z5578,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2555 113),Z6755,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,(R (R Z7521 u28 28) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R Z7655 u88 88),(R u1 Z91 1)⟩,⟨Z1121,Z5083,Z1121,Z1121⟩,⟨(R u109 Z1906 109),Z5854,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2843 56),(R Z6921 u28 28),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z292,Z4142,(R (R Z7753 u64 64) u98 98),Z292⟩,⟨Z1345,Z5322,Z1345,Z1345⟩,⟨Z2199,Z6210,Z2199,Z2199⟩,⟨Z3035,Z7138,Z3035,Z3035⟩⟩,⟨⟨(R Z562 u76 76),Z4360,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1477 29),Z5463,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6534 u98 98),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R Z3263 u125 125),(R Z7345 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z959,Z4511,Z959,Z959⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5611,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),Z6799,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3506,Z7543,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R Z7680 u88 88),(R u65 Z129 65)⟩,⟨Z1160,Z5105,Z1160,Z1160⟩,⟨Z1966,Z5998,Z1966,Z1966⟩,⟨(R u49 Z2895 49),(R Z6990 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z386 72),Z4180,Z7779,(R u72 Z386 72)⟩,⟨Z1377,Z5351,Z1377,Z1377⟩,⟨Z2236,Z6286,Z2236,Z2236⟩,⟨Z3055,(R Z7187 u64 64),Z3055,Z3055⟩⟩,⟨⟨Z671,Z4387,Z671,Z671⟩,⟨(R u29 Z1503 29),Z5510,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2497 49),Z6590,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3323,Z7372,Z3323,Z3323⟩⟩,⟨⟨Z989,Z4542,Z989,Z989⟩,⟨Z1811,Z5657,Z1811,Z1811⟩,⟨Z2669,(R Z6822 u88 88),Z2669,Z2669⟩,⟨Z3570,(R Z7576 u88 88),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,Z7609,(R u65 Z27 65)⟩,⟨Z1035,Z4599,Z1035,Z1035⟩,⟨Z1832,Z5712,Z1832,Z1832⟩,⟨(R u56 Z2737 56),(R (R Z6847 u64 64) u98 98),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R Z7708 u28 28),(R u65 Z232 65)⟩,⟨Z1212,Z5137,Z1212,Z1212⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6082,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u106 Z2982 106),(R Z7067 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u12 Z462 12),Z4292,Z7810,(R u12 Z462 12)⟩,⟨Z1407,Z5411,Z1407,Z1407⟩,⟨Z2274,Z6426,Z2274,Z2274⟩,⟨Z3096,Z7257,Z3096,Z3096⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4436,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),Z5542,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),Z6674,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,(R Z7506 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R (R Z7639 u28 28) u88 88),(R u1 Z44 1)⟩,⟨Z1095,Z4699,Z1095,Z1095⟩,⟨Z1863,Z5774,Z1863,Z1863⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6866,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u72 Z276 72),Z4127,(R (R Z7740 u64 64) u98 98),(R u72 Z276 72)⟩,⟨Z1315,Z5178,Z1315,Z1315⟩,⟨(R u106 Z2165 106),Z6154,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3022,(R Z7106 u64 64),Z3022,Z3022⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4332,(R Z7848 u64 64),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z1460 u76 76),Z5443,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),(R Z6486 u88 88),(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7323,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z927,Z4476,Z927,Z927⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5589,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2577 49),(R Z6767 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3467,(R Z7525 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R Z7662 u88 88),(R u1 Z101 1)⟩,⟨Z1139,Z5089,Z1139,Z1139⟩,⟨Z1936,Z5875,Z1936,Z1936⟩,⟨(R u56 Z2850 56),Z6950,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u15 Z314 15),Z4148,(R (R Z7762 u64 64) u98 98),(R u15 Z314 15)⟩,⟨Z1350,Z5328,Z1350,Z1350⟩,⟨(R Z2211 u47 47),Z6238,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3042,(R Z7151 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z569 12),Z4369,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1486 93),Z5472,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2470 80),(R Z6546 u98 98),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3296,(R Z7351 u28 28),Z3296,Z3296⟩⟩,⟨⟨Z968,Z4516,Z968,Z968⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5619,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),(R Z6807 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3531,Z7547,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3823,(R (R Z7684 u64 64) u88 88),(R u12 Z149 12)⟩,⟨Z1172,Z5112,Z1172,Z1172⟩,⟨(R (R Z1975 u98 98) u110 110),Z6014,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u113 Z2934 113),Z7001,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4188,Z7789,(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1384 u28 28),Z5364,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2240,(R Z6358 u28 28),Z2240,Z2240⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7215 u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4399,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1527 93),Z5516,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z6606,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3328,(R Z7376 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z995,Z4552,Z995,Z995⟩,⟨Z1815,Z5663,Z1815,Z1815⟩,⟨(R Z2676 u120 120),(R (R Z6828 u64 64) u88 88),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3578,(R Z7581 u28 28),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,(R Z7589 u98 98),(R u1 Z7 1)⟩,⟨Z1005,Z4567,Z1005,Z1005⟩,⟨Z1821,Z5675,Z1821,Z1821⟩,⟨Z2681,(R Z6833 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u72 Z174 72),Z3843,(R (R Z7690 u28 28) u98 98),(R u72 Z174 72)⟩,⟨(R Z1196 u88 88),Z5118,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1996 39),Z6034,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2961,Z7010,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),Z4260,Z7797,(R u1 Z414 1)⟩,⟨Z1391,Z5376,Z1391,Z1391⟩,⟨(R u12 Z2251 12),Z6378,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3083,(R Z7233 u88 88),Z3083,Z3083⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4410,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5523,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2511 113),(R Z6626 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3341,(R Z7394 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R Z7617 u64 64),(R u65 Z32 65)⟩,⟨(R Z1041 u88 88),Z4612,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1837,Z5722,Z1837,Z1837⟩,⟨Z2770,Z6853,Z2770,Z2770⟩⟩,⟨⟨Z255,Z3875,(R (R Z7722 u28 28) u64 64),Z255⟩,⟨Z1254,Z5145,Z1254,Z1254⟩,⟨(R u72 Z2069 72),Z6106,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u106 Z2988 106),Z7086,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u106 Z492 106),Z4314,Z7825,(R u106 Z492 106)⟩,⟨Z1412,Z5422,Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R Z6446 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7271 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z894,Z4458,Z894,Z894⟩,⟨(R u93 Z1581 93),Z5553,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),Z6694,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3451,(R Z7513 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R (R Z7644 u88 88) u98 98),(R u65 Z66 65)⟩,⟨Z1107,Z4726,Z1107,Z1107⟩,⟨(R Z1868 u98 98),Z5787,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6876,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z285 72),Z4133,(R Z7745 u98 98),(R u72 Z285 72)⟩,⟨(R Z1330 u28 28),Z5191,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u110 110),Z6182,(R (R u106 (R Z2184 u98 98) 106) u110 110),(R (R u106 (R Z2184 u98 98) 106) u110 110)⟩,⟨Z3028,(R (R Z7127 u28 28) u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u15 Z530 15),Z4346,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u29 Z1468 29),Z5451,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2411 109),(R Z6506 u28 28),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3245,(R (R Z7333 u88 88) u98 98),Z3245,Z3245⟩⟩,⟨⟨Z932,Z4493,Z932,Z932⟩,⟨(R u80 Z1644 80),Z5598,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2588 49),(R Z6778 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3495,Z7534,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R Z7667 u88 88),(R u65 Z116 65)⟩,⟨(R Z1144 u88 88),Z5096,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1946,Z5966,Z1946,Z1946⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6974 u88 88),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u72 Z329 72),Z4166,Z7772,(R u72 Z329 72)⟩,⟨Z1357,Z5335,Z1357,Z1357⟩,⟨Z2221,(R Z6254 u98 98),Z2221,Z2221⟩,⟨Z3047,(R Z7169 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4379,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1493 93),Z5494,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2481 80),(R (R Z6566 u64 64) u98 98),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u126 Z3306 126),(R (R Z7361 u64 64) u98 98),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z979,Z4530,Z979,Z979⟩,⟨(R Z1737 u42 42),Z5640,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u56 Z2633 56),Z6813,(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3543,(R Z7563 u64 64),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7597,(R u65 Z20 65)⟩,⟨Z1019,Z4572,Z1019,Z1019⟩,⟨Z1825,Z5695,Z1825,Z1825⟩,⟨(R u113 Z2713 113),(R Z6839 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3852,(R Z7697 u28 28),(R u72 Z186 72)⟩,⟨Z1200,Z5126,Z1200,Z1200⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z6054 u88 88),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R Z2970 u42 42),Z7017,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u65 Z440 65),Z4274,Z7801,(R u65 Z440 65)⟩,⟨Z1395,Z5385,Z1395,Z1395⟩,⟨(R u12 Z2261 12),(R Z6398 u64 64),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3088,(R Z7242 u28 28),Z3088,Z3088⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4420,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1553,Z5531,Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z6646,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3357,Z7494,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R Z7631 u64 64),(R u1 Z37 1)⟩,⟨Z1065,Z4675,Z1065,Z1065⟩,⟨Z1850,Z5742,Z1850,Z1850⟩,⟨(R u126 Z2780 126),Z6858,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z265,Z3883,(R (R Z7731 u28 28) u64 64),Z265⟩,⟨(R u93 Z1281 93),Z5152,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,(R Z6126 u28 28),Z2083,Z2083⟩,⟨Z2999,Z7090,Z2999,Z2999⟩⟩,⟨⟨(R u106 Z504 106),Z4321,(R Z7832 u64 64),(R u106 Z504 106)⟩,⟨Z1444,Z5432,Z1444,Z1444⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z6458 u88 88),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z7308 u88 88),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨Z907,Z4467,Z907,Z907⟩,⟨(R u93 Z1594 93),Z5572,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2550 113),(R Z6747 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3456,(R Z7517 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3726,(R Z7652 u88 88),Z88⟩,⟨Z1117,Z5078,Z1117,Z1117⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5808,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6900 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z289 72),Z4139,(R Z7749 u98 98),(R u72 Z289 72)⟩,⟨Z1336,Z5316,Z1336,Z1336⟩,⟨Z2189,Z6198,Z2189,Z2189⟩,⟨Z3032,(R Z7131 u98 98),Z3032,Z3032⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4351,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1473 29),Z5458,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6526 u28 28),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨(R Z3259 u125 125),(R (R Z7342 u64 64) u88 88),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z941,Z4502,Z941,Z941⟩,⟨Z1659,Z5605,Z1659,Z1659⟩,⟨(R u113 Z2602 113),(R Z6796 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3501,Z7540,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,(R (R Z7672 u64 64) u88 88),(R u65 Z126 65)⟩,⟨Z1154,Z5102,Z1154,Z1154⟩,⟨Z1950,(R Z5986 u28 28),Z1950,Z1950⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z6984 u28 28),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4172,Z7776,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1374,Z5343,Z1374,Z1374⟩,⟨Z2225,Z6270,Z2225,Z2225⟩,⟨Z3051,(R Z7177 u28 28),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4383,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,Z5502,Z1500,Z1500⟩,⟨(R u49 Z2493 49),Z6578,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3319,(R Z7369 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z985,Z4534,Z985,Z985⟩,⟨Z1799,Z5651,Z1799,Z1799⟩,⟨Z2648,(R (R Z6819 u88 88) u98 98),Z2648,Z2648⟩,⟨Z3566,(R Z7571 u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z7606,(R u65 Z24 65)⟩,⟨Z1029,Z4587,Z1029,Z1029⟩,⟨Z1829,Z5706,Z1829,Z1829⟩,⟨(R u113 Z2726 113),(R Z6843 u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3857,(R Z7705 u28 28),(R u65 Z221 65)⟩,⟨Z1206,Z5132,Z1206,Z1206⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6070,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2976,(R Z7033 u64 64),Z2976,Z2976⟩⟩,⟨⟨Z455,Z4280,Z7806,Z455⟩,⟨Z1403,Z5405,Z1403,Z1403⟩,⟨(R u106 Z2270 106),Z6414,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3093,(R Z7248 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4426,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),Z5537,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2519 113),Z6662,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3373,(R Z7503 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R (R Z7636 u28 28) u88 88),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),Z4684,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,Z5755,Z1854,Z1854⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z6862 u64 64),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R Z269 u8 8),Z3950,(R Z7736 u98 98),(R Z269 u8 8)⟩,⟨(R u93 Z1293 93),Z5160,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6142,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3015,(R Z7094 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4327,Z7844,(R u15 (R u12 Z513 12) 15)⟩,⟨Z1452,Z5438,Z1452,Z1452⟩,⟨(R u109 Z2322 109),(R Z6474 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R Z7319 u64 64),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨Z922,Z4471,Z922,Z922⟩,⟨(R (R Z1628 u28 28) u64 64),Z5580,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2557 113),Z6756,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,(R Z7522 u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3737,(R (R Z7659 u64 64) u88 88),(R u1 Z92 1)⟩,⟨Z1127,Z5085,Z1127,Z1127⟩,⟨(R u109 Z1917 109),Z5856,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2844 56),(R Z6931 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z293,Z4143,(R Z7755 u98 98),Z293⟩,⟨Z1347,Z5324,Z1347,Z1347⟩,⟨Z2203,Z6214,Z2203,Z2203⟩,⟨Z3037,Z7145,Z3037,Z3037⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4366,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5464,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6538 u98 98),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R u126 Z3291 126),(R Z7346 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z960,Z4512,Z960,Z960⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5612,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),Z6802,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3517,Z7544,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R (R Z7681 u64 64) u88 88),(R u65 Z130 65)⟩,⟨Z1165,Z5106,Z1165,Z1165⟩,⟨(R (R Z1971 u98 98) u110 110),Z6002,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u113 Z2921 113),(R (R Z6991 u28 28) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4185,Z7780,(R u80 (R u72 Z388 72) 80)⟩,⟨Z1380,Z5352,Z1380,Z1380⟩,⟨Z2237,(R Z6290 u64 64),Z2237,Z2237⟩,⟨Z3060,(R Z7203 u88 88),Z3060,Z3060⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4388,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1505 29),Z5511,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2498 49),Z6594,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3325,Z7373,Z3325,Z3325⟩⟩,⟨⟨Z990,Z4543,Z990,Z990⟩,⟨(R Z1812 u103 103),Z5658,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2670,(R Z6823 u88 88),Z2670,Z2670⟩,⟨Z3572,(R (R Z7577 u64 64) u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,Z7610,(R u65 Z28 65)⟩,⟨(R Z1036 u88 88),Z4603,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1833,Z5714,Z1833,Z1833⟩,⟨(R u56 Z2747 56),Z6848,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R (R Z7711 u28 28) u64 64),(R u65 Z233 65)⟩,⟨(R u56 Z1214 56),Z5138,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2042 56),Z6086,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z2983 126),Z7082,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u12 Z470 12),Z4294,(R Z7811 u64 64),(R u12 Z470 12)⟩,⟨Z1408,Z5418,Z1408,Z1408⟩,⟨(R u106 Z2279 106),Z6430,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3097,Z7259,Z3097,Z3097⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4446,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5545,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2525 49),Z6678,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3433,(R Z7508 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R (R Z7640 u28 28) u88 88),(R u1 Z45 1)⟩,⟨Z1096,Z4700,Z1096,Z1096⟩,⟨Z1864,Z5776,Z1864,Z1864⟩,⟨(R u39 Z2803 39),Z6867,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u72 Z277 72),Z4128,(R Z7741 u98 98),(R u72 Z277 72)⟩,⟨Z1316,Z5180,Z1316,Z1316⟩,⟨(R u106 Z2166 106),Z6162,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3023,(R Z7110 u88 88),Z3023,Z3023⟩⟩,⟨⟨(R u12 Z522 12),Z4334,(R Z7851 u64 64),(R u12 Z522 12)⟩,⟨(R Z1462 u76 76),Z5444,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2331 45),(R (R Z6490 u64 64) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7324,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z928,Z4479,Z928,Z928⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5592,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2578 49),(R Z6768 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3488,(R (R Z7530 u64 64) u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R Z7663 u88 88),(R u1 Z102 1)⟩,⟨Z1140,Z5090,Z1140,Z1140⟩,⟨Z1937,(R Z5915 u98 98),Z1937,Z1937⟩,⟨(R u56 Z2852 56),Z6951,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4151,(R (R Z7765 u64 64) u98 98),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1353,Z5329,Z1353,Z1353⟩,⟨(R Z2212 u47 47),Z6242,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3043,Z7152,Z3043,Z3043⟩⟩,⟨⟨(R u12 Z574 12),Z4370,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1487 93),Z5475,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2471 80),(R Z6550 u98 98),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3297,(R (R Z7352 u28 28) u64 64),Z3297,Z3297⟩⟩,⟨⟨Z969,Z4518,Z969,Z969⟩,⟨(R Z1733 u42 42),Z5620,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2616 113),(R Z6808 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3533,Z7548,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3826,(R (R Z7686 u64 64) u88 88),(R u12 Z150 12)⟩,⟨Z1187,Z5114,Z1187,Z1187⟩,⟨(R (R Z1976 u98 98) u110 110),Z6018,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u113 Z2939 113),Z7002,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4254,(R Z7790 u64 64),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1385 u28 28),Z5367,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2241,(R Z6362 u98 98),Z2241,Z2241⟩,⟨(R (R Z3078 u28 28) u64 64),Z7219,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z709 80),Z4400,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1528 93),Z5518,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z6610,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3333,(R Z7382 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z996,Z4553,Z996,Z996⟩,⟨(R Z1817 u103 103),Z5666,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2677 u120 120),(R (R Z6829 u28 28) u98 98),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3589,(R Z7582 u28 28),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R Z7590 u98 98),(R u1 Z8 1)⟩,⟨Z1008,Z4568,Z1008,Z1008⟩,⟨Z1822,Z5677,Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R Z6834 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3847,(R (R Z7691 u28 28) u98 98),(R u72 Z179 72)⟩,⟨(R Z1197 u88 88),Z5121,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6038,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R Z2967 u42 42) u62 62),Z7011,(R (R Z2967 u42 42) u62 62),(R (R Z2967 u42 42) u62 62)⟩⟩,⟨⟨(R u1 Z415 1),Z4265,Z7798,(R u1 Z415 1)⟩,⟨Z1392,Z5379,Z1392,Z1392⟩,⟨(R u12 Z2252 12),Z6382,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3084,(R (R Z7237 u64 64) u88 88),Z3084,Z3084⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4417,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1534 93),Z5526,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),Z6630,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3351,(R Z7489 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z7622 u64 64),(R u65 Z34 65)⟩,⟨Z1042,Z4618,Z1042,Z1042⟩,⟨Z1838,Z5724,Z1838,Z1838⟩,⟨(R u126 Z2777 126),(R Z6855 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z256,Z3880,(R Z7723 u28 28),Z256⟩,⟨(R u29 Z1255 29),Z5147,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2071 72),Z6114,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u126 (R u106 Z2989 106) 126),Z7087,(R u126 (R u106 Z2989 106) 126),(R u126 (R u106 Z2989 106) 126)⟩⟩,⟨⟨(R u106 Z495 106),Z4316,Z7827,(R u106 Z495 106)⟩,⟨Z1440,Z5426,Z1440,Z1440⟩,⟨(R u45 Z2299 45),(R (R Z6450 u28 28) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3195 126),Z7273,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z900,Z4459,Z900,Z900⟩,⟨(R u93 Z1583 93),Z5554,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2531 49),(R Z6736 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3452,(R Z7514 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,(R (R Z7645 u88 88) u98 98),(R u65 Z67 65)⟩,⟨Z1108,Z4727,Z1108,Z1108⟩,⟨Z1869,Z5802,Z1869,Z1869⟩,⟨(R Z2835 u120 120),(R Z6877 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z286 72),Z4134,(R Z7746 u98 98),(R u72 Z286 72)⟩,⟨(R Z1331 u28 28),Z5313,(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6186 u88 88),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3029,(R Z7128 u98 98),Z3029,Z3029⟩⟩,⟨⟨(R u15 Z531 15),Z4347,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1469 29),Z5453,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2420 109),(R Z6510 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3246,(R Z7335 u88 88),Z3246,Z3246⟩⟩,⟨⟨Z933,Z4494,Z933,Z933⟩,⟨Z1645,Z5599,Z1645,Z1645⟩,⟨(R u49 Z2589 49),Z6793,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3496,Z7535,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R Z7668 u88 88),(R u65 Z117 65)⟩,⟨(R Z1145 u88 88),Z5097,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1947,Z5974,Z1947,Z1947⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z6975 u88 88),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u72 Z332 72),Z4167,Z7773,(R u72 Z332 72)⟩,⟨Z1358,Z5337,Z1358,Z1358⟩,⟨Z2222,Z6258,Z2222,Z2222⟩,⟨Z3048,Z7174,Z3048,Z3048⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4380,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u93 Z1494 93),Z5496,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2482 u110 110),(R (R Z6567 u64 64) u98 98),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R Z3315 u120 120),Z7362,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z980,Z4531,Z980,Z980⟩,⟨Z1765,Z5642,Z1765,Z1765⟩,⟨(R u56 Z2645 56),Z6814,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3547,(R Z7565 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,Z7598,(R u65 Z21 65)⟩,⟨Z1023,Z4579,Z1023,Z1023⟩,⟨Z1826,Z5697,Z1826,Z1826⟩,⟨(R u113 Z2714 113),(R Z6840 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3854,(R Z7698 u28 28),(R Z191 u76 76)⟩,⟨Z1202,Z5127,Z1202,Z1202⟩,⟨Z2030,(R Z6058 u28 28),Z2030,Z2030⟩,⟨(R (R Z2971 u42 42) u62 62),(R Z7021 u64 64),(R (R Z2971 u42 42) u62 62),(R (R Z2971 u42 42) u62 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4276,(R Z7802 u64 64),(R u65 Z441 65)⟩,⟨Z1396,Z5387,Z1396,Z1396⟩,⟨(R u12 Z2262 12),(R Z6402 u88 88),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3089,(R Z7243 u28 28),Z3089,Z3089⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4421,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1554 29),Z5532,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),(R Z6650 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3359,(R Z7500 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3652,(R (R (R Z7633 u28 28) u88 88) u98 98),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),Z4676,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1851,Z5744,Z1851,Z1851⟩,⟨(R Z2783 u120 120),Z6859,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z266,Z3884,(R Z7733 u98 98),Z266⟩,⟨(R u93 Z1286 93),Z5154,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2096 45),(R Z6130 u98 98),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3005,Z7091,Z3005,Z3005⟩⟩,⟨⟨(R u106 Z505 106),Z4322,Z7835,(R u106 Z505 106)⟩,⟨Z1446,Z5433,Z1446,Z1446⟩,⟨(R u109 Z2318 109),(R Z6462 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7309 u28 28),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z908,Z4468,Z908,Z908⟩,⟨(R Z1604 u79 79),Z5574,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2552 113),(R Z6753 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3458,(R Z7518 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3729,(R Z7653 u88 88),(R u1 Z89 1)⟩,⟨Z1118,Z5079,Z1118,Z1118⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5810,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R Z2839 u103 103),(R Z6905 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z290,Z4140,(R Z7750 u98 98),Z290⟩,⟨Z1341,Z5318,Z1341,Z1341⟩,⟨Z2197,Z6202,Z2197,Z2197⟩,⟨Z3033,(R (R Z7136 u64 64) u98 98),Z3033,Z3033⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4352,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1474 29),Z5459,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6530 u28 28) u64 64),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R Z3260 u125 125),(R (R Z7343 u28 28) u98 98),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z957,Z4503,Z957,Z957⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5607,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),Z6797,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3503,Z7541,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R Z7675 u88 88),(R u65 Z127 65)⟩,⟨Z1155,Z5103,Z1155,Z1155⟩,⟨Z1953,(R Z5990 u98 98),Z1953,Z1953⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6985 u28 28),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u72 Z383 72),Z4178,Z7777,(R u72 Z383 72)⟩,⟨Z1375,Z5346,Z1375,Z1375⟩,⟨Z2230,Z6274,Z2230,Z2230⟩,⟨Z3052,Z7179,Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4384,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z5507,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2494 49),Z6582,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3320,Z7370,Z3320,Z3320⟩⟩,⟨⟨Z986,Z4535,Z986,Z986⟩,⟨Z1800,Z5653,Z1800,Z1800⟩,⟨Z2652,(R Z6820 u88 88),Z2652,Z2652⟩,⟨Z3568,(R Z7572 u88 88),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7607,(R u65 Z25 65)⟩,⟨Z1030,Z4588,Z1030,Z1030⟩,⟨Z1830,Z5708,Z1830,Z1830⟩,⟨(R Z2731 u125 125),(R Z6845 u98 98),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z226 65),Z3858,(R Z7706 u28 28),(R u65 Z226 65)⟩,⟨(R u56 Z1208 56),Z5133,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u39 Z2035 39),Z6074,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u126 (R u106 Z2978 106) 126),Z7054,(R u126 (R u106 Z2978 106) 126),(R u126 (R u106 Z2978 106) 126)⟩⟩,⟨⟨Z459,Z4290,(R Z7807 u64 64),Z459⟩,⟨Z1404,Z5407,Z1404,Z1404⟩,⟨(R u106 Z2271 106),Z6418,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3094,(R Z7249 u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4428,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z5539,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),Z6666,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3375,(R Z7504 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R (R Z7637 u28 28) u88 88),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),Z4690,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1861,Z5758,Z1861,Z1861⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6863,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R Z270 u8 8),Z3963,(R Z7738 u98 98),(R Z270 u8 8)⟩,⟨Z1304,Z5162,Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z6146,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3018,Z7099,Z3018,Z3018⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4328,(R Z7845 u64 64),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1454,Z5440,Z1454,Z1454⟩,⟨(R u109 Z2324 109),(R Z6478 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,(R Z7320 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z923,Z4472,Z923,Z923⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5585,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2575,(R Z6763 u64 64),Z2575,Z2575⟩,⟨Z3464,(R Z7523 u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,(R Z7660 u88 88),(R u1 Z99 1)⟩,⟨Z1128,Z5087,Z1128,Z1128⟩,⟨(R Z1920 u103 103),Z5861,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2846 56),(R Z6947 u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z298,Z4146,(R (R Z7758 u64 64) u98 98),Z298⟩,⟨Z1348,Z5326,Z1348,Z1348⟩,⟨Z2209,Z6218,Z2209,Z2209⟩,⟨Z3038,Z7146,Z3038,Z3038⟩⟩,⟨⟨(R Z564 u79 79),Z4367,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1484 93),Z5467,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2468 80),(R Z6539 u98 98),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u126 Z3293 126),(R Z7348 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z962,Z4514,Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5614,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6805 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3527,(R Z7545 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z139,Z3800,(R Z7682 u88 88),Z139⟩,⟨Z1167,Z5109,Z1167,Z1167⟩,⟨(R (R Z1972 u98 98) u110 110),Z6006,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u113 Z2927 113),(R Z6993 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4186,(R Z7781 u64 64),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1381 u28 28),Z5354,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2238,Z6350,Z2238,Z2238⟩,⟨Z3066,(R Z7204 u28 28),Z3066,Z3066⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4397,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1506 29),Z5512,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2503 49),(R Z6598 u64 64),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3326,Z7374,Z3326,Z3326⟩⟩,⟨⟨Z992,Z4550,Z992,Z992⟩,⟨(R Z1813 u103 103),Z5660,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2674,(R Z6826 u88 88),Z2674,Z2674⟩,⟨Z3574,(R Z7579 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3637,(R Z7611 u64 64),(R u65 Z29 65)⟩,⟨(R Z1037 u88 88),Z4604,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1834,Z5716,Z1834,Z1834⟩,⟨(R u56 Z2750 56),Z6849,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R Z7714 u28 28),(R u65 Z239 65)⟩,⟨(R u56 Z1216 56),Z5139,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2044 56),Z6090,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R u106 Z2984 106) 126),(R Z7083 u88 88),(R u126 (R u106 Z2984 106) 126),(R u126 (R u106 Z2984 106) 126)⟩⟩,⟨⟨(R u12 Z471 12),Z4296,(R Z7814 u64 64),(R u12 Z471 12)⟩,⟨Z1409,Z5419,Z1409,Z1409⟩,⟨(R u106 Z2280 106),Z6434,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3098,(R Z7264 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4447,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z5546,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),Z6682,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3434,(R Z7509 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,(R (R Z7641 u28 28) u88 88),(R u65 Z62 65)⟩,⟨Z1098,Z4706,Z1098,Z1098⟩,⟨(R Z1865 u98 98),Z5778,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u39 Z2807 39),(R Z6868 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z282,Z4130,(R Z7742 u98 98),Z282⟩,⟨Z1327,Z5182,Z1327,Z1327⟩,⟨(R u106 Z2172 106),(R Z6166 u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3024,(R (R Z7117 u64 64) u88 88),Z3024,Z3024⟩⟩,⟨⟨(R u15 Z524 15),Z4335,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1463 u76 76),Z5445,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2333 45),(R (R Z6494 u28 28) u98 98),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3237 u47 47),Z7330,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z929,Z4490,Z929,Z929⟩,⟨(R u80 Z1638 80),Z5593,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2579 49),(R Z6769 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3489,Z7531,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R Z7664 u88 88),(R u1 Z103 1)⟩,⟨Z1141,Z5091,Z1141,Z1141⟩,⟨Z1940,Z5954,Z1940,Z1940⟩,⟨(R u56 Z2853 56),Z6952,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u39 Z316 39),Z4152,Z7769,(R u39 Z316 39)⟩,⟨Z1354,Z5330,Z1354,Z1354⟩,⟨Z2217,(R Z6246 u88 88),Z2217,Z2217⟩,⟨Z3044,(R Z7157 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z580 12),Z4372,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1489 93),Z5476,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2478,(R Z6554 u98 98),Z2478,Z2478⟩,⟨Z3300,(R Z7353 u98 98),Z3300,Z3300⟩⟩,⟨⟨Z970,Z4519,Z970,Z970⟩,⟨(R Z1734 u42 42),Z5622,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2617 113),Z6809,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3538,Z7553,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3827,(R (R Z7687 u64 64) u88 88),(R u12 Z161 12)⟩,⟨Z1192,Z5115,Z1192,Z1192⟩,⟨(R u39 Z1983 39),Z6022,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2942 u125 125),Z7004,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4256,Z7791,(R (R u72 Z402 72) u88 88)⟩,⟨Z1388,Z5368,Z1388,Z1388⟩,⟨Z2242,Z6366,Z2242,Z2242⟩,⟨Z3079,(R (R Z7227 u28 28) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R Z722 u110 110),Z4402,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5520,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2508 113),Z6614,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3335,(R Z7387 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z999,Z4555,Z999,Z999⟩,⟨Z1818,Z5667,Z1818,Z1818⟩,⟨Z2678,(R Z6830 u28 28),Z2678,Z2678⟩,⟨Z3591,(R Z7586 u28 28),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z7591 u98 98),(R u1 Z18 1)⟩,⟨Z1017,Z4570,Z1017,Z1017⟩,⟨Z1823,Z5679,Z1823,Z1823⟩,⟨Z2705,(R Z6835 u28 28),Z2705,Z2705⟩⟩,⟨⟨(R u72 Z180 72),Z3848,(R (R Z7692 u28 28) u98 98),(R u72 Z180 72)⟩,⟨(R Z1198 u88 88),Z5122,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6046,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R Z2968 u62 62),Z7014,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R Z429 u13 13),Z4266,Z7799,(R Z429 u13 13)⟩,⟨Z1393,Z5381,Z1393,Z1393⟩,⟨Z2259,Z6386,Z2259,Z2259⟩,⟨Z3086,(R Z7240 u28 28),Z3086,Z3086⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4418,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5527,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2513 113),Z6634,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3352,(R Z7490 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z7625,Z35⟩,⟨(R u29 Z1044 29),Z4619,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1839,Z5738,Z1839,Z1839⟩,⟨(R u126 Z2778 126),Z6856,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z257,Z3881,(R Z7725 u28 28),Z257⟩,⟨(R u29 Z1261 29),Z5148,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u72 Z2074 72),Z6118,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u126 Z2990 126),Z7088,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z502,Z4318,Z7828,Z502⟩,⟨Z1441,Z5430,Z1441,Z1441⟩,⟨(R u45 Z2300 45),(R (R Z6451 u28 28) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3199 126),(R Z7277 u64 64),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z905,Z4465,Z905,Z905⟩,⟨(R u93 Z1590 93),Z5556,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R Z6738 u98 98),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3454,(R Z7515 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R (R Z7646 u88 88) u98 98),(R u65 Z69 65)⟩,⟨Z1111,Z5073,Z1111,Z1111⟩,⟨(R Z1870 u98 98),Z5804,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6880 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z287 72),Z4135,(R (R Z7747 u64 64) u98 98),(R u72 Z287 72)⟩,⟨(R Z1333 u28 28),Z5314,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),(R Z6190 u28 28),(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,⟨Z3030,(R Z7129 u98 98),Z3030,Z3030⟩⟩,⟨⟨Z554,Z4348,Z554,Z554⟩,⟨(R u29 Z1470 29),Z5454,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6514 u28 28),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3254,(R Z7340 u88 88),Z3254,Z3254⟩⟩,⟨⟨Z934,Z4495,Z934,Z934⟩,⟨(R u80 Z1651 80),Z5602,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2590 49),(R Z6794 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3498,(R Z7538 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R Z7669 u88 88),(R u65 Z118 65)⟩,⟨(R Z1147 u88 88),Z5099,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1948,Z5978,Z1948,Z1948⟩,⟨(R u56 Z2863 56),(R (R Z6981 u64 64) u88 88),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4168,Z7774,(R (R Z352 u79 79) u103 103)⟩,⟨Z1359,Z5339,Z1359,Z1359⟩,⟨Z2223,Z6262,Z2223,Z2223⟩,⟨Z3049,Z7175,Z3049,Z3049⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4381,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1496 93),Z5498,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),Z6570,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3317,Z7364,Z3317,Z3317⟩⟩,⟨⟨Z981,Z4532,Z981,Z981⟩,⟨(R u39 Z1770 39),Z5644,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u56 Z2646 56),(R Z6817 u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3563,(R (R Z7567 u28 28) u88 88),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,Z7601,(R u65 Z22 65)⟩,⟨Z1024,Z4580,Z1024,Z1024⟩,⟨Z1827,Z5699,Z1827,Z1827⟩,⟨(R u113 Z2719 113),(R Z6841 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3855,(R Z7699 u28 28),(R u1 Z195 1)⟩,⟨Z1203,Z5128,Z1203,Z1203⟩,⟨(R u39 Z2031 39),(R Z6062 u98 98),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z2972 u42 42) u62 62),(R Z7026 u64 64),(R (R Z2972 u42 42) u62 62),(R (R Z2972 u42 42) u62 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4278,Z7803,(R u65 Z446 65)⟩,⟨Z1400,Z5389,Z1400,Z1400⟩,⟨(R Z2263 u42 42),(R Z6406 u28 28),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3091,(R Z7244 u28 28),Z3091,Z3091⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4422,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1555 29),Z5533,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),Z6654,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3366,(R (R Z7501 u28 28) u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R (R Z7634 u28 28) u88 88),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z4682,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1852,Z5746,Z1852,Z1852⟩,⟨Z2787,Z6860,Z2787,Z2787⟩⟩,⟨⟨Z267,Z3885,(R Z7734 u98 98),Z267⟩,⟨(R u93 Z1287 93),Z5156,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6134,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3006,Z7092,Z3006,Z3006⟩⟩,⟨⟨(R Z506 u76 76),Z4325,(R Z7836 u64 64),(R Z506 u76 76)⟩,⟨Z1448,Z5434,Z1448,Z1448⟩,⟨(R u109 Z2319 109),(R Z6466 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),Z7312,(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩,⟨⟨Z920,Z4469,Z920,Z920⟩,⟨Z1606,Z5576,Z1606,Z1606⟩,⟨(R u113 Z2553 113),(R Z6754 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3460,(R Z7520 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,(R Z7654 u88 88),(R u1 Z90 1)⟩,⟨Z1119,Z5082,Z1119,Z1119⟩,⟨(R u109 Z1905 109),Z5815,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2841 56),Z6910,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z291,Z4141,(R Z7751 u98 98),Z291⟩,⟨Z1344,Z5321,Z1344,Z1344⟩,⟨Z2198,Z6206,Z2198,Z2198⟩,⟨Z3034,Z7137,Z3034,Z3034⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4358,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1476 29),Z5461,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6531 u28 28) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R Z3261 u125 125),(R Z7344 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z958,Z4510,Z958,Z958⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5608,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),Z6798,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3505,Z7542,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R (R Z7677 u64 64) u88 88),(R u65 Z128 65)⟩,⟨Z1158,Z5104,Z1158,Z1158⟩,⟨Z1960,Z5994,Z1960,Z1960⟩,⟨Z2893,(R Z6987 u28 28),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4179,Z7778,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1376,Z5347,Z1376,Z1376⟩,⟨Z2235,Z6278,Z2235,Z2235⟩,⟨Z3054,Z7180,Z3054,Z3054⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4386,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z5509,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2496 49),Z6586,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3321,Z7371,Z3321,Z3321⟩⟩,⟨⟨Z988,Z4536,Z988,Z988⟩,⟨Z1801,Z5654,Z1801,Z1801⟩,⟨Z2664,(R Z6821 u88 88),Z2664,Z2664⟩,⟨Z3569,(R Z7575 u88 88),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7608,(R u65 Z26 65)⟩,⟨Z1031,Z4598,Z1031,Z1031⟩,⟨Z1831,Z5711,Z1831,Z1831⟩,⟨Z2734,(R Z6846 u98 98),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R Z7707 u28 28),(R u65 Z227 65)⟩,⟨(R u56 Z1210 56),Z5135,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6078,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u126 Z2979 126),Z7060,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u12 Z460 12),Z4291,Z7808,(R u12 Z460 12)⟩,⟨Z1406,Z5409,Z1406,Z1406⟩,⟨Z2273,Z6422,Z2273,Z2273⟩,⟨Z3095,(R Z7251 u98 98),Z3095,Z3095⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4432,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5541,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2522,(R Z6670 u64 64),Z2522,Z2522⟩,⟨Z3401,(R Z7505 u88 88),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R (R Z7638 u28 28) u88 88),(R u1 Z43 1)⟩,⟨Z1091,Z4691,Z1091,Z1091⟩,⟨Z1862,Z5760,Z1862,Z1862⟩,⟨(R u56 Z2796 56),Z6864,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u72 Z275 72),Z4126,(R Z7739 u98 98),(R u72 Z275 72)⟩,⟨Z1307,Z5164,Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z6150,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3020,Z7103,Z3020,Z3020⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4331,Z7846,(R u15 (R u12 Z518 12) 15)⟩,⟨Z1457,Z5442,Z1457,Z1457⟩,⟨(R u109 Z2326 109),(R Z6482 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7321 u28 28),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z926,Z4474,Z926,Z926⟩,⟨(R (R Z1630 u16 16) u64 64),Z5587,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),Z6766,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3465,(R Z7524 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R Z7661 u88 88),(R u1 Z100 1)⟩,⟨Z1131,Z5088,Z1131,Z1131⟩,⟨Z1924,Z5867,Z1924,Z1924⟩,⟨(R u56 Z2847 56),(R Z6948 u28 28),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z300,Z4147,(R Z7761 u98 98),Z300⟩,⟨Z1349,Z5327,Z1349,Z1349⟩,⟨(R Z2210 u47 47),Z6226,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3041,Z7148,Z3041,Z3041⟩⟩,⟨⟨(R u12 Z567 12),Z4368,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1485 93),Z5470,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2469,(R Z6542 u98 98),Z2469,Z2469⟩,⟨(R u126 Z3294 126),(R Z7349 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z967,Z4515,Z967,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5616,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),(R Z6806 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3528,Z7546,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3806,(R Z7683 u88 88),Z141⟩,⟨Z1170,Z5110,Z1170,Z1170⟩,⟨(R Z1974 u110 110),Z6010,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u113 Z2928 113),(R Z6994 u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4187,(R Z7786 u64 64),(R u72 Z392 72)⟩,⟨(R Z1383 u28 28),Z5358,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2239,(R Z6354 u88 88),Z2239,Z2239⟩,⟨(R (R Z3075 u28 28) u64 64),Z7207,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4398,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1508 29),Z5515,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2505 49),Z6602,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3327,Z7375,Z3327,Z3327⟩⟩,⟨⟨Z993,Z4551,Z993,Z993⟩,⟨(R Z1814 u103 103),Z5662,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2675 u120 120),(R Z6827 u88 88),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3575,(R Z7580 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3639,Z7612,(R u65 Z30 65)⟩,⟨(R Z1038 u88 88),Z4610,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1835,Z5719,Z1835,Z1835⟩,⟨(R u126 Z2768 126),Z6850,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z244,Z3866,(R (R Z7717 u28 28) u64 64),Z244⟩,⟨(R u56 Z1219 56),Z5142,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2047 56),Z6094,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z2985 126),(R Z7084 u28 28),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u12 Z473 12),Z4302,Z7819,(R u12 Z473 12)⟩,⟨Z1410,Z5420,Z1410,Z1410⟩,⟨(R u106 Z2282 106),Z6438,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3102,Z7265,Z3102,Z3102⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4451,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5548,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2528 49),Z6683,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3436,(R Z7510 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R (R (R Z7642 u28 28) u64 64) u88 88),(R u65 Z63 65)⟩,⟨Z1101,Z4707,Z1101,Z1101⟩,⟨(R Z1866 u98 98),Z5780,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2828,(R Z6873 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z283,Z4131,(R Z7743 u98 98),Z283⟩,⟨(R Z1328 u28 28),Z5184,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2178 106),Z6170,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3025,(R Z7119 u28 28),Z3025,Z3025⟩⟩,⟨⟨(R u15 Z525 15),Z4336,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1464 u76 76),Z5448,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2338 45),(R Z6498 u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3242,(R Z7331 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z930,Z4491,Z930,Z930⟩,⟨Z1639,Z5595,Z1639,Z1639⟩,⟨(R u49 Z2586 49),Z6770,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3491,Z7532,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R Z7665 u88 88),(R u1 Z104 1)⟩,⟨(R Z1142 u88 88),Z5092,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z5958,Z1943,Z1943⟩,⟨(R u56 Z2856 56),(R (R Z6971 u28 28) u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4155,Z7770,(R u39 (R u15 Z318 15) 39)⟩,⟨Z1355,Z5331,Z1355,Z1355⟩,⟨Z2219,(R Z6250 u28 28),Z2219,Z2219⟩,⟨Z3045,(R Z7162 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4374,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1490 93),Z5478,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2479 80),(R Z6558 u98 98),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u126 Z3302 126),(R Z7354 u98 98),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z971,Z4520,Z971,Z971⟩,⟨Z1735,Z5624,Z1735,Z1735⟩,⟨Z2626,Z6810,Z2626,Z2626⟩,⟨Z3540,(R Z7556 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3829,(R (R Z7688 u28 28) u98 98),(R Z164 u8 8)⟩,⟨Z1193,Z5116,Z1193,Z1193⟩,⟨(R u39 Z1984 39),(R Z6026 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2946,(R Z7008 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z406,Z4257,Z7792,Z406⟩,⟨Z1389,Z5372,Z1389,Z1389⟩,⟨Z2248,Z6370,Z2248,Z2248⟩,⟨Z3080,(R Z7230 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4403,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1531 93),Z5521,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z6618,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3337,Z7390,Z3337,Z3337⟩⟩,⟨⟨Z1001,Z4556,Z1001,Z1001⟩,⟨Z1819,Z5671,Z1819,Z1819⟩,⟨(R Z2679 u120 120),(R Z6831 u28 28),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3593,(R (R Z7587 u28 28) u64 64),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41020 ok41020)
