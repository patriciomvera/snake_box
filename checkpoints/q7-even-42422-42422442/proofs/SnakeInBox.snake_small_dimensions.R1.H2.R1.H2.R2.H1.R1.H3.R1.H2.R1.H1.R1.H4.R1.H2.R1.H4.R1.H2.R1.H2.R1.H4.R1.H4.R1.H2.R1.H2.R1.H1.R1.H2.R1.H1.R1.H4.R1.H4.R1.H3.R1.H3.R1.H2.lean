import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s22145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105563317338136) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 9298077847537477845046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928820162573) (lf 1153035866164822072) (lf 59928820162573) (lf 59928820162573)) (lf 3129462)) (node (node (lf 13490004103) (lf 12215091254) (lf 13490004103) (lf 13490004103)) (node (lf 8929043885775664726162) (lf 135247849324571) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 119311441649815) (lf 3391797)) (node (node (lf 1243006692703223812) (lf 7084333437505344225310) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 106115288719541) (lf 1108015261108060268) (lf 106115288719541) (lf 106115288719541)) (lf 1585320401323098192) (lf 3219847)) (node (node (lf 31338296188937) (lf 7527091331768779194412) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953575583) (lf 130851950297110) (lf 12953575583) (lf 12953575583)) (lf 1067481769849749676) (lf 13690830883))) (node (node (node (lf 1089541) (lf 7084333434206809341976) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 8265105227498765598796) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 1071986467645784144) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3293443)) (node (node (lf 1207006484530044938) (lf 810743600907714606) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 103916265447573) (lf 1062940781927301158) (lf 103916265447573) (lf 103916265447573)) (lf 14564384921) (lf 3195205)) (node (node (lf 12147990677) (lf 918844285750181918) (lf 12147990677) (lf 12147990677)) (node (lf 417835) (lf 675614713043927048) (lf 417835) (lf 417835)) (lf 1153045214430691536) (lf 107212853936152)) (node (node (lf 972861642219094152) (lf 7527082325669036064814) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17248559289) (lf 972878680487821344) (lf 17248559289) (lf 17248559289)) (lf 2007157) (lf 109963242922036))) (node (node (node (lf 11074183301) (lf 7896026202248525037592) (lf 11074183301) (lf 11074183301)) (node (lf 15906218149) (lf 1062934733606715404) (lf 15906218149) (lf 15906218149)) (lf 5839151123) (lf 3326221)) (node (node (lf 1171471) (lf 1135007172125491254) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 1130522266879852612) (lf 65424767508503) (lf 65424767508503)) (lf 2056413) (lf 3457359)) (node (node (lf 100615985504407) (lf 138550143057966) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056347) (lf 1062926485121400844) (lf 2056347) (lf 2056347)) (lf 8929278100447367282850) (lf 95667981148206)) (node (node (lf 8117414155484147122316) (lf 1135017068938100782) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412634141899923931268) (lf 972891874627551264) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7986667575) (lf 138551887888451))) (node (node (node (lf 11208302727) (lf 9298122867041077215256) (lf 11208302727) (lf 11208302727)) (node (lf 16040583343) (lf 140754333892628) (lf 16040583343) (lf 16040583343)) (lf 1761367) (lf 3309861)) (node (node (lf 1155209) (lf 105563719991326) (lf 1155209) (lf 1155209)) (node (lf 9076653869361651925158) (lf 1062963871671484496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101305037) (lf 3514795)) (node (node (lf 1253401) (lf 16913072252) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 1071986463216599054) (lf 12684992669) (lf 12684992669)) (lf 15906726059) (lf 864777994370547742)) (node (node (lf 303139) (lf 7896125296833490157620) (lf 303139) (lf 303139)) (node (lf 114912455598217) (lf 7674593222366639472676) (lf 114912455598217) (lf 114912455598217)) (lf 7852466233) (lf 963856092365504536)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123155503644696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 1008916280579457088) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827885064449117683724) (lf 9076861034940148318264) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 25636552766)) (node (node (lf 900803497552822404) (lf 14362574934) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339638464533) (lf 17181925408) (lf 31339638464533) (lf 31339638464533)) (lf 8191327264458147414166) (lf 3506487)) (node (node (lf 10268876947) (lf 9297942726354516951070) (lf 10268876947) (lf 10268876947)) (node (lf 105565532897460) (lf 138005220016246) (lf 105565532897460) (lf 105565532897460)) (lf 1585320401054597152) (lf 3441021)) (node (node (lf 84628054252196339615170568) (lf 7896071249239915102252) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 864796144030826654) (lf 1071957876450721814) (lf 864796144030826654) (lf 864796144030826654)) (lf 16040935654) (lf 16912769148))) (node (node (node (lf 4630585349) (lf 8264925054926368129048) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 137997836353544) (lf 1417261) (lf 1417261)) (node (lf 183623408467982) (lf 1108016364176457808) (lf 183623408467982) (lf 183623408467982)) (lf 3449251)) (node (node (lf 13758472331) (lf 918829991964803118) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025301) (lf 1130512370469748792) (lf 134702591025301) (lf 134702591025301)) (lf 15101272265) (lf 3342661)) (node (node (lf 47830433718291) (lf 8265060166213724373022) (lf 47830433718291) (lf 47830433718291)) (node (lf 1548467) (lf 828737101985218568) (lf 1548467) (lf 1548467)) (lf 1990885) (lf 774702703288090648)) (node (node (lf 972878684850651272) (lf 7084369475098456277038) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 614467) (lf 140749836845088) (lf 614467) (lf 614467)) (lf 139104664576181) (lf 963877534721294388))) (node (node (node (lf 1105927) (lf 7527136356769936703512) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 1062934733740933134) (lf 130303739076749) (lf 130303739076749)) (lf 14564352197) (lf 3277077)) (node (node (lf 9961448981879698046982) (lf 1008911880117026880) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101717107957911) (lf 1130537660042870852) (lf 101717107957911) (lf 101717107957911)) (lf 2056415) (lf 3408215)) (node (node (lf 118209782161559) (lf 123157382692916) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575917) (lf 1071971069919363084) (lf 4362575917) (lf 4362575917)) (lf 16443547845) (lf 107215269888064)) (node (node (lf 10551816850933027127310) (lf 9298122879135705120814) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1035945575462789314) (lf 140751447654432) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 135805928128694) (lf 1135019264605519939))) (node (node (node (lf 13355835527) (lf 783713207050420254) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 138004682424342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 65426915254295) (lf 3260711)) (node (node (lf 1543675923) (lf 138549069316126) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 1130538760359821392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2072797) (lf 3309923)) (node (node (lf 48929945346069) (lf 138553498501216) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592311) (lf 7969669061156398088212) (lf 4362592311) (lf 4362592311)) (lf 8389501035) (lf 963857187447791646)) (node (node (lf 1400995) (lf 9298167918430513791028) (lf 1400995) (lf 1400995)) (node (lf 7969930299079227113608) (lf 7969930278730879074340) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2056435) (lf 6346391613663047041048)))) (node (node (node (node (lf 1597573) (lf 6715389545532692463640) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 9298077853035035983936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871693) (lf 1071971073677459524) (lf 130305886871693) (lf 130305886871693)) (lf 141304157438144)) (node (node (lf 13624254603) (lf 810742501396086828) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 1062939682415673380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 9076798001593970114710) (lf 3350935)) (node (node (lf 86321931657349) (lf 7084369466302363254814) (lf 86321931657349) (lf 86321931657349)) (node (lf 105565532881048) (lf 140753864188020) (lf 105565532881048) (lf 105565532881048)) (lf 123709890961617) (lf 3359103)) (node (node (lf 101715094462601) (lf 1008916279237279788) (lf 101715094462601) (lf 101715094462601)) (node (lf 11806208975238779568160) (lf 936838887815544864) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16040902830) (lf 109964250415148))) (node (node (node (lf 4630814725) (lf 900818891721572376) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856059404) (lf 1130533257969762312) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 794705) (lf 140753462034520) (lf 794705) (lf 794705)) (lf 3178761)) (node (node (lf 13758472325) (lf 109963243651124) (lf 13758472325) (lf 13758472325)) (node (lf 9002857885867424759972) (lf 1130533261190987832) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1008925627905540248) (lf 3293511)) (node (node (lf 47832447049751) (lf 95669054717996) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 140746615422984) (lf 1564851) (lf 1564851)) (lf 1990887) (lf 918817891968114712)) (node (node (lf 1286299) (lf 900825490267832366) (lf 1286299) (lf 1286299)) (node (lf 1663171) (lf 1062957271447273504) (lf 1663171) (lf 1663171)) (lf 16443547829) (lf 109964250579008))) (node (node (node (lf 4764803079) (lf 918844285347528728) (lf 4764803079) (lf 4764803079)) (node (lf 34637770711055) (lf 1130494775867523092) (lf 34637770711055) (lf 34637770711055)) (lf 16443449493) (lf 3359007)) (node (node (lf 11745222791) (lf 963882480913006668) (lf 11745222791) (lf 11745222791)) (node (lf 135802505339063) (lf 1130522267014070342) (lf 135802505339063) (lf 135802505339063)) (lf 2056395) (lf 3391835)) (node (node (lf 118208171532423) (lf 13423345728) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107757) (lf 140753461411852) (lf 8389107757) (lf 8389107757)) (lf 16040911047) (lf 112163273539660)) (node (node (lf 999903581552459926) (lf 7896026217641687826484) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035945575395639430) (lf 1108004263508508704) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 974965) (lf 10470227992))) (node (node (node (lf 1122313) (lf 109961767256094) (lf 1122313) (lf 1122313)) (node (lf 1581229) (lf 138001997414432) (lf 1581229) (lf 1581229)) (lf 12617969311018801217558) (lf 3391789)) (node (node (lf 10134659219) (lf 7084324430306089467934) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 138004682965080) (lf 3825655861) (lf 3825655861)) (lf 16980353181) (lf 3457393)) (node (node (lf 31337759301641) (lf 6715425585324827770924) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228309039) (lf 1107966880112705556) (lf 4228309039) (lf 4228309039)) (lf 8389500973) (lf 13087637548)) (node (node (lf 1315075282931302404) (lf 8265006136212335362102) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 630859) (lf 9076734923155465437220) (lf 630859) (lf 630859)) (lf 1711436585662906428) (lf 900806797093486616)))) (node (node (node (node (lf 1204363) (lf 7895981166252251250712) (lf 1204363) (lf 1204363)) (node (lf 3020251147) (lf 1008918480139583564) (lf 3020251147) (lf 3020251147)) (node (lf 8117504253868195217548) (lf 1071986466974695494) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3162371)) (node (node (lf 1155085) (lf 918828892453175340) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 1130504672680280102) (lf 99517816152213) (lf 99517816152213)) (lf 5973401625) (lf 3506497)) (node (node (lf 10268876933) (lf 7527136360068471586846) (lf 10268876933) (lf 10268876933)) (node (lf 499739) (lf 666607513789169672) (lf 499739) (lf 499739)) (lf 1013431976714764496) (lf 3473791)) (node (node (lf 119307280490633) (lf 9298077842039919706156) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197744825) (lf 130853024088096) (lf 141300197744825) (lf 141300197744825)) (lf 1990771) (lf 1135001675037114412))) (node (node (node (lf 13221568645) (lf 9297969744653746339864) (lf 13221568645) (lf 13221568645)) (node (lf 15906218155) (lf 140754333794312) (lf 15906218155) (lf 15906218155)) (node (lf 15101206733) (lf 9076897092324469669996) (lf 15101206733) (lf 15101206733)) (lf 3293449)) (node (node (lf 95118293049477) (lf 864791194482769974) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424645268) (lf 140754334187576) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1558296054108602394) (lf 3457357)) (node (node (lf 87421443301523) (lf 138550008840236) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466539) (lf 9076861008551869251592) (lf 1466539) (lf 1466539)) (lf 1925315) (lf 107212988186654)) (node (node (lf 846763051944411276) (lf 9298023799943902789678) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13758963909) (lf 972886377069330464) (lf 13758963909) (lf 13758963909)) (lf 7986896951) (lf 112163608428611))) (node (node (node (lf 2617434119) (lf 7896125281440327368728) (lf 2617434119) (lf 2617434119)) (node (lf 16040452267) (lf 1130522263658627092) (lf 16040452267) (lf 16040452267)) (lf 1098999269854691476) (lf 3211553)) (node (node (lf 14026924173) (lf 1135024764311535702) (lf 14026924173) (lf 14026924173)) (node (lf 100617327796375) (lf 1130537660177088582) (lf 100617327796375) (lf 100617327796375)) (lf 6510321741) (lf 3375457)) (node (node (lf 7896026205551489900690) (lf 138551351017536) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16980123837) (lf 140747018076174) (lf 16980123837) (lf 16980123837)) (lf 15503777959) (lf 123158389817440)) (node (node (lf 53328528793625) (lf 8265006135112823734324) (lf 53328528793625) (lf 53328528793625)) (node (lf 119311039013063) (lf 135255903092768) (lf 119311039013063) (lf 119311039013063)) (lf 974905) (lf 819740904289386520))) (node (node (node (lf 1188963496369373188) (lf 1134993977985957918) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3557187603) (lf 138004547862560) (lf 3557187603) (lf 3557187603)) (lf 119311441748167) (lf 3408175)) (node (node (lf 14161207443) (lf 8264916051025648255006) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542169) (lf 130857722667116) (lf 35737953542169) (lf 35737953542169)) (lf 1843297) (lf 3408249)) (node (node (lf 48930482233365) (lf 7896017206044386557996) (lf 48930482233365) (lf 48930482233365)) (node (lf 516143) (lf 9076861015148939018260) (lf 516143) (lf 516143)) (lf 139104127590573) (lf 13087801408)) (node (node (lf 810742502000967812) (lf 1008916279908368438) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1053954476615417994) (lf 9076861025044543668262) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 141304224653533) (lf 9297870665461944008728))))) (node (node (node (node (node (lf 90117) (lf 13423018008) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 9298122883533751631926) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 1071975470918729784) (lf 59928551661581) (lf 59928551661581)) (lf 25636552766)) (node (node (lf 10268778629) (lf 12886179904) (lf 10268778629) (lf 10268778629)) (node (lf 1482805) (lf 135250333057056) (lf 1482805) (lf 1482805)) (lf 135804250415255) (lf 3424565)) (node (node (lf 10182836929063844724740) (lf 7527055295275178770462) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107974297) (lf 140754334613612) (lf 101717107974297) (lf 101717107974297)) (lf 12986944727638820388896) (lf 3375485)) (node (node (lf 48930482233353) (lf 8264961094718503436332) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819292335) (lf 1107967979624333334) (lf 12819292335) (lf 12819292335)) (lf 1135037413930401964) (lf 13691805772))) (node (node (node (lf 872488965) (lf 900815593186639896) (lf 872488965) (lf 872488965)) (node (lf 11745452171) (lf 9298122895628379537484) (lf 11745452171) (lf 11745452171)) (node (lf 5436399631) (lf 9003074071839315427408) (lf 5436399631) (lf 5436399631)) (lf 3326211)) (node (node (lf 1207006484530044932) (lf 819750800162471982) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 134702859493557) (lf 1130533259983028262) (lf 134702859493557) (lf 134702859493557)) (lf 123709622509769) (lf 3227973)) (node (node (lf 12147925125) (lf 1008916278297755678) (lf 12147925125) (lf 12147925125)) (node (lf 417819) (lf 6789077433839769534472) (lf 417819) (lf 417819)) (lf 1594336947366019106) (lf 711652308504789016)) (node (node (lf 972878684850667668) (lf 7896017207143898185774) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1153027620231151800) (lf 130854232195104) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7852679221) (lf 109964250480692))) (node (node (node (lf 13221666949) (lf 8264961083723387158552) (lf 13221666949) (lf 13221666949)) (node (lf 12684992653) (lf 1130533258238197772) (lf 12684992653) (lf 12684992653)) (lf 1761491) (lf 3211535)) (node (node (lf 3154239499) (lf 109964048957504) (lf 3154239499) (lf 3154239499)) (node (lf 65424633159703) (lf 1062957274601717828) (lf 65424633159703) (lf 65424633159703)) (lf 1810587) (lf 3490127)) (node (node (lf 118208171548823) (lf 105565196386356) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224227824150015983770) (lf 130851279208460) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16443613413) (lf 107214061928494)) (node (node (lf 1302559) (lf 8265060175009817395246) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 1062963868517138464) (lf 1630279) (lf 1630279)) (lf 135805995245751) (lf 138551888470140))) (node (node (node (lf 13355786375) (lf 9298167903037351002136) (lf 13355786375) (lf 13355786375)) (node (lf 16040452239) (lf 137998775877654) (lf 16040452239) (lf 16040452239)) (lf 48934106587207) (lf 3326245)) (node (node (lf 1712269) (lf 13423067166) (lf 1712269) (lf 1712269)) (node (lf 9076653869361651925142) (lf 1130533262801600592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16980386013) (lf 3539297)) (node (node (lf 18143619768341) (lf 117661435084876) (lf 18143619768341) (lf 18143619768341)) (node (lf 16980091053) (lf 9076861011850404134926) (lf 16980091053) (lf 16980091053)) (lf 16040943787) (lf 109961766527006)) (node (node (lf 319523) (lf 8265060178308352278580) (lf 319523) (lf 319523)) (node (lf 119310502109321) (lf 7674674287159932289060) (lf 119310502109321) (lf 119310502109321)) (lf 729145) (lf 1008892088639291416)))) (node (node (node (node (lf 1106053) (lf 138548666662936) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 1135017070146060352) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114947084) (lf 140753461772344) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 141304224555201)) (node (node (lf 1006739467) (lf 15033663584) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864357) (lf 1130504672546062372) (lf 64325255864357) (lf 64325255864357)) (lf 9076798002144061571222) (lf 3359035)) (node (node (lf 99516339626131) (lf 7527082316872943042590) (lf 99516339626131) (lf 99516339626131)) (node (lf 864792845495992472) (lf 17181818907) (lf 864792845495992472) (lf 864792845495992472)) (lf 123710025179345) (lf 3473789)) (node (node (lf 84122774184073) (lf 8265006130714777223212) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 1153022669743390742) (lf 1581121) (lf 1581121)) (lf 131407344877742) (lf 16912449603))) (node (node (node (lf 4630618117) (lf 9297942723055982067736) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 1130504670667014152) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 140753461968976) (lf 1712209) (lf 1712209)) (lf 3482023)) (node (node (lf 95118293049483) (lf 963865988238589998) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702859460773) (lf 1130517868027969592) (lf 134702859460773) (lf 134702859460773)) (lf 15101272217) (lf 3162439)) (node (node (lf 30238650343447) (lf 9298077834343338311710) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548459) (lf 972852292208558088) (lf 1548459) (lf 1548459)) (lf 1876163) (lf 864774695835664408)) (node (node (lf 1269787) (lf 900819992709611566) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 891820483057057824) (lf 680003) (lf 680003)) (lf 16980549861) (lf 1135006070465912884))) (node (node (node (lf 1006706695) (lf 7896071238244798824472) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 140754333843470) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14161584277) (lf 3211543)) (node (node (lf 10671480971) (lf 1135012669683630144) (lf 10671480971) (lf 10671480971)) (node (lf 135802102669491) (lf 1130538759554515012) (lf 135802102669491) (lf 135802102669491)) (lf 1826971) (lf 3424599)) (node (node (lf 100615985488019) (lf 138550545711156) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389140541) (lf 1153035863212032012) (lf 8389140541) (lf 8389140541)) (lf 16443547813) (lf 13423050819)) (node (node (lf 10551816850382935736334) (lf 7084369478396991160372) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 963880284776317062) (lf 1062968266563715104) (lf 963880284776317062) (lf 963880284776317062)) (lf 1112522164304265398) (lf 1135019269370642508))) (node (node (node (lf 11208417415) (lf 810734804814692382) (lf 11208417415) (lf 11208417415)) (node (lf 12953444525) (lf 140754333909014) (lf 12953444525) (lf 12953444525)) (lf 65426781003847) (lf 3309863)) (node (node (lf 3422724115) (lf 6420241643651337650206) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 140754334384208) (lf 1515577) (lf 1515577)) (lf 1810589) (lf 3285391)) (node (node (lf 18143619768329) (lf 6641611587432091074604) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362592303) (lf 1153003977911222292) (lf 4362592303) (lf 4362592303)) (lf 7315742797) (lf 1008893184392585246)) (node (node (lf 1466531) (lf 900825490804703286) (lf 1466531) (lf 1466531)) (node (lf 936859236700815496) (lf 8707800041680603316260) (lf 936859236700815496) (lf 936859236700815496)) (lf 2056427) (lf 6420178589958019465240)))) (node (node (node (node (lf 1138823) (lf 7084324427007554584600) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 8265105220901695832128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 1153035866970128452) (lf 130306155323589) (lf 130306155323589)) (lf 141304157438144)) (node (node (lf 11476787339) (lf 819749700650844204) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740197) (lf 1130537657895387172) (lf 101716973740197) (lf 101716973740197)) (lf 1777753) (lf 3375425)) (node (node (lf 99516339658901) (lf 900819991635869726) (lf 99516339658901) (lf 99516339658901)) (node (lf 516157) (lf 140754334679156) (lf 516157) (lf 516157)) (lf 141302345474265) (lf 3383707)) (node (node (lf 119307280507017) (lf 1135017068803883052) (lf 119307280507017) (lf 119307280507017)) (node (lf 1441187619047702560) (lf 130852889853984) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 131407344877742) (lf 918828892922937388))) (node (node (node (lf 9463472261) (lf 7527082313574408159256) (lf 9463472261) (lf 9463472261)) (node (lf 11068532865973856010252) (lf 130851010732040) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6510223437) (lf 9076897081329353392216) (lf 6510223437) (lf 6510223437)) (lf 3211529)) (node (node (lf 11611119757) (lf 918833290499686452) (lf 11611119757) (lf 11611119757)) (node (lf 9002857885867424759956) (lf 138004682702904) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 761939) (lf 3342663)) (node (node (lf 84022336846697872777953286) (lf 13423181868) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564843) (lf 7674584199774221926408) (lf 1564843) (lf 1564843)) (lf 1892547) (lf 963853888912908312)) (node (node (lf 1302683) (lf 7527136368864564609070) (lf 1302683) (lf 1302683)) (node (lf 1728707) (lf 130855037599776) (lf 1728707) (lf 1728707)) (lf 1135041812513980596) (lf 918839882200670272))) (node (node (node (lf 1543626759) (lf 963880281621315608) (lf 1543626759) (lf 1543626759)) (node (lf 1360121175480811534) (lf 1130504671472320532) (lf 1360121175480811534) (lf 1360121175480811534)) (lf 16443285653) (lf 3440927)) (node (node (lf 11745353871) (lf 1008918477186793548) (lf 11745353871) (lf 11745353871)) (node (lf 101717107859607) (lf 1062958374113345606) (lf 101717107859607) (lf 101717107859607)) (lf 1663131) (lf 3490139)) (node (node (lf 118209782210711) (lf 112163071557696) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559221) (lf 828740400520101902) (lf 12953559221) (lf 12953559221)) (lf 16040911015) (lf 117658213859395)) (node (node (lf 999903581552459918) (lf 9297978767246163886132) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 114912455614661) (lf 140751984590880) (lf 114912455614661) (lf 114912455614661)) (lf 7986913369) (lf 774704908015599640))) (node (node (node (lf 1188963496369373188) (lf 918821195871780894) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12886327468) (lf 114359611818016) (lf 12886327468) (lf 12886327468)) (lf 12618104419557713788950) (lf 3440941)) (node (node (lf 12013707411) (lf 900814494077648926) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 1130537661385048152) (lf 35737953558553) (lf 35737953558553)) (lf 15101321431) (lf 3482023)) (node (node (lf 48929945346057) (lf 7084360466799689891884) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309023) (lf 7674584206371291693076) (lf 4228309023) (lf 4228309023)) (lf 7315497005) (lf 11678277678)) (node (node (lf 1315079680977813508) (lf 9298023804341949300790) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 15772262603) (lf 1153035864822644772) (lf 15772262603) (lf 15772262603)) (lf 1711436585126035516) (lf 7526983234382605828120)))) (node (node (node (node (lf 1597579) (lf 8264916047727113371672) (lf 1597579) (lf 1597579)) (node (lf 7181017131) (lf 1135019269706186828) (lf 7181017131) (lf 7181017131)) (node (lf 8707800064226900869260) (lf 9076861042636729712710) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3187075)) (node (node (lf 1206988890263601156) (lf 963864888726962220) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 134702322573477) (lf 1130511269750145062) (lf 134702322573477) (lf 134702322573477)) (lf 6510288921) (lf 3522881)) (node (node (lf 12147957909) (lf 7896071241543333707806) (lf 12147957909) (lf 12147957909)) (node (lf 516147) (lf 6789068426640514777096) (lf 516147) (lf 516147)) (lf 1153045214564942040) (lf 3506559)) (node (node (lf 119309428007061) (lf 9298122878036193493036) (lf 119309428007061) (lf 119309428007061)) (node (lf 17248559295) (lf 1107976775717404704) (lf 17248559295) (lf 17248559295)) (lf 16577896691) (lf 1135014320024813612))) (node (node (node (lf 10000375941) (lf 7084369463003828371480) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 137998104789004) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206729) (lf 1153056760375722092) (lf 15101206729) (lf 15101206729)) (lf 3326217)) (node (node (lf 112710479093893) (lf 109963377868854) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 1130512371275055172) (lf 1499191) (lf 1499191)) (lf 1827037) (lf 3490125)) (node (node (lf 100615582834835) (lf 13423198254) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056371) (lf 140753461379080) (lf 2056371) (lf 2056371)) (lf 1925283) (lf 1335452)) (node (node (lf 990878240020267148) (lf 918844286823923758) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840344261) (lf 130855171833888) (lf 125907840344261) (lf 125907840344261)) (lf 974935) (lf 112163609403468))) (node (node (node (lf 4764917767) (lf 8265060162915189489688) (lf 4764917767) (lf 4764917767)) (node (lf 12819226791) (lf 1062934734143586324) (lf 12819226791) (lf 12819226791)) (lf 1098997070428668052) (lf 3244321)) (node (node (lf 1171593) (lf 1135030261869674592) (lf 1171593) (lf 1171593)) (node (lf 105015642742935) (lf 1130538759688732742) (lf 105015642742935) (lf 105015642742935)) (lf 8389402717) (lf 3408225)) (node (node (lf 7896026202252887867526) (lf 13691846732) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 7674584203072756809742) (lf 12685058221) (lf 12685058221)) (lf 1925227) (lf 138548935098435)) (node (node (lf 53330676293663) (lf 9298023803242437673012) (lf 53330676293663) (lf 53330676293663)) (node (lf 114912455614601) (lf 17181818912) (lf 114912455614601) (lf 114912455614601)) (lf 7986683961) (lf 864776900563173400))) (node (node (node (lf 145137145552902) (lf 11544002604) (lf 145137145552902) (lf 145137145552902)) (node (lf 12282405043) (lf 15973179424) (lf 12282405043) (lf 12282405043)) (lf 122610110881991) (lf 3457327)) (node (node (lf 7748434236364146507923) (lf 9297933719155262193694) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 138004683128940) (lf 4362543157) (lf 4362543157)) (lf 53332555800657) (lf 3424633)) (node (node (lf 31337759285257) (lf 9297969755648862617644) (lf 31337759285257) (lf 31337759285257)) (node (lf 516127) (lf 828744798566613014) (lf 516127) (lf 516127)) (lf 139104127393965) (lf 1638563)) (node (node (lf 1026919682631049378) (lf 1135017069474971702) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1679437) (lf 7969930289725995352120) (lf 1679437) (lf 1679437)) (lf 9445872513900345000124) (lf 94568200896536))))) (node (node (node (node (node (lf 155653) (lf 112160387203096) (lf 155653) (lf 155653)) (node (lf 1324083581831888902) (lf 918844288031883328) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 100344827939109294114947140) (lf 9002983986652628320312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 25636552766)) (node (node (lf 13490004101) (lf 1638556) (lf 13490004101) (lf 13490004101)) (node (lf 29140480991253) (lf 138005219033120) (lf 29140480991253) (lf 29140480991253)) (lf 135804116066455) (lf 3408183)) (node (node (lf 86321931657363) (lf 7895990176750040891422) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288719513) (lf 138005085798516) (lf 106115288719513) (lf 106115288719513)) (lf 1585320401323098144) (lf 3391869)) (node (node (lf 48932092911641) (lf 900825490133614636) (lf 48932092911641) (lf 48932092911641)) (node (lf 12819292319) (lf 140747554947094) (lf 12819292319) (lf 12819292319)) (lf 9298226494919463764140) (lf 15033172035))) (node (node (node (lf 1409359877) (lf 7527055291976643887128) (lf 1409359877) (lf 1409359877)) (node (lf 15772016811) (lf 9298167931624653324364) (lf 15772016811) (lf 15772016811)) (node (lf 183623811153990) (lf 9076861048134287851600) (lf 183623811153990) (lf 183623811153990)) (lf 3350935)) (node (node (lf 10537246859) (lf 864786796436258862) (lf 10537246859) (lf 10537246859)) (node (lf 101716973625493) (lf 140754334040102) (lf 101716973625493) (lf 101716973625493)) (lf 123709622509721) (lf 3260741)) (node (node (lf 6641530511650192507012) (lf 1135017067864358942) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11584834534455200006170) (lf 7969669054559328321544) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1892581) (lf 10939990040)) (node (node (lf 7969822186296669536392) (lf 8264952088618760306734) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 565315) (lf 1098979471933243424) (lf 565315) (lf 565315)) (lf 8389566517) (lf 918833285130903604))) (node (node (node (lf 13221798021) (lf 9297978751853001097240) (lf 13221798021) (lf 13221798021)) (node (lf 15906349229) (lf 1130537656284774412) (lf 15906349229) (lf 15906349229)) (lf 1728659) (lf 3391763)) (node (node (lf 3154239495) (lf 918839887569453120) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407855638) (lf 1130533261996294212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827027) (lf 3539279)) (node (node (lf 100615582834823) (lf 13423247412) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548349) (lf 1107962482066194444) (lf 1548349) (lf 1548349)) (lf 15906676933) (lf 107214464581684)) (node (node (lf 18144022421519) (lf 9298077843139431333934) (lf 18144022421519) (lf 18144022421519)) (node (lf 1468220762288046086) (lf 130855843004448) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 135805928259798) (lf 963882476215304259))) (node (node (node (lf 10134610055) (lf 10604478494) (lf 10134610055) (lf 10134610055)) (node (lf 96218744414351) (lf 1130494776001740822) (lf 96218744414351) (lf 96218744414351)) (lf 65426915254343) (lf 3162407)) (node (node (lf 1712265) (lf 112160789856286) (lf 1712265) (lf 1712265)) (node (lf 9076626847213796245654) (lf 138004682899536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101304989) (lf 3162467)) (node (node (lf 13745439023113) (lf 123158993305676) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091037) (lf 675621310113693716) (lf 16980091037) (lf 16980091037)) (lf 9224444023324234301610) (lf 109964250300446)) (node (node (lf 1351843) (lf 9298077846437966217268) (lf 1351843) (lf 1351843)) (node (lf 119311039013001) (lf 7674728330355460833316) (lf 119311039013001) (lf 119311039013001)) (lf 1693418338862694456) (lf 1134992878205894680)))) (node (node (node (node (lf 1138821) (lf 6420241640352802766872) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652258) (lf 7896125303430559924288) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100344827939107644646129676) (lf 9076897063737167347768) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17249042656)) (node (node (lf 9597722763) (lf 16912711804) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864341) (lf 936838892849070116) (lf 64325255864341) (lf 64325255864341)) (lf 9076770979996205891734) (lf 3391803)) (node (node (lf 10537312403) (lf 7896017198347805163550) (lf 10537312403) (lf 10537312403)) (node (lf 101717040857240) (lf 17181925614) (lf 101717040857240) (lf 101717040857240)) (lf 141302345490649) (lf 3506557)) (node (node (lf 101715094462613) (lf 9298023798844391161900) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356228129) (lf 1071975468637028374) (lf 35738356228129) (lf 35738356228129)) (lf 131407344877742) (lf 810742501865848876))) (node (node (node (lf 2483200005) (lf 6715425574329711493144) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856059428) (lf 1130512367248523272) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 6510223437) (lf 9076861052532334362712) (lf 6510223437) (lf 6510223437)) (lf 3547567)) (node (node (lf 10537246853) (lf 1135002774078980142) (lf 10537246853) (lf 10537246853)) (node (lf 134702322458773) (lf 1130522266074546232) (lf 134702322458773) (lf 134702322458773)) (lf 14564270233) (lf 3211591)) (node (node (lf 47830836387863) (lf 9298122870339612098590) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548443) (lf 130851010773000) (lf 1548443) (lf 1548443)) (lf 1876131) (lf 109961363873816)) (node (node (lf 253979) (lf 7527091332868290822190) (lf 253979) (lf 253979)) (node (lf 1614019) (lf 936856480001851424) (lf 1614019) (lf 1614019)) (lf 139104664461493) (lf 864791188510081078))) (node (node (node (lf 1543577607) (lf 8265006119719660945432) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 137998641659924) (lf 1433647) (lf 1433647)) (lf 16443449541) (lf 3277079)) (node (node (lf 11745222795) (lf 123158725361760) (lf 11745222795) (lf 11745222795)) (node (lf 105015777091751) (lf 140754334285892) (lf 105015777091751) (lf 105015777091751)) (lf 1728715) (lf 3490135)) (node (node (lf 118208171532435) (lf 13423263798) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 1153040261258608652) (lf 4094074925) (lf 4094074925)) (lf 15369543845) (lf 13423370396)) (node (node (lf 855771350710796430) (lf 900819993112264756) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1035937878814244998) (lf 130856379940896) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 135805122822326) (lf 1135024762163740739))) (node (node (node (lf 13355901063) (lf 819742004069449758) (lf 13355901063) (lf 13355901063)) (node (lf 1433773) (lf 137999849668640) (lf 1433773) (lf 1433773)) (lf 65426780905495) (lf 3326247)) (node (node (lf 5570207763) (lf 6641602572536254922782) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 1062968269717995608) (lf 35737953558581) (lf 35737953558581)) (lf 16980353229) (lf 3375473)) (node (node (lf 31338296188951) (lf 7084333445201925619756) (lf 31338296188951) (lf 31338296188951)) (node (lf 4362592287) (lf 828743699054985236) (lf 4362592287) (lf 4362592287)) (lf 68726792478765) (lf 1134993975838007326)) (node (node (lf 1351717) (lf 7527136373262611120182) (lf 1351717) (lf 1351717)) (node (lf 972891882211819656) (lf 1071971071529975844) (lf 972891882211819656) (lf 972891882211819656)) (lf 2072701) (lf 6641539518842936737816)))) (node (node (node (node (lf 1204359) (lf 900814493674995736) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 9298122889031309770816) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 9076861041537218084932) (lf 130305886822541) (lf 130305886822541)) (lf 17248813248)) (node (node (lf 13624270987) (lf 864785696924631084) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 1130538757407031332) (lf 101716973740181) (lf 101716973740181)) (lf 6510288983) (lf 3408193)) (node (node (lf 10537345173) (lf 7527091324072197799966) (lf 10537345173) (lf 10537345173)) (node (lf 499763) (lf 140754334695542) (lf 499763) (lf 499763)) (lf 141302345474257) (lf 3408255)) (node (node (lf 119309428007063) (lf 7896125292435443646508) (lf 119309428007063) (lf 119309428007063)) (node (lf 1441187619047669792) (lf 1107975676205760544) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 893009) (lf 918841537910636588))) (node (node (node (lf 10000343173) (lf 7896017195049270280216) (lf 10000343173) (lf 10000343173)) (node (lf 11611234469) (lf 138004682309640) (lf 11611234469) (lf 11611234469)) (node (lf 123709085556937) (lf 1108016366055506028) (lf 123709085556937) (lf 123709085556937)) (lf 3227913)) (node (node (lf 13758603405) (lf 963869286773473332) (lf 13758603405) (lf 13758603405)) (node (lf 9002839869819446395028) (lf 1130537659237564472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 761931) (lf 3375437)) (node (node (lf 84023517438318590189256710) (lf 112161729380396) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564827) (lf 7969822176946659196936) (lf 1564827) (lf 1564827)) (lf 1892515) (lf 1134990677303123992)) (node (node (lf 1269907) (lf 7896071250339426730030) (lf 1269907) (lf 1269907)) (node (lf 1459208065340948484) (lf 1107993268392067104) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 2023543) (lf 963875879145463872))) (node (node (node (lf 2617368583) (lf 1008916277895102488) (lf 2617368583) (lf 2617368583)) (node (lf 11745452199) (lf 1130512368053829652) (lf 11745452199) (lf 11745452199)) (lf 1098999269854691524) (lf 3473695)) (node (node (lf 783713206178758790) (lf 1135019266753396812) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669479) (lf 1130533262130511942) (lf 135802102669479) (lf 135802102669479)) (lf 9224371956932425629850) (lf 3539291)) (node (node (lf 6715326495144419672198) (lf 117660629778496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559213) (lf 130851413426190) (lf 12953559213) (lf 12953559213)) (lf 16577781959) (lf 117660831678550)) (node (node (lf 8191210140077751713934) (lf 900825490670485556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 119310502125765) (lf 130857722282016) (lf 119310502125765) (lf 119310502125765)) (lf 7986913337) (lf 783712107270357016))) (node (node (node (lf 1188963496369373188) (lf 963857192145567774) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466419) (lf 138002668584992) (lf 1466419) (lf 1466419)) (lf 12618104419557713690646) (lf 3457325)) (node (node (lf 14161191059) (lf 7527046288075924013086) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 1130538760896692312) (lf 4362543159) (lf 4362543159)) (lf 15101321375) (lf 3252619)) (node (node (lf 18143619751945) (lf 900818893063749676) (lf 18143619751945) (lf 18143619751945)) (node (lf 516151) (lf 7969822183543728963604) (lf 516151) (lf 516151)) (lf 68726792233005) (lf 12215148598)) (node (node (lf 99517413499013) (lf 918844287360794678) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980235) (lf 9076861023945032040484) (lf 13758980235) (lf 13758980235)) (lf 141304224719085) (lf 7895918115857467949080)))) (node (node (node (node (lf 1597587) (lf 9297933715856727310360) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 1008923977697722454) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 140753461887046) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3195139)) (node (node (lf 1207006482449645572) (lf 1008900885000749100) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 134702322573461) (lf 1130512369261789222) (lf 134702322573461) (lf 134702322573461)) (lf 15101272279) (lf 3547567)) (node (node (lf 99516339626117) (lf 8265006123018195828766) (lf 99516339626117) (lf 99516339626117)) (node (lf 516139) (lf 7969660047360073564168) (lf 516139) (lf 516139)) (lf 1153045214564942032) (lf 3539327)) (node (node (lf 119309428007049) (lf 9298167914032467279916) (lf 119309428007049) (lf 119309428007049)) (node (lf 141300197728441) (lf 891813885987192864) (lf 141300197728441) (lf 141300197728441)) (lf 16443662515) (lf 109964250431534))) (node (node (node (lf 11074117765) (lf 900819991233216536) (lf 11074117765) (lf 11074117765)) (node (lf 12684992677) (lf 1130504670935449612) (lf 12684992677) (lf 12684992677)) (node (lf 123159329734856) (lf 140753864867956) (lf 123159329734856) (lf 123159329734856)) (lf 3195149)) (node (node (lf 112711552966797) (lf 918834390011314230) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772698647) (lf 1130517868833275972) (lf 31339772698647) (lf 31339772698647)) (lf 1810643) (lf 3359055)) (node (node (lf 118207768879251) (lf 112161863598126) (lf 118207768879251) (lf 118207768879251)) (node (lf 1400987) (lf 882782497342226444) (lf 1400987) (lf 1400987)) (lf 1990851) (lf 94568469520428)) (node (node (lf 990895282651873428) (lf 963880283097710638) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13490495621) (lf 1107994367903711264) (lf 13490495621) (lf 13490495621)) (lf 974903) (lf 117661166649411))) (node (node (node (lf 4765048839) (lf 9298077831044803428376) (lf 4765048839) (lf 4765048839)) (node (lf 11745419407) (lf 1130533258775068692) (lf 11745419407) (lf 11745419407)) (lf 1098999269451923604) (lf 3178789)) (node (node (lf 14026924169) (lf 94568603549726) (lf 14026924169) (lf 14026924169)) (node (lf 135801968320663) (lf 140754334302278) (lf 135801968320663) (lf 135801968320663)) (lf 8389369933) (lf 3473761)) (node (node (lf 7896026205551489900678) (lf 14362935382) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058205) (lf 1071971070053580814) (lf 12685058205) (lf 12685058205)) (lf 16040960235) (lf 138551552606332)) (node (node (lf 53330676293657) (lf 918844287226576948) (lf 53330676293657) (lf 53330676293657)) (node (lf 119310502125705) (lf 1108019656671526944) (lf 119310502125705) (lf 119310502125705)) (lf 958553) (lf 109961633005592))) (node (node (node (lf 145137145552900) (lf 11678220334) (lf 145137145552900) (lf 145137145552900)) (node (lf 12148170899) (lf 16846274592) (lf 12148170899) (lf 12148170899)) (lf 135804653084887) (lf 3506479)) (node (node (lf 1220629) (lf 6641611579735509680158) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 1099008061853302892) (lf 3825639449) (lf 3825639449)) (lf 53332555800609) (lf 3449251)) (node (node (lf 48929945329673) (lf 7084369473998944649260) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575607) (lf 891795194289324054) (lf 12953575607) (lf 12953575607)) (lf 1135037413930598604) (lf 1638467)) (node (node (lf 1026915284114751620) (lf 7896125297933001785398) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162629) (lf 8707800052675719594040) (lf 59928820162629) (lf 59928820162629)) (lf 9445872513899808129212) (lf 98966247473176))))) (node (node (node (node (node (lf 155659) (lf 117657945423896) (lf 155659) (lf 155659)) (node (lf 1324087979878400006) (lf 963880284305670208) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 100344237589254090412032012) (lf 9076770962947600744504) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3129406)) (node (node (lf 13490135177) (lf 13691486284) (lf 13490135177) (lf 13490135177)) (node (lf 64324987412517) (lf 17181138976) (lf 64324987412517) (lf 64324987412517)) (lf 9076798002144061571270) (lf 3424567)) (node (node (lf 99516071190675) (lf 8264925058224903012382) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703129) (lf 135255903092763) (lf 106115288703129) (lf 106115288703129)) (lf 1585320401323032608) (lf 3416479)) (node (node (lf 48932092846089) (lf 7527136367765052981292) (lf 48932092846089) (lf 48932092846089)) (node (lf 12819226783) (lf 7674584207470803320854) (lf 12819226783) (lf 12819226783)) (lf 1135037413527748780) (lf 15033983072))) (node (node (node (lf 2483101701) (lf 7895990173451506008088) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 9298167937122211463254) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 183623811153934) (lf 1153051260938453072) (lf 183623811153934) (lf 183623811153934)) (lf 3416479)) (node (node (lf 11610988683) (lf 109962840997934) (lf 11610988683) (lf 11610988683)) (node (lf 134702591025317) (lf 1130511270958104632) (lf 134702591025317) (lf 134702591025317)) (lf 119311441666201) (lf 3293509)) (node (node (lf 1237015) (lf 7896125284738862252062) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 1153003977105915912) (lf 1564861) (lf 1564861)) (lf 1925349) (lf 13087473688)) (node (node (lf 972878684850667656) (lf 9297969756748374245422) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 581699) (lf 1107986671322202144) (lf 581699) (lf 581699)) (lf 16980549875) (lf 963869282075697204))) (node (node (node (lf 7231862348606289805445) (lf 900825488791437336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906218125) (lf 140754333827084) (lf 15906218125) (lf 15906218125)) (lf 14430134419) (lf 3195157)) (node (node (lf 3154370575) (lf 963875883843240000) (lf 3154370575) (lf 3154370575)) (node (lf 101717107957927) (lf 138004682801220) (lf 101717107957927) (lf 101717107957927)) (lf 1827019) (lf 3359063)) (node (node (lf 118207768879239) (lf 112162266251316) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575925) (lf 7674584201973245181964) (lf 4362575925) (lf 4362575925)) (lf 15906676901) (lf 105563585798208)) (node (node (lf 10551816850933027127318) (lf 8265105211006091182126) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 118210990497927) (lf 1107999865461932064) (lf 118210990497927) (lf 118210990497927)) (lf 135805928259766) (lf 1135019267223158860))) (node (node (node (lf 11208351879) (lf 774706007795662878) (lf 11208351879) (lf 11208351879)) (node (lf 105015105872015) (lf 1062934734277804054) (lf 105015105872015) (lf 105015105872015)) (lf 48934106488855) (lf 3211559)) (node (node (lf 114358739894408) (lf 123155906297886) (lf 114358739894408) (lf 114358739894408)) (node (lf 9076653869361651826838) (lf 1130537660848177232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810637) (lf 3195235)) (node (node (lf 31337759301653) (lf 138552156323916) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564735) (lf 6789077440436839301140) (lf 1564735) (lf 1564735)) (lf 1941613) (lf 918821190502998046)) (node (node (lf 1368227) (lf 9298122882434240004148) (lf 1368227) (lf 1368227)) (node (lf 972891882211819716) (lf 7674737337554715590692) (lf 972891882211819716) (lf 972891882211819716)) (lf 2072827) (lf 86871619387416)))) (node (node (node (node (lf 1204357) (lf 6641602569237720039448) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 8265060184905422045248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114897932) (lf 1153056756886061112) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17249042624)) (node (node (lf 11476770955) (lf 783720903631814700) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 1130517866685792292) (lf 64324987297813) (lf 64324987297813)) (lf 9076798002144061472918) (lf 3522875)) (node (node (lf 12147925139) (lf 8264952079822667284510) (lf 12147925139) (lf 12147925139)) (node (lf 105565532897432) (lf 1130538762775740532) (lf 105565532897432) (lf 105565532897432)) (lf 141302345490641) (lf 3539325)) (node (node (lf 119307280507029) (lf 918844286689706028) (lf 119307280507029) (lf 119307280507029)) (node (lf 1441187619047702584) (lf 9076861016248450646038) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040935598) (lf 864785690951942188))) (node (node (node (lf 4630683653) (lf 7084360455804573614104) (lf 4630683653) (lf 4630683653)) (node (lf 11068532857727317475340) (lf 1062934733338279944) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 663629) (lf 1153051261475323992) (lf 663629) (lf 663629)) (lf 3383707)) (node (node (lf 11610988677) (lf 864790094971142196) (lf 11610988677) (lf 11610988677)) (node (lf 6936804533563976614036) (lf 1062950677531951160) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 123709622395033) (lf 3260743)) (node (node (lf 47832447000599) (lf 9298167906335885885470) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056381) (lf 1107960283042938888) (lf 2056381) (lf 2056381)) (lf 1925351) (lf 109964250251288)) (node (node (lf 221203) (lf 7896026214343152943150) (lf 221203) (lf 221203)) (node (lf 1630403) (lf 972885277557686304) (lf 1630403) (lf 1630403)) (lf 16980549813) (lf 109964048228416))) (node (node (node (lf 2617319431) (lf 9298023787849274884120) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 1130493676355878932) (lf 25841409253391) (lf 25841409253391)) (lf 14564237461) (lf 3424537)) (node (node (lf 10671480967) (lf 138551888150652) (lf 10671480967) (lf 10671480967)) (node (lf 105015777091735) (lf 1130517868967493702) (lf 105015777091735) (lf 105015777091735)) (lf 2056403) (lf 3359067)) (node (node (lf 100615985488007) (lf 123157516910646) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107765) (lf 9076861010750892507148) (lf 8389107765) (lf 8389107765)) (lf 16577847527) (lf 112160655638595)) (node (node (lf 999886538786652302) (lf 7527091336166825705524) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8486466154191170060422) (lf 1098997064119549984) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1112522164304265398) (lf 711654513232298008))) (node (node (node (lf 13356032135) (lf 864778000343236638) (lf 13356032135) (lf 13356032135)) (node (lf 1581231) (lf 138001057775648) (lf 1581231) (lf 1581231)) (lf 12618104419557713788998) (lf 3375405)) (node (node (lf 82814444134824463330082835) (lf 6715389548831227346974) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772813337) (lf 1130533263338471512) (lf 31339772813337) (lf 31339772813337)) (lf 14832738461) (lf 3408241)) (node (node (lf 48930482233367) (lf 7527055302971760164908) (lf 48930482233367) (lf 48930482233367)) (node (lf 532543) (lf 972858889278324756) (lf 532543) (lf 532543)) (lf 8389501005) (lf 11544059948)) (node (node (lf 29140078338053) (lf 7896071254737473241142) (lf 29140078338053) (lf 29140078338053)) (node (lf 972891882211803272) (lf 9002947946860493013028) (lf 972891882211803272) (lf 972891882211803272)) (lf 1711436585663037500) (lf 7084261376612771282968)))) (node (node (node (node (lf 1597575) (lf 7527046284777389129752) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 9298167925027583557696) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 1153040265150922822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 141304157438144)) (node (node (lf 7453250302387237781643) (lf 109962706780204) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025331) (lf 140754334023716) (lf 134702591025331) (lf 134702591025331)) (lf 53332287348761) (lf 3473729)) (node (node (lf 99516071190661) (lf 900825489194090526) (lf 99516071190661) (lf 99516071190661)) (node (lf 499755) (lf 5534689829625983565832) (lf 499755) (lf 499755)) (lf 141302345441489) (lf 3441023)) (node (node (lf 101715094446217) (lf 8265060173910305767468) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187618913452064) (lf 140748494503968) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 24696946768) (lf 963864884029186092))) (node (node (node (lf 11074084997) (lf 8264952076524132401176) (lf 11074084997) (lf 11074084997)) (node (lf 11611234445) (lf 1130538755527983112) (lf 11611234445) (lf 11611234445)) (node (lf 14027432137) (lf 140753462198380) (lf 14027432137) (lf 14027432137)) (lf 3260681)) (node (node (lf 13758734477) (lf 1135006072613863476) (lf 13758734477) (lf 13758734477)) (node (lf 9002857884217955877012) (lf 1130538758749208632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 761883) (lf 3391821)) (node (node (lf 84023517546404981246148614) (lf 123156845821996) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056383) (lf 1153022668803866632) (lf 2056383) (lf 2056383)) (lf 1990891) (lf 86871888125982)) (node (node (lf 1269899) (lf 8265006131814288850990) (lf 1269899) (lf 1269899)) (node (lf 178125514752004) (lf 140750642249760) (lf 178125514752004) (lf 178125514752004)) (lf 974963) (lf 1135012667535679552))) (node (node (node (lf 4764852231) (lf 1135017067461705752) (lf 4764852231) (lf 4764852231)) (node (lf 11745452175) (lf 1130517865612050452) (lf 11745452175) (lf 11745452175)) (lf 990910679371776148) (lf 3490079)) (node (node (lf 1171597) (lf 1008923974744932438) (lf 1171597) (lf 1171597)) (node (lf 135802102669463) (lf 138004682817606) (lf 135802102669463) (lf 135802102669463)) (lf 1810525) (lf 3318163)) (node (node (lf 7895918115861830975622) (lf 123158187999296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559197) (lf 1107963581577822222) (lf 12953559197) (lf 12953559197)) (lf 16577781927) (lf 123155772080195)) (node (node (lf 35736342749209) (lf 7527136372163099492404) (lf 35736342749209) (lf 35736342749209)) (node (lf 110514274869385) (lf 140753326932000) (lf 110514274869385) (lf 110514274869385)) (lf 974937) (lf 810733705034629144))) (node (node (node (lf 145136138895364) (lf 1008893188419354654) (lf 145136138895364) (lf 145136138895364)) (node (lf 3691421747) (lf 129752774836256) (lf 3691421747) (lf 3691421747)) (lf 12618104419007622332438) (lf 3359023)) (node (node (lf 12013723795) (lf 7895981169550786134046) (lf 12013723795) (lf 12013723795)) (node (lf 3825655833) (lf 140754334449752) (lf 3825655833) (lf 3825655833)) (lf 14967038111) (lf 3375481)) (node (node (lf 31338296188949) (lf 7527082324569524437036) (lf 31338296188949) (lf 31338296188949)) (node (lf 4228243487) (lf 1153022669609173012) (lf 4228243487) (lf 4228243487)) (lf 139104127639725) (lf 12886237248)) (node (node (lf 125906229436549) (lf 963880283634581558) (lf 125906229436549) (lf 125906229436549)) (node (lf 15772246155) (lf 140753461608484) (lf 15772246155) (lf 15772246155)) (lf 141304224719069) (lf 8264852997332330070040)))) (node (node (node (node (lf 7158066364012550996100) (lf 6641611576436974796824) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 1135030264822464608) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 9076770976141740277840) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3219847)) (node (node (lf 9887797121270128132100) (lf 1135001674567352364) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447589) (lf 1130522264866586662) (lf 103916265447589) (lf 103916265447589)) (lf 14564384969) (lf 3178821)) (node (node (lf 10537312389) (lf 9298023791147809767454) (lf 10537312389) (lf 10537312389)) (node (lf 516123) (lf 1153002877594271752) (lf 516123) (lf 516123)) (lf 1153045214564909264) (lf 85772108062744)) (node (node (lf 828746454143238280) (lf 7084360467899201519662) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17248559293) (lf 936849882931986464) (lf 17248559293) (lf 17248559293)) (lf 16577880275) (lf 864790088998453300))) (node (node (node (lf 13221601413) (lf 7527091320773662916632) (lf 13221601413) (lf 13221601413)) (node (lf 11611185293) (lf 1130517865075179532) (lf 11611185293) (lf 11611185293)) (node (lf 1728595) (lf 140753999085686) (lf 1728595) (lf 1728595)) (lf 3244301)) (node (node (lf 7527046286980775231620) (lf 963870386285101110) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424767508519) (lf 972885277557686299) (lf 65424767508519) (lf 65424767508519)) (lf 1810635) (lf 3408207)) (node (node (lf 87421443301511) (lf 123156980039726) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056363) (lf 936825693675978764) (lf 2056363) (lf 2056363)) (lf 1990819) (lf 107213927710764)) (node (node (lf 990895282651873420) (lf 1008916279371497518) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13758931077) (lf 140750776483872) (lf 13758931077) (lf 13758931077)) (lf 7986667575) (lf 117661167542358))) (node (node (node (lf 10134560903) (lf 8265105198911463276568) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 1130537656821645332) (lf 16040452263) (lf 16040452263)) (lf 1098999269854576788) (lf 3195173)) (node (node (lf 1712271) (lf 95668115193886) (lf 1712271) (lf 1712271)) (node (lf 7010591510958326464662) (lf 1130522267685158992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1843421) (lf 3490145)) (node (node (lf 7896026205551422750854) (lf 15034024032) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091061) (lf 1153040261392826382) (lf 16980091061) (lf 16980091061)) (lf 15906726091) (lf 774706001822973982)) (node (node (lf 1297071879269629976) (lf 1008916279774150708) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 119311039013061) (lf 140753998102560) (lf 119311039013061) (lf 119311039013061)) (lf 958521) (lf 918820096091717656))) (node (node (node (lf 10268778631) (lf 12080873524) (lf 10268778631) (lf 10268778631)) (node (lf 12282388627) (lf 138005084799008) (lf 12282388627) (lf 12282388627)) (lf 135804250415303) (lf 3522863)) (node (node (lf 29138736029715) (lf 6715398556030482104350) (lf 29138736029715) (lf 29138736029715)) (node (lf 4362543129) (lf 1130537662727225452) (lf 4362543129) (lf 4362543129)) (lf 53332287299617) (lf 3187075)) (node (node (lf 48932092846101) (lf 900819992575393836) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953575599) (lf 972859988789952534) (lf 12953575599) (lf 12953575599)) (lf 1135037413930598572) (lf 1638595)) (node (node (lf 1026919682161262724) (lf 8265060179407863906358) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388872717) (lf 9076734934150581715000) (lf 44535388872717) (lf 44535388872717)) (lf 9335178535360133824700) (lf 100065759117336))))))
set_option maxRecDepth 524288 in
private def p22145 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x360e36b866a9b0305840ce819717d22dcc23380e9026916660f183a517da35fc333866d0e021a4437386a10d660ed41e28d710ad611845f885230a9e16642e24d7f83c6081c6bb820505762fc4126854f0e2214dc2c9448f874a0eda246c48d098a123a66ac06f19a935f61d2805b08da35ee6b88d73026d00160268137000a01e26bcc16b172135de1618d689aeb178c2ee8be305522fba09ac3a7078a04d46b9c3cd0d5d35c623683c49adf1b5c31c4d6d8326017c04442e78aaa018c1e742e585ca0cc4173405380a6022c0044d6983c635a26b5c00b02ad34d60f182051a6a01e26b4c059040d0f261d783c8879b1bac32642b980d20f3215ac2b906520ad26b3c4df1acb13cc28c4cb580de32d26b1c14309ee122a6b0c11509d611625d0c34b068e0d244bd415d82b22db40be8ba082b305ec0c38b6e802b057400a81589abf079401e81f89abb0db46804d5b81e204922c3c4df095214622c1c5870a4e160a6acc70b0ceb1bcc33a4d578c1e147a100c54d040135562cd85b29aa7166c2a485b29aa3138c3074d4f85a20b2c1a14213870a0e1c1094d498ae21bba35fc0f102ad19c635b87070d7d17366a486708b93179c30845318b9214c42e64d498e0e1c5207cc1b301f2135234ec10d1a9114862ab82128a3f148425d851e8d1f1c74192869d0d1d35361628d4b8e2e1a1e37e86869a9313ac1cb4d478b8e171416e84889a8b0b5c24441bf836206fa6a1c4f50a310a5614a81249a8307a410f801e9a5f34bc03d43998732185215fc2bf040d30ce12f8c0d8aa61632603cc0d0bbe17746034c0d981a178c6194d3f8aa2162269ec3a700ba0f1269dc2630b1d34e613d83429a6f081c69acc6d0c6134ce03b865f8cbe34c638086329a5f1aac37f86309a5b2b9c2e88ae894bf2ad41448a5e8b3f15042f4859f09a934ae1d381e30cca1aac10385bf078934a6218888a9a4f0bdc17f89ea8cbb002432e86ff0c31349625486168e0b0dac1c746278e0a189c36d85048df71c242f286298c521bea2f7c34b0bdd348e32e8d218dfe1aaa312c6250d51347e15f894c83e307840f84d1d918621c40eb87dc96cf05d40b5818116cd346e1a785ee9a2b150c2fa8d150afd34661d283b49a2f08e41a14d158c1e09ac2c74d138b5e17ea688c3f109b2101a687c14309ee0752638c38518e1340668085049a1b139c1dc84189a1706b41b9812b038d34260d68377018e07225ffc36b17fd169e2d585a70a81341e2dd86009a0b0d442ba85f29a07141c680c393081f1b7c370869883a306cc0e84409881212d42074cff89ba15bc3774cfd88e61b2c32945fd89da17f267dc431185533e62f385fb0bfa166c2a18540800f001c00283ff013933de0f280370a960a9c0ff461f8012187630f861c87a301b41e84cf58a0e33ce3038cf198a61b62327c6fd0c9d0f461d784850aaa0f4266fc3af19bd33be2aa859b05ae172a60fc27b05c12ffe1a5839297f7307c5fd85d717fd307e2f185d9183d33b6078815a99c30ebc6704ceb875a0794022801e99d3110c26a46478e02191a673c54d008a0f02672c7010cbd338e2cd85ca99c312041ec83ca99bf12041ec83ce99bb03cc1a1466388fe172a12dc6250cc5025e0db809684ab096c12a834299b70ebc1e54cd9875e0f3266ac3af19a9332600c815e8ca3332432846558c561952633c6d90a0d1b0663386c099af15742c44cd58ab20f32669c5570421334607b8154999f03c40aa4ccd886a1462665c3610379332638986d8998f047c086801e8233042408c801e998b14dc2d941bd89d606f2661c4e708ad33061d783d0997f32c42834cbd875e15641e84caf836232ba31fc6f50c7d32b60d88cac8d7b1c4c35e4cbb8d4a1bac3244cb98bce17f265bc7010d4132d62ac82108d8f1c4c363462b8c561b02659c7070ce132c662e86da8d9b1b8436646cb8c521b2a344c6cd0dc21a22655c1b1195532be2778cad86ae06fa353c6a70dae1982623c4ef188d32ae2788365037d32a62d2834f0be1329e2ae857e994b314c30246ed8dda165a651c5dd0bbe2e825d2cba50bc62f3a650c5310a6e1622388c54f0b8d1bb638887130dd91bc631586f0993f181464ecc530e05326e1c783150589326617d838e992f0dbc1a482fb192b1a6c3034c938692313a648c2e9067209a2647c1e903d60d0a645c36f19160e42646c1490341322e62486069913179c1b1857b0bfd31d61b48c74990f31e41c84c8586960d244c940f981f20742340c7070d01320e1d883b309a932062b88c7a98ff15c41184c7d8696233a63dc2fb0b4a0e3c2f78c7998ba1a5263bc35d02260e5a63ac277058931ce08d81a898e306cc0a081d098df1974636c6ff0cc9164662483948b1f163c29785908d371c741c7862d8c5a1a6a33fc62d0cfd31ae1c7862f8d2618bc38886e498d316f430146e58b7a180230dc61b0dca148a633c6f30e3131963038c6384a61c6433dc6f30cf519de389867698c303c400f41d38366074a62fc44308b11bbe2cb85f30dde3176383870498b71a4c62cc7130ca1315e0d6837b0c0e072462ac71b0caf1b8432b4c538e261c42628c4b5084d313e1b78c4d8c0e312e1c98c498e221c4c3494c47836202f41b081be988b10c42834c4386ca13c40dec1b1022a06f21cbc1b103790e561cb8313072931060d6836d038d) (ReplayFast.packedGroup 6 0x37321bfc3a705760b5c5c38467026e35cc1e2425787420c3a09ac19317d204d45f08b7317ce0e9c1bf8b8704ae2fbc2e88bf117e600140ce8b7307420c3c18882cb056e16645f283e301c236c22ccc02f197636aa2b5c005080603845a343b78a9e171212bc44d17ca00bc002819d100611345f2859904ae2faa1bfcb73000a2fa41088be5005e0e9c1bf83c50d5a1c04002821117ca0e9c1db437f88c20dfc0028be9033a36e43ff437f857616fc6d9421180720f8c6b641358326001403082bf17e215ac0028193033a018415f8bf103ce2dcc5f38a8f151a17445f7844d17ca08445c380e908da04d46be82bb04160c341878353052e0dfc1a18b9104ca36f2108c00500c2079c16982108327064c12a42078bc62fa20c9cbe316e62f9c0028637170e064c31c8be50cca2f840f185d917e219a410382bb1b1919a601783a70cce1c041dbc6a1076d19960028637170e017c5f18dd70c9b079c16e8cd28c73001422683e31b7518de5f18b7317ce0014074864d17e218dc5f080610aae18e2326c3a71af518e60f38dc1041d18de1d38d2b0bbe199c5f78701089a1a845f2802f076d15ae2eb8be8842308442a98bec857f079c6cd400596660afc5f0804f057e2f8431c856b000a2fa459984610bae17745f88bef090a2e1c31b8b7308a62f940148d7e857f18e415f80051bda2fa231bc59b0c6e0aec38846398ad611840028be916662f9c1d38051078a1ab435587010dfe1a8431885dd17de37a45b984531b2e2f922b5c2bf000a2fa459985d70bba2fc45f7859b0ad62e1c16b87108ad7175c5f885dd17de0f545f0804f02e615ac6f4807916e600a42298be48ad70f545f0863b0c721a4436b86b30cd635a415d8ce30aaa2f9c2adc3a71bcd0f562ab82d519c50afe00282559bca2fa203ec06f19790016599807d08c20afc23f8bf109022e1c2ec8be3151e2a342e88bf317de09545f08d770586199433486ff0dd618c43268d79000909561d081e700de156465a820f058e095415184a1062101f615f8b330d62378c1ea8b330ab62fc42e88bef08a201f22adc3d5057e36445c3806d0d622ccc16b8d8b1be90f5615f8d91170e01b43588b330c6618e469787010dae2f8437386a10cd6078c10382bb19da2dcc01283d517e216e42e88bf317de156c2268be48ab70e941da852307f6156c2b58beb0a8637421eac5551b9e0f542478be49b232ccc6c88d791be9364631c86d70cd634bc5f08d771bb635a2697c6330e021a8415f83af166601bc2ac83cf07aa36645f246b197c61ac415f4d2b83c636b2358c5d917e215546c842bf96662f9c02882bf074e34ac23083c50d561bfc3188d9d0d621b5c3358d2f090637d45f885d117de2fcc1d08dc317c2078c10382bb1b3e0c2a697cb8716662f9c69584611af234ba049c561012534be1d38b3300a234ba6cec1610336369a69bc35f068534ae5f382bf1b3a2e1c0ca8d3717e22ccc02885d117e62fbc1d08dc317c234ac37f86311bea2e440ba8da49b870b4c1874d9d9a6e2fc45f382bf166601441d38d7108da1aac37f86311af201e4403802503362dca69bcbe7057e34dc16b85309b1733b46ce4d3797ce0afc6e18be1170e2ccc6bc8b871bea18e436b866b1bb235a215fcbe31bde2f8469b8b87057e120c6eb42bf9bde2f845f18b3300a2362c31c8df10dae2fc433582be9b172f8c5998d8b1beb00045994df183c618e436b866b040e0aec6f8854f17d934de59980511a6d37be5f18dd7074e2ccc0288def08c20f1435586ff0c622f8c2418df5170d37be5f18dd71bde2f8a6fac171000137ce16e8df08a4301ac0f382dd0a4137c62ef85cb0b362fba6f7c5571b23177c6c84637809a37a431b81369bc3079c6f04ded83ce32d416a8deb8bae2fc26f4c02502fa01e26f3c467078937962f18be29bc7013c6f181e717c1378e027804d17c22e1c6f0c2d31969377e04884d49bbb0b5c6c64ddb97e2376615d85309b37155c6cd4dd78bb22fc26eac5570b89374e2af84d480fb2dcc012807d00f137462fa857c826f03a40b481369b27065c6c94dcf875e01b424283ce9b9b036c5ad4dcb803203526e4c1991b2700d4044468b8e261a2c19246378c9a1bac31b4d819b2636026e3c2590ac616326c3cd8701cd371629b85c49b870b542984d7b88da0b046bd4dc184be2fb26dfc59b0b8d117e0f38cb488b7116c25e845e9b7b07145ad4dbb96e62f8c5f782b5051a20c26dcc2d70b762fc26dbc16f172136d65b98163172136ce2988bf09b632a343ee8daf89d606ea6d6c2bd040d10561d6803f08290a861508310857f078c15f4cbb99760eda6d5c28305422dcc07481029b5314cc29a801e9b07360c3584415882a0f026d3c079004a2dca692c3a705760b5c6c78b870cda119c34886b30789095e6928bf28127095c11c8093044d34961d08d249b4b11445b94d17848a345a6d1c7010dce148a692c5f51a4936860f382109b3f0aa46cecb7300fb05d45c8407b8aba1602000c07b000201f26cdc2d5042133b60c68cec9b330e946cbc029076d365611283429a6334c43504d93838a2e426c8cbef0b3617126c7c1e3040d363624185309a6f078c0b882bd1a6e01ea6c5c18117211c463888bec9a5f34bc1e24d8988c214c26bfc17300f218e436b866b1afe2fb26c3c243046e0d0a6c2ccb70d59)) (q (ReplayFast.packedGroup 6 0x2f9e2ac820e97cb08d41a14be3805e0a240f94be184f60e0c1714ba5816e106a5c8c11b18bd2e1e09e80fa96e7017c0c8808896b7131428c425b8d52096c0f94b478a9a07fa301c68f0c05080e2a681fc800f036c5b180e5184a108c60d8007040603842b58884966708fc0fe4a8f874230ea172c229047e07c45fa420381b62d8c01a8203171e062c1728c1b01ca108c61242e580be0394044800781b60f5c00382e48407080c0728c248407036c5b182030846306a101c42b01b6080c172cbf900c230d2101c06304060f5c00342038406049c6c98c0905ca0af2342c031091d001e5b18c15184a03840038b4e850b18cc3188ce518da07cc0f882051b1e0d34142821706e20c9434282c48843013c6f4441b883612fc210413381e204cc35f455b80b6156a11dc23b0ac20152546c5050bfe1b6a429c557041d200e112854080ab023c113400987fa3462003c59b0012001c3514009874a01540f180088e270cac0df47118592056a383c55119810026045802b00111aee08780fa8b3700ac35d43b78b360eda380c1dd12451bfe1ab83968dfb0e040e646f584fa03ea379c27f01f5002600486ba8dd736141e246e989ce115c373c4cd08311b86263851880c3018435042bd857a253236fc4f5039d1b5e0318cda8dab0fd404b46d387063242003c63f000d0026004869e8da332dc24746cf892a126c42946c39b06121235dc3ff1a311ae62a282568d6f029400f46b199420eda355c4f503a51a9627281ba8d43097c2a9820e84cf156413346918aae351a346c04f1a691a0e0ed8d5c8cdb157468a466986a231fa32dcca317490a561d38d70830303cc14a415983020562326c5e71a25192e2168d10839306b40e441f383c207ca324c2ed18e9072e0d681ca838f06b40e3420983c608221e2c3a7078908160f182048c331b8430c46458dc21b7a320c6e10d8518f637086ba8bf71a442fd463b8d2218ea2fec6d70bf918e637986b88c6f1bf434145ff8e0e17fa192c707064903be38380ee8c4b1c1c35b461d8e261872311c6f50cb51886380863c80131bfc00445238dd2148a25cc6d50971187636784b88c331b4c25c45ff8da212e2192c68d064903be32280ee8013186400445fd8c4200222fdc6230011166629b857e8ad706c46d745658aa20f222b1c49d1acd121602e8d8e85730ebc15c421383ce084a100c1e504010fe60d98d0e879f179c2fe43cb80da33821e0c06d19bd03ee0da80fa844f07a4113420f83ce083a106c1e704190e761d883f8858f076c62041b9836206e20ddc1b1037507060d881c083ff07940ff41fb83ca07ea0fec1e503f9082e0f3820a857f17ac2b242818bce17ea133c3af079d07ae0f5828083f307940fc41cf8366073a0eac1b303a907360d981cc84cb179c2ff4257875a0f0212ac06b0c9904d62aa8dce812707a40494101875a339a029c4ed1911001612a810117ce04d402e8be103ce015c5ad800500a6017c5468a8f04ae2f8c169820b01a6099c1328cd106860c341a9830e84af014c0808be7026a01741638be084ab04045f3813500ba2f84029800503220b1c5f142078272007a080c00500a6017c1d7810117d20f7424083ca8267032c00f410180a6178c2eb85dd17c62fc45f7848519dd014e002805300c22e1c099805b17ce156466c810117c600145c3813300b62f9c1ee820682670954080c257000a04045f4805300c22e1c02d813317cd095e002810117d2014c0308135026715641ee8cd88203001402982bf1bd501661eb8cd880a72e1c5f0825700a62fa46db8b8717c2095c02c8b730ac6014c1ce8be880b3016409a800502660f5c5f280e9076a00bc35286eb0c9204022b1c005010e04ca20ac063198104ce02c813500a62fa4002806319b215546f54053800a016409a806307ba014c0028d931b69014e0028dcd000a016409a819917e20b0c0f18005033a04d41ee80631b2602240708b73004200e45c88b4701d22f940e283a50266014c30e864a84af2f8c1038b8717c22f8c02c8135000a06646eb425584ae09521dac02f091d095e5c38005026a018c1ee8257033a37240708b731722058c6d8437f80c60b9e2a88cd884af001409a819917e217645f1419987ba0ebc23f82e6826b066409a816106fe2f8c1da8be90bae2fc45f982d704ad0ed61bf8be3033204d40b08be7074e00145478a8d0b322dcc1088be5005e37745f885d117e62fbc1d0830f06220b3c16482a30686038406d8b4716b62fb404582590ac609cc68a822917d6026c2b586410c4a0ed21bfc199026a2f9c2f185df05ee2fa45f7844d17ca0b1c5f0837f1b1e19a45b942c78bc60b1c5f44199826a2e1c6da813502c20e740cc8be8873b178c6ba8be30c6e2fca0ccc13502c22a3c546837f17c618e45f88bf307420664187831104f60b441a18bed0a9e371a150c545082906661ce82a0826b2f9c002813503322fa42f185d717c62fc45f98197057e2f846928256857f018415f4199826a00140cc837f17c6166431c8bf117e60e8418782d1170e001454680db16b62e440e681c50fcd1996348866c8c7317445f98bef055218de1d083108b33001402f845117de17445f882d7090633b21bfc5df08a22fba163c5d917e2155c2418df283270b1c1a1413597ce00145b98193026a175c5f88bf306fe095c0c88b871b02) (q (ReplayFast.packedGroup 6 0x261468983f1085a341426c870b0c72102c04c8df9822a15aa682c4d91a0937061ae8dc09bef13646698d04806700cc4424df385f60bd44e64de3822a115a69bc573190310bc6cb40339046320427281bd022a12ac1b281a90376378c01980b5098a35846ae8456897318b425c4c81990237d46f9828311c60dec175882306aa230c69b86e5190a1a6a6fac4e518ed37ce640828305d6208c471835509c6351c1bd88c3112e34dc1a48c6a9a8f044c6f84c819046238c1aa8d47190137be05a8caa9a8f37bc1758c43112e22c41a68d469be30d941cb4def9886230a6f6cc490c0937ae2558d569bcf10e46ab4c819046238c1aa8c8109ca12ac6ab811501c606ea6f2c0b50375378e307851a9903230c1b68ba1112e22c464088ce9a9b1b942de8d4c9bbb13cc25285189b7b138c6de4ddb86ae06f26ecc4db1951375e3228dd188621402304c37b0b821822411cdcb1045373e1a983070745372e6e581bd110937362b98a1a9b970d5c4424c6386ee318a6e3c3770c0d370608981b89b6b151c0fe4db388661bb25fcc37707e2031c5fc4da7818e19fe129867f084d208e47183551b6a208c0ec835712be139459c8da70ace32bc6d9898f0ade264c6dec60b197136ce27283570ae215cc6d9860b143536ee26e8db99b0617ca6d3c35511c636d441181d912be0d5c2728b39072e32bc6d3860b06f6181c38a8c5d12c2256c49983511b6f13742f94da784de163c61b8da70b0536d647183551b69208e40a837b04de318c4114db586f6225c13788a718c7181c10b80c718c518a62f286290c091826098860918aa072a33ec67d04a536ce2b385710ae632e405a8a1a841701ac10541fb8a8e07ea33ec6570cf9305626f8c149a37169468d4db183f6152c2a38264995f02d46574daf89b215cc2198c608463085c118467386ca32e231bc5711b2d0c8626e8d04863b0d241908695071e0c7418d8231052218dc339432199661a041904dad8ae6365a6d5c3491b49369e140845101c6147a190c23106420a4203dc54300f5365e1b786ec9ae70e3c349870198a634921aac3551ae60e2c6cb8d1d0fe234543804da586de32526cbc3551b2d367e1b58c949b3b049c2394d9b86de0e3a6cbcccb10e1364e2dd8d9186de18126b9c35504e2245a69ac6cd08e50d561aa82711ae634d26c6c37b1a49362e21c84e10a3135e60578d789b071c0c6c0cc531aff0dec3034d7d885e35ee1bd86ec9af3029c00f4d739ae622126bbc439016e15ec6704d7386aa34546b94d758d2a0e3a6b9c1db199621526b8c38f1ad331e42f94d6797e210126a5c5c1058a352c3024ced86c233b2384c34f0e1135762a482569a8f0db464a4d1586c2345269bcd1d11760c0c4584d35908e332c4614d2f88721462695c44501f534962dd86049a2b13945c74d139186076c4664d11818e072a384c2910c6e1c242f84d0f88861222677c0b3195533b605981b899cf16ec2de89f699c70fc42134ce18dc2107266fc11b0565334e3868cd18c8a14021aac16103ae07641388d1d06aa139450446ed8dda181a1aac355171e34721aac35506c2347265ec4f518e1180e2e082770c05306e1c38c1a997712542844cb586f6181462a81c8994715541e44ca18d82109264fc3f118fd2fe65fc8426992331746544c7f8c0e1b042134c6187e2102a620c121072d30ee1c080df0d5530e664e85f08c5318a438b463d8c7a1c6a61ac4e50dfd30b62e08604984b131422a4c1589e6305260dc0d30d55305624e851a98130dd42de8c9f19512fe632a81ca8cff19fc36246cd8d9a1c6a5f8c63d0e192fbe2a581fa97c70e7426a4b8f816606fa5bcc0430d712d8e02081f8969f049c2da82e2967313946564a8f89ca06fa344c06d19b519e61be83050745197e0c586be8c8f05ec5f1865f0001187e0328c6085cb09ec69b41eb81e607aa127c0651b96057a102c0270c6618c46728c6d03e207cc102834d042e093a128c4f703a1001e0038c3504c63092127c04f040a363c13b8371064a19e4129410380d20b9a04dc0250da237a2003c00716722d8c025809b182a00a403b8633196e31fa075c027009618cc3188ce518da07c40f982051b1e09dc1a6824f04a21a2c33782308137026c2298c3917de113c04dc09b1812040c0758c148207026c604800716722de40128b63009605ec039c6d100e503b62a6804503f903ae2ef85e317e230e204dcc3b0742026c6208bf9000e2ce45b1804b16f203ac61684210c6231b4102824d0c66339401280e705ca09ca04dc00716722de40128c4117f203ac61684210c662d8c025863118da08141268621151e038c5a7808b013608a413940eb98822fe40038b39004a2d8c02580770c6618c43238c6d1b1e0aec07580e902ca30ec1d080ed05060c22076c0071672009408140eb96c6001c59c8025009631045fc80770c6231b410281e305d6124c6c7825101d6306c61a8551171e01b42408cc081d7009402580770c62348431983a7078a030c30f80e901da03ac162868908e5322627b81d298ff001c6cc8b388b3b16740f542ad8082152c15681fe98eb00a403c4c41986a097c612c58f18692fd60118bf3809601da5f8c44d185911ee15381fe88f311ec23c84d497df17746164bed854a07fa5f5c27b05c52fa624786a90c7601da368c6d10c650a7e11e829f03f1) (ReplayFast.packedGroup 6 0x5440e8480386720cac19e88029c5b041c00f4e2b85620acc02081fc9c5315c44cb4e2789ba234a6f4c4e7077237a422a467d9a120ddc33e4e25823638826dec22304d1200e647880306852f966de82b685270d6c1498be4882b0fbc20a83e69c470ee420b4e21877212b422d4e19824207025f4c4eb17d1321e1b48c869c1b18b41c84de3895a378a700c62d072537fe1c28342966700f45994c4186ba31026f6c131038d37a62668416817b0d6c09080bd038136de2b78db69b7b0ce412542998532092a6d4c3790dd902560d880949aef138c6bb4d3386f2181a1aac44306a91c462168e00835f03dc38840ef835e03ba616c375185931ee0188d188cbf017c32f4b8f86c22e3a620c4eb18810a5602d8294980f0e043554c05869631ea14ecc070ba217642eb8c0481e70a740794cfd86b236f267bc4f11bfd099e0378266840301141004ceb8702215a65fc4d90866141a637c4310dd92fa61cb81bf011a331a5f3c62d17fd2c061bd860495fb0dbc2dd8ded15a52bb60598dc095c312540988473058e12cc1194ad385fe0e52561ccfd038d2abe1ae81bc954304b40e34a918a0a33c43024a7789660dbc2dd8d350c09299e0a0838505bd296e0e98032949313bc0df43cf8af60f3a2cec5c915d5084e10981d081e703cc2ce4a4180be03c40c5815a945f145c30646d1851e07ca06ac06501a91a9e01886a6898700c426146a7891e0a3c12d40eb836206cc019843b01d5130e68c86a703e111ee0ed87ce878b32fc2f94157807a055a124c5f5040b0e843074203808a01ca0dbc04108b506ae06a80e682af151c12481fc81d703ac0aac74903b61d62075c1b103661ce203ac03700e709046da40239c1a03ac5708075145e0f6c56983e515da06d40d980230d3e34842ad85d714ce2c042f1805f155e0b5c0c881548047008c56180730d0a2a4203ac023158601cc54880310da201d4569805100462b0c0398a91006201da03ac023158601cc54880311c1a03ac57083d915da01d40ab8079030629da0abc0731522008c56180310da101d60758ae100960f12039c023158638340758ae100e6002c0108037008228bc52d815715a60f64576817d076a1aa431d842100ea2a840258be704ba29220abc0730042008c561848f00e600dc51780510082296c010800b036a06cc34f86a91a4218ec709846100ea05840b2815714cd01ce0758ae11c1a01cc51783e515da081470680eb15c201cc51783e515da33dc101407380462b0c0f28e0d01d62b840da81b7005206ac56983af07b2007c576804900da299c0b9807287ab152c23d43c581be29220d5c023158601440148be8804703ac570802301c62902011c0eb15c238341f08a2f07be2bb41e28a5b02fa06ac548854d008a06dc0da8ceb00460f4c5698051036601e43188c6d1a42384c2ad85dd08c2299c57e806b1542121415d847b035200521e2c0eb15c238341ef8aed0bba114c57e41ab81d62b8470683e1145e008c1ef8aed035608162ee8afc835706ac2298a5a8407178c55741ab81d62b8470683e1145e0f4c569805107be2bb40d58de90c6217742f185d71a422bf45578b011c26156c230828507aa2a820f3cc6f03e103ae2618a491c4a34cc1028a41007e03ac1eb80631b5103ae1028a411a6600fc1d684c31492080c54881ab145e009c02583c503ce2a840758076878b130c1e241e7836a06dc0f3806f003d34ce1018a91158600c42618a49040a29040708a2f00962fa266cc03115f334cc0f844c3840a035c5204203840a29042158202878b38945244203847e00f426981b1098606dc05f8203082d081657c8a49040a38645504205840a33645178af9149210ac26984c3013210740da81b1036e0f146758ac307fe221a1e2c023009e01dc3188d2118da06c40d9806900ca2b4c5338485078a04c4432420599b228bc0118af903562a447108aa1009e081403b4e2195f2292470cc25d1c41336657c80db14912be60da81b71c4628bc2118af915a60ebc2a8806319b2021470c801e9c4b108c5694e2380e2030404c842b01cd36a66d48cd89c4306dc0d9806701a9387e62d83909c3b01bc5f34e1b8cea1a5a685c6e518aa342a70cc1b10e7534c66988d18998b33142bf4e17988a360436c4e158086356a709c0510789384616a85c6882715141ef841304ad383e028818700f136a60da81b71b5138360d9803314ed382e23f82e29c130db41c8464d89d20d7c3264e078a8a150c22a409589d6025404684d5065e06fa702ccab007637c20a8c14d02a2007a701c443093e115a700c4d918c137f63728cf10a0937ee1c284f702a6074268ec38502820732632c4f70286073a42bc4f702860742428c37918c9208e1c2814f03991a96328850888170724119c6510a0908be1198317045d0d562508de28067238c6fe81d70066208c68e8dfb08160db41aa88150d4a380442846a58692139421c80b519562a3c352885706ba20c463d85670836107422786e09c0338046408dfc9c0300cc1aa88e31bfa075c2b988149bff0d941404dfd904625426fdc1d903b6211a205ca0903ae2152019c82311c60d54019840a8ce713c43394df189e237c2205c40b03b6257a689c3490461102e689840b140a341605a8df88817344c4c2840b0aea34126a3c4f11a8d102e689840b1a0b310c505440b9412)))) (q (q (ReplayFast.packedGroup 6 0x3b962f585e9075e3b92773c44f1dcd375624185e91ba93cc62f4855508fe1712797cad91e5b17745684ead8ba2001a6f9c5e90bce37ca6c4c6311a42362469e4df3854e3ab2361c5e90b8a171c23082bb0d85349e2dd8b14907b349c41e82f5108d27566f989eb05e22752795c5bb0d871b0c69e4f2982f631d2565c5eb09a20d0426484c115962aec1d7859e9e4317640034a2f8bce28bc7904f1b88063462587c5eb1a7d173e1d785eb0bd207942a0854b161e173c23f85e90992133c2e3848a956f3c6c55b8b0f8bbe2c3a78dc5d91e353c9e57485d9155521de23d87e310ee075c4644f259572176458a4f199e3a3c645564f238bc62b42790c5d90bae2ab278fc5eb0bd207941d6854d0a812c262ec8b089e3b178c2eb8ab69e37174455a4f198bb22bd2703c3591c0d0f16219856f078932161ab81b88dcf139c373845c98fb321468a8c7c8bab0dbc26d85d48cfb031c33e4f1786a215c41e241c989b6072278ac1d100653c4e27a838103a13c4605a841a9e1f0aec63684849e1b009c03b4f0b847e03b2755c3571d553c262b989389e0f126c2844e2f870238ba782c12b06e608ca703c60b0501317e26f849d18bd374e703857d0bd6374a749c2771d2517561a5850515221b6c3718c5d0c5a393c2ea839099bf09ec1818cde9e071bec7274f01869615c46b48e749dff165c37886dc9dfb0e4420785089df70bb41c74d4b8a12103c6a54ef999e21422652c5bb068e32946a54ef7868e0bec6b94ef589f218541e7468f842e1a3c6994ef3892a14120e5c37b039511d62dd84749de30de45484e21823638826f1c4eb1bc5383e0138e0e8d7f075c35f4e6386ae398a71ec1091c79389e26d8e268da300b43684285805a0a12099c06502652b862df8ae0878b136c1e249a986ea26a2390c73903b21c82776ceed10c933ce67985049ddf126c3f44eed83b21f42775c3510be13ba6190889483eb07d476140138026002c05f4b87820e2e1a773c44d05651afe1b68aa080d701ac35f46518ca2141a772c5590a81095612a84869dc717cc62e836f1ae93b861af82649dbf0dbc6814edd8a12103c1ca4b3f88062cfa76dc4f104c93b6625683ec87770fac1d683bb0a813b5e1b78cf49dab136c26c89669da7136c4674e1986ba386213ec44504f937fe0d98dfe9da338e41cb4e6d869639b25c3c447170d3b3e62d8e749d9b32c42f845218b7a22fa109c5570a42084a35dc0b1003d09f613e86ba970f09f45c34ecb86da0e4a764c4db09b22352763c88303b62192716c03b1c593b1646281db10e511ee23d8ec510de11ee0ee847a9d8b07643ed4ec3822e011a4c7c403131d3b061a4834b113d194632881c6846708cc0e34ebf8286129c2444ebd89b613644954ebb89b613645084eb998f20e52524c0b514913ade1b681c98a0e19440e44eb586d62ffc73a88fa9d6713ac5c74d7386de35ca2e6c2310b9a34ca742ce85195101ee67b807b0ce53ac66998c9d1b6d0c9613b83249d5f357c5b181b89d5b152c2d9435589d60d52755c4eb037d3aa605c811103713a9e2748cb8992b0d2464a40bb89de044405d469b8d3630b2752cc790e09180e10b86029c5f13dc7174ea3868e313a737c099195530162b88c04817702ec0dd4e29868e0e4a512c34b0be5167e2aa859e864b085c1a68324850f0dec7378d24845b32cc1928287045926767148a250ae62672714c56f1c510f3e1b183ce9d430d8c1a14e9f8a8e15f274ec3bf008d3a6e17782c49d3314d429d85889d2f0d1c6a54ca5994a1a4a74ac34f1b6d3a4e0978cc49a970dbc6a54153870a054a6a5c2fb0721180e1b88602998b0dd46a54a678a863312033cd1d0282019c5334ded86e637b25a3c045168d3a461d983ad08a93a3e1b786069d1b0d241164e2b86be38ac1324e8b86be16bc2748264994b0dbc6524e899ce600dc1574e878b062f5a6dec5330a9e36f400f4e85896611ca741c34b189d172e29b852f0b953a0624f844319870ee46614e7f8a8615fa0fbc1f7056939ce1578e7303f936562f58d949cfb110c24f8e7b89ce0ee422a4e79829e052c00f4ce989ce33a2689cd131ce91b36366846e9cef39843494e7586920e4a5a7c37b18b2314c5a74e73855e152c1594e7180da056a6ffc27b1bfd19f610b867c9c570ac42a38e2a9cdf1c6c32b8aa09cdb0dbc1c94e6198a634ca129c37904a507561c081d282a713dc0a981d480cf019c17148539cc2214c1714e6b899e130422b4e698c2a1932733c615197138de71b8956901320244ab4c6986e231a2732c5330a721622731c381074538fe1bd8e3f1afd398613d82de9cbf074403281d29cbb0d6c08e80b90371396e3818e5998a630b272bc61117a502f627580bc80cf155c033820e9cab0dec61681311c7d394e1bc8d249ca318341d1405f80be056a13ac275056d38662758e189c9f0d2c2f845c98b922a22726c3491139392e2c78bda9c93046c15a462f86de0bd43174d139c36344a67ccc8319f1391e30a8ba89c4316bc7104e458666092a721c36f0c5f18bc1c84e41807e115a71fcc55038d2d3e5808b4f038d081e09f82069c7b04e46954d618942110c6b04e3b8772380a71cc10b023a007a71bc2ff05ea210a4a7c2f5129d388e2738e229c6b0db417f8e1f154138ce15a80ed08b5202617f88089c630dac1b689069c5f) (q (ReplayFast.packedGroup 6 0x107428c84f30801107629c85330e9a139423e841d0b122f1223ec5390a660ebc2c48bba883b0ec41d9847d083a135223ec4f508d31d942118c5688cb105429c8533083a0f942c48bda883b14e4299858914f910560d8874d0876132c2c343e587620ecc287851509a90f5e23e83e4859b0b345398a7507ae2f22200c533075a10521f2c5330a7a17121ebc5130a1a320a1e9c36f07210f061d683af07cd0ede2008bb0859b145c54385170a1614445448c8283270b340c943b58a4a14bc2c042c1809a0b021a0c051004e2be2160c02702e201e2156c5af19bd0a9e1a8857109b617ca0fcc1f916fa11a45de41f988ce11945c140e981d219720aac4df0a3101c6763888a8083055439c403789c6381a017c1f900e200dc56f802f168e178c55582a70bba2b9a01bc02f168e010415382c1006e3c2c16a4037805e2d1c02082ad054e0b0421c810107a60f8478f85e314a628ac5548f1d0aae2a6401b842085ab178c55c42c1808207e40178b47054e3c7c78c854f15e101060fc802f0a9a130426782c100821162160c1f91e6607e42ef82d515e507e60178b47065e0cec773802f168e0a9c0fc82c10c361baa160c0711a5907e60178f1f0a9e2a7c01780710bce299420e415795de178c55840dd87ae1b5a038c595005e3c7c101807115f62ac42a78f2080e3165401782031e3e01141ea8aff15f6153c756403d89f2183201bc6311e1e3622017c2c1005e0ebc01b80dd0bd617a40f2807102ae2b1401483ff148600f457d85510a82152c57f83411546013c11f81f900ee18cc65b83b50bbe29741528ab08683055c0178afb00df01bc350407181ba10ac5648071147a2b12038c037005201c406e842b06820fbc68c869f18da055c0178037076e2a8c0278d8f057616f43318006876f00bc0f28ee50a9616da1a0c0dd08562b244ad402f81ba10ac564802f068228f456a4341805e2aec06e842b006e01c41f58ac907fa256a01bc0dd005e00dc0ab859515a900de06e842b15920b0401b8a3d1461055e06e842b076d00de01781e50b3a00dc06e842b159239ac0ab85dd147a2bfa0abc3af0bd613441a084c9098207945778af30a8e17442cf8af4806f00dc06e842b1592132419b833b07ba06641e081571ada3c5422f83ff14c627d453682c31509055e01b84c9066e0f746b68f1514f2055c51d43c180c60f740cc80891ada067417142c18b2a0372102c5e70409037601780dd15762c3c56340dd8ad20b0401783e501ba28b455483c11e4503762f580dc87cb17ac1f280dd81ba34fc51a40dd89920cdc1ed837f01ba3cea1f2cdf3005e28b456c8f2d0783132419b8f4707ca3c5453842c18ad200bc1608ad7005200bc2f58add18662a741e08aa90bb22b6c2a7858b049a1a340c38f3915a10f060178df31e723cba160c569058237cc5878b05161a3ce42ee8af0858315a43c08b0f07b20cdc19d8ab30d620f0470582df14d2253416085ce8f032c3c57885e315651ac62aa8b088c3737cc7a085d71e8916de57f85d11e62001a2cecac50a8e2a9c5654569805e2b3c2b4802f159e0ebc2f584d10682132426081e50a96167c6f98f268ad32b9c2e885dd15d23cc456f43b7959228f2017c02f076e2b242f585e70ad23a7c5624569876e00bc2ca8abc876f167407e84c1099e0edc2a5845c876f0edc2ca83b7005e2b241d385eb0bd2179c0f28b33147e100c52b8ae512ce1e0c3c0869f0ad2150430d854f0b6e2ba21dbc59d01fa00bc56484c1099e11742a58df30bd6179c2be8b0315622bec30685d90ac60edc003459d805e2b2426084cf0d620ab422a859d145e0ffc4ad84a908622592517c59d0d6216545178041054a151c5b1823f148528be1568a451536055c5174a9b8bbe2ac2522caff02ae2912532c4a90c1a2baa2cec6b1055a00bc57384cf098211545648a3d15c6167451f80e114c91676201895b0952167457585df07422aaa532c02f15920f0c2f3823f07d629664b0895b0aea24ca52bc02b1e3528f62f585e71d3d28be51e85df14891ac60178a5715921304267845d0a9617ac2f385950afa2972247c4cf0982115216ac5dd05a900be01784931e7d0b562f18ab4805f0b54017848f0bbe2ab2247c02f05aa3ce42ef8ab8805f3d0c16a84c9066e1ac41568f39159a2ae4530802f091e1aa431d8a2f14720f947a38a519e2a2a22517c0511e511ac679c8b1285ab1ac451782d50dd73ce458a44838bd2155c70842d58d6217ac2f48f3914b22fb42e285c708c2120c15d82d50dd601745608d3d0b161acc1268f348dd72a6c5288a65076a016c3754bed8a9e2b063588a9f9e722c3252cc041054a066c292830d05aa1b0c55246b1945e0f0c2f484c9099e2b0457a86b114b2010429285c51a8a171a358c3c30bd2133c2648691153e0ed434f8d211a7a11843588af0945f2fb45178f458ba23ce47a24c338bd630ca7a3c03707ca35b25f6c5b51e8237cc792404180822fb27a2cdf315e53d0e7358af2945f16d45178f249e8317445894f3f8982133c22a8e6b855a39aa79ec4c9066e3cee52d8a7c9e73145c785c5e70c192b2626884c10832055c20b441d8202134426082031e161072553c5d90ba22a9c6f98ac89e6f17645154f358cca0822331c5e90aaa198a705c45f1c16099a53fca7f0bbe29ba799cab50bba2ab2004c0290011) (ReplayFast.packedGroup 6 0xb8615d8ab9005e2a5c0cc8a39004e0cdc19d8aa505c20b7c09a8add090a199c3358ce51ade383c57b8289851207ca361ca2b1aa90a260178a9705160a24589845114c1066655c8f2503321bac55241998332178c57b41998332153e56e8b0d0a9e1b0a393c337067616d41708d1e8dd7018458646bb95d6108c52540f9959a2c0c0178a97067e134419784c1148e092c20f822b131d03d607a80f9064e0e5a159c2b311391ade2c1854508311ac600880a90d75194600880ad0d6d164e2c98b7b165205945b6459396ce2c6c0b18b228a7b14f440082fb0ff914f617e82ff128514ae0148d3100ed11f60078d6a88cb06a416481a088033b1446943ad8ae62272159c86703b6225200bc86703b21f4a008c0110566005c1d683550e990f062188508876734cc62a8d08875f0d1c6a5404186062f82008c2b300821d9423e836f147a1e1c00883af1b2232d438b871b0d9619141d983c115221424259842308dd0f0651e84950f0d0ece15987be875f0acc2dd87be85670acc1d783b3086e0f021d9c4ad002d0ebe51e8787002e0eb41d98de30dd50ace23e8a3d0f0e0044159842b1dad0ace23e836f147a1e1c00883c1092633ca020c017008228d43c34041808210040d9801108fa005c2ea875d0bce13a464184f70eaa329423287448083100400b83af076612543a682b30ea90046200874d002e00441d783b30f2a010415987550f2a005c25687870022399430a8495186111f6008847d002e0eb41d98de30e9111f600887b088d3034c68e44019882005c295853d037a19442c943e5868e0be41c842cd86961a0a075c5b71a65006e27b8414802f0044393801b0f0e03ac01984f507ca1d3427286b10c1e005a075c0eb08020b343e183e508d211f200dc0110e4e1ec439781dd09361de400d874c8ef3004427c8e650a73185c5ed401b8a7214ac65583651be233bc27880b5003616045e5845104c91c9e3ca80110c2a1e1c7328bdb00221c9c0ee87788f2b12a407547918c661e0e65b8d98802309c4008477f892a1402352c37b1542125c352468f86fa1a3a3a8c301183d10761bc8cf4825704ac20e47438b6e1b9239fc6451e0d17de24d8500802317dc39f801104de10ac3a18da90ea210dc3a647718a0233c4683468f86022faa313c37b154117de00884eb01c632b20d7c1af0685162e1bc868e87cf32a424a8cd28763334c153401180220f9c1d883af075a03841f543e7802232bc3a643b187620eb420c878308350f5e26d86270be5096e24d8504802300443bf401b8f2215cc3dd40118a560044521801b03fa001200dc5390a561604521858b0036096c1d783ad07d6290c7328771045603845a4425b875a14e4295858114860ebc011858b07ce28fc12d8c230bee320c1d08bfd0bb20f5c003458b948628f4306858a84b7177c1d08bfc803700441d6801b0ce6309c05f825b0f2a2d2a2c5c5390a5616042c54a458ae636a2521ca3d08621e1a51fc5e7147a18347328b0c8f2b08ac3ca4a3d81d612a43bf4a3b887600ca51ac4ab01d528c605b8418945f10bc6d445cf993a0c8200bc0170b9d28ae22882ae8b270eb41d981150b25105606984148f970ffc1fe8b408f370db473a47838a7214ac3c185808ea315cc3a8458b984e162c3cd85730f951ea667b84511be11e8e5d68b3f17851e7677f85088f0713b42bf4781869636da3acc6bf18b6382236ec6390db91ce66f8845117a5103e20783908e43324436d470986020e8a375c4d90ea11ac6295853d188216ca30dca4919de186a350c0d7037d119608d846486370bec2d2834b19521c24387831b1c191a7e2178c608d1b02d470c46638a261a4a32ecc791c1119461b285b28c371604339459389d61172104c353041114ce2778de4881336dc2b7870b0c721022232c3ad076616bc274845c866b0d4c1838dcf066209c473942b389ee3afa12dcc1308062d2a104c27b06020aca0cdc42d1bed00761bc8cf2802f005c6418e91003a2a1c0d881b308ca12a4019401d802e320c1d683b308ba0cd40c78a87095a3c5200bc33b065e00bc7488017041200741d683b308b900760178a97066e063c0cd8ab915120a2c78a84a70039082615b819b0561005e74883ad159a00bc54b8031002e0a0c02ec25b0d09005e00b801d093e1e8a00ec5330a7a171469387a8802f00bc54b83ad159a0ebc56e85390a66007400b853d05162ae430d849f0d0a171434f8b1518da348414a8a6b02b60b4c15d8aa500ba082412685931619186e2f385a50f85173e1d883b316222c4c26a45b799e214021f2c4e30bce0ec41d983e48b3f075c57e459d984230642118b608ad30d2c6db854b8e06144e6298e8e87cb06cc28940eb8a960ebc1d680eb08760f9a075c5390a660ec41d985690bce138c2c4859d07ca00cc075851287cb2f6c53d83e48b3b14e429985891a8600cc23e8469178915a63d887c318fa183c28f842b087233fc3dd454b8ad2147c21d854b0a3d15a630583af075a15a41f387c3080200cc26f8d428ad3182c61d85688b1715bc2b887948ad310ec3e180330801152e06f826f04e2301c3ce87910eca00cc33e451587023222289c4f509a914361c3885688cb1c843ac441d86e6194220ac38703a510062f685390a56119420084e109ca15f43a8856f085e2f0a200c41508ca10742548465082a))) (q (ReplayFast.packedGroup 6 0x2cbc5b880251502016c5cd804f08420a143198631024e339463681a103e6363c14182bb06160e845ef405b80b62ef40378bd880b72f443ae8b7117a20164597805b00f32e5402283d50ef1016e1758051078605f40128a8100f218cc3188bdf19ca34841d081f31c26156c14181f9050a2e6c169830880b32f445b88059177a178c5d38bdf07c20e8435786b3079a1994246805b170606446e1830f17360aec242405b80b6119c09b82bb010e0c3a246cbd100b2178c5d3803916e607e4246895c87c300e42ad8b8316e60f8406d8bc708462d5a02cc0590aa22f623c3c0e5178d1de62ee8bdc8cdb19b45ef4775889a177e2ef8bdc86ff2f1c1bf8bd88ecb178c5e8475d8bc62e9a37dc4db0b4a1bec654475986ca3b6a171c1cf039a12ec171415b801e002c0ad475186a23ae42f944118fa221940eb8882835f12840d742ef85de3a4a170c5a705c10f6e1be8750855b0d7c156428986660a22048c41101210dfe1ed837e845b0d3411647558bce33e22abc5571b79180e1a686028e9b0dac68942bd86ba0af23a4c1db1d6d0a4e0178292867f076c5704289867e0a223a2cd810d251cbe26d888d1daa02d46578d051c322564405894b0e4f0774362c36f0cc60f9233fc36b096a109c33f86c5062e3802207c40f0a091bb62f38ea08dd710e46f544af887612bc6a1461b8c360e6c2d3873a8c370d6439d853b0a5a186a2c8c5911b8d1b0e175839485530aa418546ad85ea1dd20f4c32703d20794356824b01661cea35dcbd50b2a2f1235bc42f0dd91ab639d853b0a5a33bc623857c8b7310e42dc46a183ae38d2348c35b0495197626d81db06960bec32e8ca88cd732c4779466782aa137c612464789b6393a30fcc5d1bb1182624d85eb89b614122f4c49b0ba917661a883c483070d2c1e2417989b63baa0bbc0c70c1105ae0b587990ade1e4a0bac43b0b0d05ae2b885730f8d05660ac81790306061458d415982b22cd40bb8b1c82b305640ba8b7482c717640b1816b02ea2da20b1c5d9163a058c59245d982f2060c0b78b168b8f312438245b989c233822d3c1b10bce0d9464745858f1a16943cc456d84ee3a6a2a9c42f19c506be2d78b9081270e0427a8e5f1e26301c0d985e706b233f430583a3012606ba0e3ce1f038d0b5627a82d4846704b424b82328a9f0e1c06981cc8a8313640ed836d0aea11fa268cc5b1a11102e063840a899f125c28244919cc21b62241c35709ca2a3c2418396891f074c72f826689073c4c19d8c0688ff0d2c6b4839288db116470a84548833075c3ac43cb8b4a0bec78141e78876147a013c027009e079c6c7433b811a00ec008432f83a60b8e19381be85c3138c27a8365072e2a3c70286ab03a20234008428b82ca0a2a16fc06919b50b761a58eca85ab138421c851c84bf04ec0a286b0841b154c12f8193041902462af809107390046008861e8583004471742bd80223b42157c0111c590a3e0088e38851b004473c42078022081a144c0111005099e0088be882a300440a841198022046212ec011198d084e0088d78826700440994205802235020abc0110b4d04d60088540803f004400f405980c6016207cc4db152214141898ecc80c303e40ab813500c2132419b833b14da29bc0e9821311c61c6c1bd8657038e049c1024213826a018407c815709920cdc5368a6f03a61c9c58088e282af132419b8a5b01f30cbc26086a11109018607c806101b63cf207cc135051e097407c81570426099c1448dd5156d0a26017833b065e0abc2648337033e3c545318831145205945264213805e0cec19782af19aa17a42f38f390b6611342a1802f09920cdc15e80331cbe084c1448a8b0bb22a52144c4c109a2105c1448aa9157628b43238a5485130a2479b8a368513179c1a08289051a2bea15eca750b2a29e2147c13502ae097422884c9066e29fc0198e5f04262ada146c5eb1819097612f825d1e790a2e013804d00f10a262b88dcc82af03e42f3860d026a0a242f389610bd6132426085190872256c2b781570afa2de42a1848e851304d4017832f06760abc4a282670bd213042f384cf0b66152422b4267805e099c5458a93051a293a133ca5f05160a3c529420585be0af20f8c017113906660278f0c826b081407cc199026a120c55280f90a9d04d607c8add0992133c58a813514d61244236895c826b03e456e813514722c541338aa503e20aec79541f181f22b740178a97004e0a2479585bf0582384c69181f0858308a47a0802f152e009c1d381e10bce16fc2dc8e130d5a33946d181f30ada0a0c5338b028513179c2de89fa84cf066416985bd129904d607c8add01b6039435d40f984ce2bdc07c8135162a11347a040f984ce2bdc07c8289079629aa144c4c9066e049c52840f995d62b3409a8b150bd6179c07c8a470582256c1fe8b03048e0a242c242c181f2291c09a8b150bd6134426085e7082e091c2e88e7f16250a262a18f4081f32bac566802f152e17ac26884c10bce02641ff80f90832130c11486b70b09099e09a85d7162904d62648337026a29420ccc199157200bc2f4832f0bce0cec16a85df1e4a2bdc58985c70a4a1b0a0ccc2e103322b7413382d51e4a11fc57b419987860b8455c802f152e066451c80270bd2132419b833b099e0b7453582e3058218cc67282890d210b7617082dd1e49) (q (ReplayFast.packedGroup 6 0x123e1b7848e836f14c40db448f87560e9c2dd86cd1a49120e1bc8477885e31fa049c477073e120c049876d0c16079a049c28f01261d6a241c39f08ee0e941d484710e6e139468a8cad195e1d7c04c876709ba103619085750e1618e42064477873e1d84238c43b08bf13d42c340938c160d6427183811e2613d41d1851b032a128c04943eb874a0e9c1d4876d09ba15bc202867108490e7e1cf81e70c160fac1d083e087d710ec1cf83a109c60e9c1d48d7f0e2e1c64365862b08520fac0e2802d07aa10861d583a70b7611da1f5c39f09c610ec0168e3f024e35fc38e862d0f360e8425483eb010e1b0c0d343eb8e36195c1bd83eb1aee37bc39e43eb8e622a843e243a1874e0ea41d043d999423a3a1d0c42f194235fa1cfc3d907420fac1cf87cc87d710ec22f84d700590f3635f84990ca61b2c1e643a187b211c42728421073e12a40d68d7f0e2a0fac1d084dd0f8911c625481ad073e1d4c2798d7f0e2a0e8426e84830e9d0e7e1d38499073e11c2242c34b1c1111c60d683ab075212642ff86c9079910d62b7847e87d7311c24184c7086a31041dc8e2314ce199a1ecc78b07d60f6421a84850952120c26384c5195e11c2246c7151afd11c61fd871f08e2330c7118d0d023602dc533448589521e2c1f583d9086a355a1ecc1ad07560ea40ba84bb090a0f643d94485835a12146568c350132123408a8730891b0e941d583a909ba187435a856f081912160d683ab07521d3c1ecc4dd07b1120e2708ccc8903021c0d044719cf61d3a0f3c4a903cd117e0d683ab07520f620d2c0870349108621d802c87d710ec1c583e38952355a1ecc6190e3635fa1cfc3d9073d0f863d98def0e8d0f6636587171b190f563e28def0ea50f361d583a7025a11c2161c4f71a1d009e16180268777168477543b789363b721d0c3a9075617fa1cfc4b30b7611ba17bc2f505ee0bc4417439b8696321c727439989c60992081c28d0e26025a076c0ed02050dfe27a821303a10cee1a4838e85a7136c604405d80620172160c36f0696175426d83910bb6178461c8d90857b050468e819f0196033c08c40f5836203d426a42af81c20a7e111809680930d840df40238046012214ac0230675097e011825e8527008c247428f8046120a146c0230ca10a2e01186b08023008c008428580460b02133c0230579097601183ba84ab008c157422b80460a3a109c0230519081e0118206841b008c2ab41ff80461d520fec02304cd054601181508233008c08c41f9804609720f9c023042504ce011813282af008c0ab4135804604d200fc023003d07a60ec8f0483cb06e40dd8327097607420f1c3471dbd06de2df800881d3126c680406381822142011c0230a7614d4074826f0b1a09c4296861b0afe30dc0318788804714ec29a80e904de1634138852d073e0e6c30d857f0f121dbc2b8802315f6323a0cec4d117fd05ae2b8816a833310c4063867f0e9105ae21884db0ddd03a674c853b0a5a14fc0f280e90332183c2bf8bf7186e05ac39d8a49016a0d745a885b30456161461e419981d21ddc747871d0c5a0dbc139876f06920e3c39d86ad0706169a074c7771d1e3a6413680e90e3a18b430787890ee60d2c38282ff0bc61dec39284ad186106460638137842e094a081c7cb167903a62f381e901d21cea076c7a30f960eda074c1b106c2323a04dc5bd001102262dd800880f330e46c6406f8ade13741b7847e80d30d446a440638ae21dba02dc61717ad01661a482f51b3d013607681b680930464667403988be0952016c4a31ac900961ff8c7b1b0a0a52004c025176a01245978029005a2f1c02c8ba7007218cc65b8d190012166c1fd8007168a2f7c12385830bea177a01cc025009200e401683ef07d62ed4597802917e62d5c034805b009e2e6c2ac804c80b301245978039004a00b41f58059176a1e4402dc02500922ed4597802900ed00b60128bb500922cbc014802d177a014403b802500922ed43c88b2e805b00b401c83d917a200945da8049165e36640248b2f004a2ed4025809b16e217745ee86a90c762fd463a8b45030e05cc01d8ba717060f546f08b9503322e6a026c04d198212045c140498092016c00340498f0e01d45ca8bd9007201245ee85dd17a20f745de84231a762d5a024c55d004a2ed42a18bdf0bea329c2be822907f6130a01cc025176a00e4597878300910166027804d173637845c140498c6601245de8bd9004a2ed401c8b2f0052040c5f98b56809318cc0128bb500722cbc014805100ed00e601c8b9500b601d4003403980722ef402480070b2a0dfa024c039177a018c0248bdd0cda2f62024c025176a17743538bd11b922dc2022c5370b0100e63c3842301b62d5a016c0df16ad0096012845317ba00b42ee8bd0805b113c012c025005a1dd45d3402d95062a140248b9b005a2e54022854d053e07f411a820d17b100b6016803917b900b65b886d10cc235bc0f08049173600b4597828b00022f7c5c181610742370a024c1e300b22e540168b2f16e200e45ee86d10cc235bc0cc4039889a0092016cb71005a009401c83e3089a036c0ce8211011203843be8bdd16ae2e0c0248b450da2022c0744059808a15340fe8a8303fe0a4c039800700b2009202dc0e50b2a2f1a02ccbdf0b2a2f1c28b8398804b2f443b28ba700f21d945d38bd100b2) (ReplayFast.packedGroup 6 0x1f32191c5710ea1079604981e506450e6e0de8df906520c9c05680a50bb90c8e24a8322817714cc05a84ef01760414237432389361ccc191852c83cb079426d83ab075206f46658df91ac20c9c1a280990b42215c2f887030c3a06b405a85b2866f0bb41cd42c380fe06820f2c0930936079208fc4f70886043408f8319012a054400f83c705850c6627b844309d606c40e781d3065e054419b8dde85230304142c21710a1079604981e50e620a1475987290aea155a142c1e5085a1cc20f2ca49195e0c9c39581e509fe0a1439184f71cbe123c0e9428589b60eac1d481ad0a7d0796657872b09b60eac1d481e50e4606b40ed861d18cd0796657872b06de292419383a909ee074c0ddc0c118fd024e22f83d90cce024c1488319050a06ec0f28ced0e51079614285330376066c39841bb8a66136c1d583a903ca06ec0d685850c3a1c0c0de834506c20d5c2f9878f0aea1eca0ddc533037507960a1885718ca079419883270cfd0a1614283d5008613ac086811507490f562758355021a047c1d2c72b0b0a1c8c1d0c4f70b2a073c328832e850b136c1d583a9195e0a140d6861d0e06156c19083a506aa0e821d2c4531ac20e86759872886330a4418c84db0c760a1626d83a5075232bc1d08c85013202cc0568284874332bc26d83a507523aac04c803b01660a1605282850b4d0c6626d863b05220c640ee8c410ec21e7c6fd82d30f590c6627584db0c760a441d583a9151a0c641eb85d50ec213dc1d087b3016a108419743a18aea3acc3c7429185220e843e243a78e4214121d0c4eb085a2e3c6fb87968647136c6658df9013210343cb429189b634143998caf14921ed41ae81dd0aba1e9a049c45f07b2199c19187cd01261ccc1ea842d1be203f409082910f4d0c8e049866707b20c8c1d383a0879b3be46bf43a7852a0f3427885e706ae06c41d283a708861bfc6558e050d3a1564052801f0eb2199422a8bab012211e21e6c3a507560ea46558099079a06b40ec8caf0e62136432543cd995602641d283a9195e1d9c26c83e087430f6419184470eda0f3404987350cce136431d43238126199c1ec83230f6e1cd40ee84050f9213641d0440583ba101409086c50f5510162778e3b0f810c8e049866707b219b41918def06de0e941d583a9080e14d426c85010db21b6c30e8625080a159c3ac845308a22afa29ac73103ba142437182a10c5a0f943d24407885a1cc40ee82a10d8a1e921d0c2ff080d0c8e049866d01fa199c1ec872b07421ecc21682a10f3e0a4617e84d9074a0eac1d485010db21b6c30e86810c4a0c6419184050a6a0a421d0c3fb074119b66f883d88127024c33383d908be1ab408a83a507560ea46f887b719d61bfc642876d09ae13bc04c81ad0f92192e30e86b50c95024e1c583d908be1a9c35681151be2024c33646a78cce0f6422f81db0d4e1ab662187cc8d4f19c4621876c8ce3050c42b8c6506620c9c33881e50cff0e5c05684bd01f61652338c111020a1652336c4a11cad19ae3a284848cc30d1c645455988a21562150c44309d619842d78e8b02423864150845c8ccf024c3c24665889e114c5dc8759078e0a8214ac4f70a2a0e046558df1052a0742330c4f1088616bc090849f08b119460528150837713ac26d8eb3037602642d9463b87560ea40d681d9151918c61d383a90849178e7528320888f13dc1494429888e053408586f487b3024c3ab845f0ea6178c39b83d90851178e1bd85e28c370f643a345e381261d5c1d383a90c0e1c643158431084910a63a383a7075213dc1c081d3003603043a08d330d8210a22c2c4db0b09177e09d81450519177671e8595040e0732171c59505c510361d283a9081916ce1d283a90b4f1d7c206876688df06fc1938595039a0cbc09f846f040d165606780cb003d16362c3838509d607340e9814b098e0a34081853a8b0f033c411458587560ea40d681db1519101e1d583a90a0a101c36c83190c390f6621883d88afb136c3358ca88abb0d1c17c840787560ea4207831f15190f861f085010dba101a2acc453175d14ee0fc856a88df131c0814421819e123a149c35707020a4a1f0c093085a1daa1d0c3e10f6d024e1d080930f7a15642be84210126376c0198763050e1cb2210c55907423c4c14781270ea6108436587171836394c3a0445f8b760eac1d3846f0d961c5c30043eb8872350a1d0c49d07410f3665787c887430e8427983cd07d6362c3d943eb879a0e841f587611bf61eb41ba845e87d70f341d084f306f6362c22f87b2874315f4272828f09e6146429d842b0aba0e841f5457d81261d2a2aec4f31b161d3c04987b909e61394697455b9bb61cc22acc3cd01261eba2abc3a5075213746b383208a77138c305851a8a5b34143e244a38872158a247c0cb03f214ca1e6c09309461ee41e6852d00650f3604984a30f721d2c247809309ea13cc3b187bd079a329429d452d89ea123e6c58493091e14b22a8c119003e0efc22b454d8b5e014a1ecc3a707520f621e4c3c919b6149400582568a7f186434c8e6c857312242aa82b88a771cb46fa87a0836f0aec0db45358ace16843ac452d893a1ef2251c36f08bf0e9c1d4842f1942181a1cfc34b1d61024e21d845f01260e2c21d84a3073e1da4247852d09261c8c28f860f18861cda251c4a3005a354428f452d8932))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac3f441f19d6607c2357c0d90cce00ec0ec81f109b210cc69987190e361bc4322855b0cd314047598eee83e3036401d866909f210cc69987190de2156c13881f08d5b10cc52245b3886616ca353c27101b11a3e21680ea8d0316dc300467f885a1d0a2b6c1270ad90c961bc83248cdb37f46ec891512160484104403b80760364336882508623c1c36c8c531afe1b944818dfb135919b62fd84db1a660ecc38d86450862142424d885d0fe60a543ef466981b2199e28a85b18182101a01dc03b09f21834725455f89361fc20fbc5b1024607da0a8c56f0ae6207201dc03b09f210b421e815087bf35fc43441518b1e2f12076c49b0fd500ee216803b02a203b424d858f01c62f343ce8b4307be100c5d941518076199406c403b8076054424d80ed89b203b436c8cbe82a3127c5e040ed98a634cc70b87ea807703642f381b3070213dc28a81d1019605442748443077a1354701839d0abe00ec076466581be1452304c349069626622fec42f0ab5055e021815681570814055440786f2101a0ccc3751a9905760ed819882b305640ae429986b60a621dbc1dd076d06de23081b68bc7076430441c786da071a119c1d9046517865f3871c81d3136c074430b89b61782074c34b01d1036621880d8803b126c00e40f581ea0764216891883c7126c67940f5885a212206cc0d9061603d40f185fd07ad144e2b78a2483c7078c28980f483c7178c07a830b01b2209426c81e30542207a328c4d91151178e06c830b01ea0edc3ea40f58616036407a89b3120213c626c8e1686170c2c06c83b701ea036427884d907662462278c0d908390c2e18580f501b20ecc2ab87f28443087c110839c885327cc190897c86bb0bcc21440f589e203d406c835d0ca22714412836f0bc5194632884910a0e136c64989988ca31074308ceb31d91178e1a585d389360bfc77e44f18ba613c2289c0d9076d140e1b58e7489e303641ae88a90fbe03cc699435d81ea03642ab43198a261b6207ac3191d7603d218cc4f909e2231426c80f58616036424d85030db2314c6fd80f48617208442480d909b2107217bc3490e0903661ae81db03ba0c6406c87f30fd60bdc3fc8eb318821fa43f682fb08510bde3f5836b19de1fa41a48d330e3a0a843168c990fd9036618c84f91bf6174c08e82f706161844600809589ee110c0a48095019e036429d45d389f213c6332809086330d740ee84f910ee1f7c3ea84f71bf60c643ec44298696178a18cc2f506d616f42038d3301821c5c38e81cf0d0e18b40938c9a829313ac27b8319015a0cba08ec4f70852047405680a50b2a05440e7411d89ee10a408e82e302a216540a4435d89e237ec1ae81d91202246424d84d901d50d76424882103d61fba08ec35d023a06e2278c4f90ca2076427888c513da246424d86650e86024475d44f18ca213642d380f58ba6181a048c4f70bce19cc2788cab1c0a024407a83a08ccb184427883651c0a1a741d046518ba613e4424882107e231fc0f580c10fde13dc0e983270c2a31bc2b3856f1d4e213a325c49b0e8518ee2de883a8293074c1998149065d17e61be87088bd713642f545998b322e2a2bbc5f90aee2f8a15fc2bf08ad16ae2aa8dbe857f16ac12b417f843e025a0abc6b908a6099209ac4e9026a099415f815682bb057458c8b2902fe2caa0dac1b519b918c626d84d910b9186e20e88de8157007c05580968bfb136c26c89c48bf710c420e45eb886610720d7c4e9035d17861a5840e83ff043c66141e583ca07fa243c4db11950b9e2458487028e0b9a15cc14309ee0ae46b145dd8616391c17bc5e105ee17722f0c2f705fe0bec41645dd90760bf44e5433986aa35746b0429986720a622e9c3791351052625f80968083052402042dd8c5a0b7205cc1470ba502ae05580b88ba704f400f45b39a66169e24d85b68a530f1c1f441eb86ee031c20340f399e23c1a022c0f303d61d6429480448b3305945bb4597868e0bec6d245858cc62b4a170c38705c102e605c801e891f15e41eb41ef83de123a1d4c445075115e626c88d0826b15e42bb81348abb16f44f7455b8ae6165a2acc4d91445155e26c83d68a7f14a42cc453589560552296c3611d5112e66ac8668891f123c25c423d85a626ba11ac235047a0d0a291c5bd13f9139607d801e8127024c2fd44b98126148a247c0930bf911e606081270dbd03b607687a288df05cc5c243db98ba28942f784b7045905ae1a8816a874b0bf437d4397874a280a1bfc0c1024e1bf2033c27b00cd01ae347806b07b502362728a8f072e00ec1c2837f011a1aaa22fcbf10e2110360318d1c880f10b464f4405818e342432a855287c30dbc6258d3286470bfc19143b785fe0eda1ecc36b1a050f5e2188ed687ab10c478b41c986ee10c406381c887571a4c36c8703072217ac2f086468753043466143a58a62026a0d2c4ad034907962af8cb88383174c2f840938126199a08fc36101660702049c11f0c36047c04984950ea6079467583d50e6d079608f809309361c7a08fc4eb03ca024c24983a5023e126c3e08735022a38ec3e484d91bb61edc6b0835508860eac1d48c4119961eac6a98ba105f6358c3b681ad03b612e4704411f9886024c24d81e5074a124c39683d50e46047c6f843d59afe10c438c862b0c610e961d2849b092a310c39943a5892a) (ReplayFast.packedGroup 6 0x9bc48140f9807603b40f184db14463b2407c8c41025d078e076803b03c6099c11980ed12ce3a0c62080ed0afa275a133c0ed0466235474188c4846703b401d81e3099e1b6462982331a660a82119c4cf0db6317436c8c5304e234cc153826f12dd078e51181e307ae28320f1c3d504e2265207cc0ed007603e426d8ebd050e288a07cc0ed04ce078c119892b01f23a0c48c40f9846603b426786db18ba125c07c41e3807603b4493837b03c5099e76480ed04ce03b401d88d086e70dcc2df8ac2825f27940fe82ef140104ae616812f025503e649585bb0aae03e21d2c49707490d8665288b2854309bc4e24267846621ca0fec5870b1a032c0fe853b03f20ca4056828d042634aa102c35b1bfd07a677488ca8207034c20a85870a9e12ec263814b0206099a024c0b306c2397402481b90b0e130408582051bfd03b60f480ec84b71ce467b412b8b8234d2076c3af09b200ec076825b025610cc15089ef079a26d420a84bb0dca2e3c38a89890c4a31742b983210e2239bc50a43cd886634cc38c86f10ab63acc4c4412b89b210cc0958497046614044888e590db104ae48d89ef03b204aa12dc0ed075e136401d825b08620a842c383cd136a153c136814b13120a340b58cab1429096e26c8433054210cc26c891b03b20dec67a40ed89b210cc150803b01da09bc21984d90b4e096a076c41d03b20ebc01d80ed08d50a8624b82a088d709c426c843308d6125c28086d918a634cc13788de88d710cc47b85731b5209bc482441d875e136401d841d01da10cc65f86d90db6314c35e831f197e1b6462985b281db161c076441d807609bc21984d9083a08cc30d441d8866136420e8e1712090ebe1d7849707a713641e9431f87e21804303842508d60c7c2ff43af8076231c01d843309b20ebc135889b0ae63bfc2fb45b384de096a1e9c42d0543140436c8c530d7a180430383f105410e962dd83a4879b101c060858c84b330b412c425b8dca096a1d7c4d90b6622aa160c71b085a3342150c425063e11ac30e40898a620222119c37b0465096e69989ae84b3394c47f41538b763bc206cc377046500ee0a980d905821f7c15088330076006c3f9825904b621243a28e968583054c06c825b109218c442e81c104b3036412d8153109200ec0ed801b0fe507061a5836f0baa0b041d5869518a631740e08d90844b136c780421d85f208720a9c03b003609640a980d9044a0f3467783af06920d1c1508976875f0ebc0ee83d2875f0da41b68914844b13e401d815304b60f3467783650bce09640ee81b101b20dbc30a8cf70ce6150c2c0822507ca0ebc1a483d38862174a1d7c1dd12ee126c21883ae879b096406c83d30c1210c412c836f03ba174a12cc25b01b200ec12c81d900362462172cc4113ad096601d801b04b6036448c849b08620f3210ec2f3139d054e01d80d904b60874069815309f2178c136863c843b096c27c803b01b2178c30a88730cd2087432685dc843b19a412d84f90c2a00ec06c85e30b9208746c08693118a193412c421d87060874172466986f6096c27c803b01b2178c76481e28c7b231445e889905fe0d2472145e3803610022edc5e319620a9a2abc5a10cd90f16372897c81b3036427b84150075036606c863d04b61fbc1e284330aae11ec6778dad0fd1155e31e80d904b6155c3f743c58fde0dbc3fc83c50fd20c84381870f18a618b46c884330676176c6fb43c58fde0d2c26c82290866144c1e2870d08f61914334463d89e2076c06c869d04b611ec6778cab102615cc04c863c8d3b13c40ed80d904b611ec4278eb30d62204a242c36f1ce90f961c18d3885cb2a1c172829281eb0d2447640d981ea077406c8cbe81eb036412d84d90936141407a850081b303640f4c433076d036636d81e901b2096c62e862507ca247c6778cab11e202646d743e586423acc4784391819a034400f41e983b213c206cc25b07a603640f4839081b30f4c12d80d9072321bc17f839084b30db41f2879b1121036601d838307a6096c23d84f90b92185406c8a87052609ec242835f068609645ed44858db2160c5eb848505d62d3a242c6e30c5a15cc44f848511290f4e136803a83d311ec24d8d0b11720bfc26c81e90a0a1b8c31688b907a60d24449439188f6126c26c85050dc618b4437836f07220d244334293862214f45d4425b84de00ea076c3571d561a7414640d983b2136412d403b807603640768293104a0764454844712050a4e07680d90526145406086b31a661c6433d81370d4d1ace06c82930a2a03046fd837901da1acc14a88bd086231fc25a864a8d670a4c06c8dfb01da13e4359811d0c1a0c3473146b39d9222f4218864a85270a4c07687f30fbe1acc6778c63102d1ad606388508d670a4c07680d910ba34cc38a8c5d054e1a9e1388816852703b401d81f183b22392076c1f101b203b428a80c11bf613dc219829311460dd464f40ed83e203b43f587d50d4e32ac6778099101a15cc31ecd7f0c7a1c42353c1f101da1fac41586a7101a1ac66c182a68d4f03b40f88eb30fa903b601d81f1086613640ec88690d4e32ac677809911d615cc38886250db603b428046a781b207c401d81d910d224242b786a711d60a9c38586391d56199e04c871083e3036433381f08d5f085c1bb83f11b4d07c635784331a661c64378855b03e2)) (q (ReplayFast.packedGroup 6 0x18b41c78e6901a6347418a406f812201bc726831d929e3692037cc930122393419d8365070a01bc033c30300cd01be68e80c11bf60f941c6831d0e321c7433d862d00de04dc4d2431d85f60c721f2cd9b0d2619dc6b98137138d0d966498091071601c219dc0910fc501062da8040863b34cc4d2431585f620da174c28b01cd0246048836505d229244cb42e986ca29241a482e901220dbc18a892903fa27fc17983af06762884349801b1cc2270a18ac34905d2075c62742e986ca0e2c52483ac8553085c2818e1b1d1902461c583fb075a058418a8e3705d234dc4c188f90c2a16f444e8cf7012237c429882a9181d0c5618a82e911f207f444e43158ae60e2c30a82e907f60eb417f83150bce06c41b2867319ee37c465585a10a8603f404c858108ee0c742b081fd120e0f9448744778692120a174c38b07f60eb40eb858485730ae4632420f841e0ba221fc037033d0eb61d6896487b70d2c17683db1ae90eb601683ad087e285c23b8db70e06314c23c891d1d6226dc2868469142630b44f84479875a10fc50b802d08ee15bc6dd4477869e0d444ec88c915da262a055c0b30b2a0b8c09f80aa887f0eb421f826d133a320221fc3ad12d20d2c758893e883b177c0cf43ad92ae00b41d683cd99de222a1d7c36f0d350eb6621831486c303041d74315875a3202189c43f092611ca14ac4dd1ae1087603f801e820f031c2a9406f85f60cea01bc107022e007a016c037005a0f34037828f0fbe306c60380c1052a070c10e406f879a00dc0378a3b0ac50b161a887d2852b13cc271860b0cca147201bc02d04e200da10ec21d052a0c4c1d742959b6e3ac438186bd06c100de01683cd006e0a3c60380c10fbe1f8468387190c56154a10ec21d105500de01683cd00de00dc40b87f31afe1c6433d8191083900de16280370f9e054414a881910c20d446dd4295862a1f9201bc26f19fa00dc30583b50a86160429b85c50b1e30fc2dd8295036e109c3fa42c59672026423b8c4108f21374162870b0c72054434f44798ff210bc0a88d7a88ef182c3d48a3b0a3d0c561bd87d305eb173c69242c589ba0c84654880e84a7396c190406385ea31a438e862d0e3219ec38b86870b7a1c1418b831504a611e4162402d805a11dc1e6402d879a15b460d802d1092205c412836b042e018c41f8e610d260bd419d4063983620941c280630d5500b60168c1b10420de42478812805b306c64081510ae6138c40683790b1e0fc42178c7f01821aac1c28811102a16f421d802d0a6230a2241c483046115b6402856d102615cc2178d7b0fdd15b669b87fa8a470de41f8842f0a45156e6e38557868e0bec2e344839c360bda1e6c3cd04e2120a291c0c718fd120e1e6826f103620a442d8573145d109e21786ae879b0f3442d884d0fc633bc2b48862879b213442d8d3710350a562dd8818836f16ec413408d8b761f82037c06f079a023421387e3052a07f442f81b71085109e04687e3011a1fdc037885b19de206c2b98d7c879b02344268615084e0234649881a811b01bc046826f0c16392a046c06f08ee120c1e688210fb60d9465585230fde023431d80090a6214ee07185628a47101442443cd89060f3441288171cee140a1e6c3cd0fa6120c655858f085e038c5e243cd89060f343ea85030d2e1bc42fe43cd890615cc65580990e9a0f32241c4831026306c3f7837b1092123e2b986b689070dbc3318e750ff511de68a87d088d700242e885d7179d109e1368e4a879b3204410406f80de0f34306406f879a216c431856f1d0e09c403743cd80de202c13883cd102e15c41a887df167202642e6841d84de20921e6c06f101609c42b783cd16720a3c04c826f083a0d4419087030e16314c33a82311afe1faa20ec80d1d620d3c620880e879b1f4c190870318a609bc69987d4875f0fc423b43618fd6301c0608552843b0fc4241406f843a01bc431884f1a2a096e649881c80df0874037884d1092345440983210e161bc468a85fd102501be10e806f10b634546498816843b1f943ed806f0fbd07c62df86fa825f136c512412186921a8207cc0ed007603e409781f1043a077450689ed118a0bbc6f8812113ad0876076803b04b604ac4f688bd1882087433089ce8257125c1ba85c1025612cc548425b941a123c6778c93132907c6076812f03e207740ec88c503fa24620f8c12f03e203e427c86150936096a0f8c1f1025e03e407684f90c2a19341b088c483e304bc076803b091e2832097c0ed007604bc0f883af0799078e0f18600879b27f446884310dca1c5c34389fd06ea148c32584b518fe310406089e10ada1bf20f8c12f03e20ebe24b83810b7610c430086810e2e1c6425a84b30d9618ac2398427024e03040e642e589d208ce2d78e2a83e304bc076803b03fa2342097c12f01da07c407682330e36195c31388e4846734cc1378287120504be076803b12c503e6076803b01f207740ec812f141a246446281fd13da0bbc172412f81da00ec09783af079a125c1198a0105de31044f2423389b609c41198c2d13020ec621883b0879b288c4fe827106ea26543038c9d054d0ebe76488d1117a125c0f18c2c854310c407542678ae210c4377423389b6078e6eb871a825f00ec076812f03fa3b24468849708621dc2097c0f903b203b4495827111ea0a9c3818c531a66) (q (ReplayFast.packedGroup 6 0x24402c8323009a22b401ec113190a02b401e8334809b0c4c1388d47009a0ab4451404d9a8e0c1c37285bd0e2e1b2c0d788ab026201321d1c4310e850c8e048805906460e8c0ed89b91a8e22921d1c31312110c8e048805906460e8c2df89b913920db42b084d718ee22b21d1c5bf12110c8e0488323155e22b21c6c4f909d90c8e0d780908627351c43440918122207c07c840d0122207c1db899e817b16dc6c6409180b202f41c680f9195e02440c1c1d910d1024607c8caf03060244138852c812303e41388caf0122342c4514183995e21a20bdc301169d02f602c80bc81d30d2434140bd8b7e02f40bd80f90fd620ac41281db030502f627c85bf059a0c4c19180bd0faa0e8c1b680e911590e8e2f4890886470c4c05e88a4862713e416685bf0d1a0e8c189836d064614b644785db11590e8e480882112da176c4dc432390560894406431392121fac47584db06450b36346887680cf136c166405980b2019c18983a3133e376c45043a381f621f2189c0670626207c1d1806700b20c4c4cf840d995e2282189c40d007603e441281b7086216d4189440d8d1a21f21d1c0ed134105ee41080ed1365019e1d1817b00ce14b41388ceb081a0de412a89468a5b019c1d18caf10fd05ee1d1806704e205ec65780f9106610c4522880e82f714b445a88911a661c6433d87170d961f5c24b8431026e16ec0bd452d8a2a030469987190e3619ec218813707a6126c40743a380ce016429683a312e602ac45743a3874622ba296c06700b234cc38a8c5d105e03e429689db054e25cc62388ae8a5b019c02c882f01f237bc45743a38176275c699871518ba0c8462189da821b292429980b5064e07f4210810d039a017c073431389b21a02101cc4701f105ee07580c10966367437e41678b3205ec0b88b6a822f2c9c59b8167163d0416218879c80cf01640828067022e049c1c08271060e0d4c1d18ceb01f613e41bc860d111216ec30287170d96013608d85af09d23a2c15a8db504060134189845c822f0c1c37e80cb019e036c21f406789f21854033858f022e14c4214cc3f0b7615721e9c6450c82314428042a18db21b6c6298c5d185a10a44f6410580b20a8462083d309f234a408243d387020d4c27c860d0b1e0e8c18085a70cca33ea150c2a118821f6a150c4f91cd203e434688cb09b6126c15043cf892a16dc729412f8862041674585671b510166097805906de041445080bb0156268412a896a820b0164097881f03ba03e44508def0aa5016609783cf07a601640828c43116613642b643d3879e0e2c27c8615025e02ec2c78cfb086e22c21e7c12f079e00ec07c883307a620d21e7c52d071613e430a8def079e1f5c44881dd05fe0d246454059820a01642068611015622cc2b6c8b5085a12543b8440d92f225dc1e9c49507a501661b5821700b210344e989cf05ea2742296c36b0a5a311c2b681dd101e01640fe882c8adb0dac2b680e90af914b63eb88b703ba03a20a9c49502a504163388c650b6222ca055cced171e14b408284bf015515f6649897a84ab15cc6d9412f84aa04bc2be80fb0ca222a407d80671146045c2c288aa8afb04bc07c838d98821f52097c68d0afa019c451838b09f204bc73488ac825f1b9438a8c5d0c8e04bc2d08567071a229a2bec57d071616fe27c8e688afb1a343ea81dd0af916d624d8495104d09561c584f90c2a095403380fb022e169e298858f0b4e16ce2c785310a4230fa2d3c5bb187d163626c8585892a19fa08bc4a1022d019e1c2806684ab0e2c27c8e690b1a03e412a834b188216122c6c58d188e0edc3e8458d8b1a03e42d3458d8d1a163476081dd189d169e1b5803b18821f7c3f287d305ea1f822c6c7e502d61f4a2c2ceb10fbd095662087e481f731dc6e080ad014a03ea08bc255022e09540a180830341154e2a989a68afb154c456456d8aa620e21dbc431076d13b6276857b0401158677987010db1154e26d81c08a87136c1a585428aa313e436784b117a5150e24a8d008a1b30b444944e599a6144a247c5a50bca1bdc37c86c718ba3a1220ec3771a210f966fc811508390f36273855084bf097c084828a86cb0d5c75741978106065c2724295852a0d941e643e19abe07ea1e6c9570b2e25221d6c21708190d361c18b4e829310840a4429580de0a54138826f126e25a44a48965127e0d34758429580de0a544f189d907ca320214ac06f075a0a54136899d126e25a44ab8965079a0d341f0429580de0a541d643e189ba3b8a007c00f0016057a14ac3e10529120e5b78b6502e62c621f2c56f13d10f864b4856f12c90f361f2895681030214040801e852b25a44ab894912ca24fc1b5834b05f20a52037c3cd00dd088611084d483e70d1c1f04145828a04ec0f9425598ca2e1c2ca40fb840e12f425d81d1039e0cc4067859504aa03ea23cce89033d11de00980bf02323902084c27f021234aa1f2c2f912910c1604384ad035101be037836500de09bc49b893f1a661c6437885fd12c90af668e830501b60af2037c06f12ad0e3621b84ad1bd10d96657888a812309ec18082e480df0244037889c863b16bc73e406f812201bc726836f0c0e1c7431682ff1b350c5630a829280df0244726806f06ca0c5418e420186be399a0fdc20103f6107a19dc087086e039a18ac38b012239341b786070e3a) (ReplayFast.packedGroup 6 0x11840bd814b042e140c1a482a90d261a2c0f68274829704c4449412b850600741568e8b0b5e016c02c830700eb392403a812a81d30a0c02d83130099026e141805b002e054c026405b81d2007402d809b155e219c1a4814b07b2070443c414b803a2abc156862f10d9026e074805b04de23c404d83d5123d045e50a813113e503a600e8117055a1cbc00e81170606046c0a88aaf06da0ab443d8e750d2631641638127034a1a5462e80e90926233c1dd8e32822f05441b68177003a2abc04d814b1cea1a4c62c8225022d052e0a8801d155e05dc449814b1135054600e8aaf04de067c1568487188a00740a8819f82ee0074557826f02f722e409888c682ef007455781af02ee05ec1b68e750d3219143978c4482f7053c44f8c4505ba1b8a0bbc01d155e09bc0d7889511960a9c386864504de059e2438c4482a31b6413d83030699053e26d889e829737b432986cb067d04ae0d7811b1d1616bc0cf82b5001e36d2082c54f082a131c0698083055e081a02dc05b013709bc2df405b803a03ec0e4401d85060074136805a80bb0db42b0405b80ba04ac04d80f90c62052c77986db0dc63174316814f00b60544082879b103a144c40b41518256026c07c863100ba052c77986db18ba1b6462c814f1bda059c13d8283003a0e0c0bd405b8256026c07c858309f21f7c0a8817700b5059e41f8811064221120a7c7f30ff20c843f4414b81f200ec42c88190bb2218204dc1770b7d01ce039853101362102095c12b0d1a2212095c283003a02a40a58493029e04ac040415d886e0ee41f7414b840610dc5e48bd3029e036c1ee814b16b1053e1018283003a0ee45db814f04c62f6a0a7cb3107f62d64025852a8297108c5df412b888a07fa054c223019a0fd40548096824710dc686411791b237b4460410f89b21f7a044c167022d01ce230808880bb0a0c00e80d31882080c326805d05060074137826d04110176141801d070e01740e6406d897613141c381b3024607dc22e80470afe0a6c6ca405d840604ac2308283003a13e4326805d029e052c136828b01da084c09183bf00da10dc2a8406d80da12c4374405d89ce080c0958461050600741c3815b03a6154426383b9086e105c5db807300ba2e5a036c10f00da0572104c0f9043a0b14104421d81f218c421885070db631741048db707aa205a104c0f90c620f5c427420389f205dc30a41c9911a0f5443d412b825605de141826f003904ae62085bf02560f040bb80f9072a070443041778b7e04ac27c86170aa210dc2188bc882bb0ee4686841b19820fcc292857e821f0ee40768d0d08360fcc29f8e7f0afe1b9c2928123021e0974109805e82570a0c00d801c81db088c36a403d802e024402c803d003901ae21984e4807b00f40ae8c4101da01ac1a984f90c1a17e4095415d807a03b4620806b025609ec180827105c904ae0bb87d881db00f462087ce80d7310423d403d81f208740ee81d909f20b340768918803b00f400b8059003a0c041be835309f23944180827b06a611842d78e8b04120ac42a3806b04e204ac2c083b51b89036626d87e4803b036400b8059188200743e741319bda04c462c86d919763bcc25984fb06e5036600b803d00b20a1c07c835309f203641be830102ba1534728415d81b20c041be80f906a613e4728812b860209ec273823281b33104095886c80cf1b646298258807b005c0488059007a16fc06c815d1882072424a80670fc907261b585430ff105763f781c9109d036606c820302ba0f6426786e30c5a2ffc43c40d98406121c06c886e807b005c04880590b7e310401e87db06d63b041c9869318b234243e7403d988200f426d83d9090e227c1bb8ecf0d7d00f606c803c820b204c4278f1708661a34424403d899e1b6c3718c5d0c5a3ad447882a7123d007672a87d8802f005c082809100b20c8c138801d03b212e4268803d113605ac46c44d1803a076425c8d4718c6226a25cc8190fc232bc21388588647041413880910bd601640488105002e00742688323132a13b451184b90132370446844ed9a8e2342268c0590122041400b801d09a20c8e657867d1135007619189270d5a0072191ccaf10e9007613888f6802f041400e810500b2005c01d821d995e3bb200bc323020a007400b412f8106087200ec30709f206bc250811b18e618340418334802f04140488059003a00ec657812f09da005a00ec52d003a09c43f4401d825e00ec65783d9003914b609784ed807632bc0b58878802f09c400b44b9842e12e415344d181f22162206c4d10a05102e24d87da87b3136c43c43c189b623621dbc57106a236e2082c059020a13e46208070872b03e44254105820a0c8e1d98090863b0574048431386ee102a082c059188221d402c80911882041443788790862136c1a583d8820b016404881af0076153401d810506261a64322831d0abe0f02082c7ef09363a2c2b3810486270dac73a839505fe1fa2048c04d00b223f418981db133e22846ed809086270c8c1388312864701344cf8553009a0c4c67788a086270134450804d01220c4c6ed899e86270244026896b00b223f418989a71a0a15044d0431398860242089c11b060a00ca026c091009a0c1c08d83051bb6229a026c09100b2013408981db155e21a2089cc4111490136048804d155e136c0e088a4809b)))) (q (q (ReplayFast.packedGroup 6 0x454621856b029e0db402e8177038204542b58c4313ce0e5c17d81090bbe103c14684930585017600f814b0192054c62181150ad6053c003805d09b6136465289e4829f02640038ebd029d05de26d855882a703240a5801f000e076c08a8c430ad63af404c814f829e054c0a0892682a7050448585bb092a0f2a0a7cebd125a12546c9871b0c8a1404216892a829734140644109827604220a0c57508be0c82089c65d132503a609381c68193044c44a80c90282052c089867d114903260a0814b0226007c07484f1118a02a424984310192385c38c84b51c7e18ac2128467118e053c46140e98862044c0a0801f01d105461bd82548297044c00f886e8227044c0a580071d4622420a5c14b02261d143cd414f810e0ee421b8e8107d20f1c08c414b82260dbc00f800710d60d1c6264141803e3b1a089c01f000e036427c8c97056503a628486d918a6032206cc8af03b621aa064cd7f10dd011e1de845b17de011a058c27705da331202dc42d07cd007e1cd8075003e016c45f846911360eb4455401f8162016c00f839b0192036415e8895075a229206cc8a311261ab445e40c988d209bc45c40b180b6007c1cd80c906de153c2348127117a12546928a770581016e00f80750736016c1ba889b04aa234203acc65019e032c08c8074813b049c03c407582861284240807480b7016c1cd8007013a0e6c02c82bb08c214c42c780d910f902762a7812704de22bc03cc2f104ee066202dc01f0736001c61687170d0e02c42e0854f024e19242c688b2803f001c02d8059003e01e4074809d009a08f204ec007003e01e402d805909b610c41f3401f89ce31c468e85870282131c065825f02120f8400f811901063a7203cc0bb00f2027446c80e989ee050c25084430912358c03a85ab1cf9027605d800700b6016403c809d08c214c42c780d91181027605d88ac80f301e404e40c99dee0162058c06d00b101e6003805b017613e42c780b101d201e4675888880f3185403c80c881d3001c02d858f00b202ec2308531110203662e08b070c0621ea064c5310c2a10a2058c00700b602ec27c838b0c2a02c42d980798bce139c0d98078816313e41c5861508c2169a04ec00700b602ec43e409b892a078a03cc4f710ae050c25084430912358c67483270aaa079202dc4e7082a153c08280a900b6131c09f8139040e063c14583bf03f6011a03ac443057101b61a3804080b710542a780a9098a04fc09c83cc809b34cc30f871480431254010404185da0eba010c2f103e1005e62986e51145001e1418017007a09bc0268c41002e001c26d85bf01b207744654017809a001c26b8c7709b20a0c00b8ec90042016403a8ec48043135c63b8ec9035e15e427e84d904de2314762854f024e29da00bc283002e0164026800709ae31dc26d8021008201d407483d8808313e4020402189f20e2c0ed8020802f0134003826f002e135c63b84db09f200840ed80419cd2121a010ce6910f1005e054826f09f2041420a854f027e04e40364007800e008407c80170fce001c010803b050600f4033804d09f210c430a80410206015c280864d00f212541ca405781f210c401d86d90db6314c35e8e8f072a0c7c4244041988213e40338615000e00ec026864d00f20e5424a804080430a0c003803d09f2013403382cd01a6153c00d80a907f6093400b805b04260084058808509621b3c344861516be2d3460b808b00ae03243218621013902160588437010a039a02dc283000e00f402684f900ce0b3400d868d1cd201e4218805b0a02126c24a884a80f307743e9812b0fc9016e36c86db18a6317402d83c480d70a9c50a40418862140403582a100822852003c079050601642a78139027e1054082806709f2001c054806d851639a409f8037040e04e426384bb098a0f341df819508ba107c76182ab00d9001e141807900b2105426484bb098a034c2a7810501f60e1c0d984f9000e124c08d8c7308ae116414b82a30686088c1038477077a10f4073406b8db2314c286889a800f0a0c03c805908d20e1c42b854f027e105425d80d301f6019c27c809b000e01ac0cd8113025710c431b406b825601ac44c412b874625f2003c5830a62227c46c85bb000e15cc46a4113874627b204dc61506be080414083b519ae16a42d682891b4209a203ccc41009a019c763400f801e004c66480be80cf0a0c033828300f20c1c089804c80f309bc02c40418336283200bcc41025601340ed837b09f2070c159809b11960d4443b82830082005c17a80791d8a168471288c2808313e40e1804d0566076c04d88cb10ee010438a8c5d03d205e476285a11c4a00ca020c6e51b1a2c0445c8041118d04ae1418067013603a614184f904de005c230830706a6070c30686791b9e0cc408d8335001e11e204dc5bf0506019c0e18075860e16bc74582ad00e9019e137803c80b70a9c465404d81d20a0c02d805900ce01341ec809a80cf0074557806709b20134141805b00b200744398e2110e1019e141805b002e1254141805b00b2013400e82ad002e019c282404d8506016c00b8495009903a6557801c809b007455780e9029604ac141805b009a121c206814e82970a0c02d8017092a00741838ddb0256046c07483051da504ae141801d155e04ac7458567055a16bc1af805b009a0ddc0d6811b002e) (q (ReplayFast.packedGroup 6 0x3561d980c980021f54048800101623a8c41040bd816a10dc05e40c582d62062061c3d5102501ce039884e817b048c1fa8e81093e0ee41d480810a5207e2058ccaf0075024e1c08250811b292443b406d80da1f9203ac1070caa1072018c13b0de500162c78069092e118401d800109f20014306808c800b00ec273858f086201a402c8001007a125c43e80b106b2221421b83b9182201d46d8800503c21a1401886a91a6603ac38a871b09660f4c06080c501861bf4049812704f203fc07740b188c200ec00084f90c2a023667d808d186101d62bd8ba480d300ec000803500b201040348caf1bde311c41788390256203a034c001006a01643eb804184da001a01ac04100ea00ec5248327188e32bc2308001006a108421581cd024e01a40fe80b080d3136c034409b8bf61f52046c4370961010601d800100ea32bc02040759dee118400087db011a12540f184310c0212cc38b871b0d960f4c1bf8472808b000427c8877008a21aa039c1d903ba247a036c1d910f1019e6f7803a80b700f43eb40358076292419583270a6602d423084210daa07340738a41006a084a020cdef188e07f40204057909e076c3fc40558fd2076c4094045807a09ac033403b800200ec05c8807000202e44028001008a136405c810f00b5011600080b900aa1fcc022803b0fea32fc36d86d90d7a314c21984d9063d01560368001008a00ec05c81fd00e5011605c800100ae0e2c137807500da077c32c8cb70fce000405c803b04e2001c02280d9021e015440b806910b9015600080b9007609c40038045021e0d941378eab0132038c06480d50d0a0012022c10f07020d5c0d8826f04e2179c6558df103fa038c022834300aa08ec2e58759061a11445fd406d80ae09bc13880010172043c01d806d104a02f442c406d800202e408780f90076026c05e86ad1031015e074826d000e015c000803b017201b405c80010fcd01b613681fd00da20bc4078d37106501b6403880100da1ffa074c0571d6609ca06ac0d5069e102206aca4510390326412882b0282203205ec0f9079d026e01d80b9104e06dc04d4057800200ec05c87e1000203e405c8057021e1dfa058c819102602c44084041903a21144278349008101d601e80590fd901c66158bdb09fe30c202ec58f19f5008610380d4803f028c132400389d211640ab84548003007c138801f1996000c00f826d114a00042f58d33118a1c6c05e864502cd000e09a802109b6000c0648ec88007008426c8003026a02f40898650804300041eb4003800604d418e4003803e00844324001803e332c763801f0156070c00181610862017446281df0c4618d400f80ab04da22941f884d902c2163c69984070d1e1c6438d80c10c56319421288c708c618644618087000228ca02ec00300ba15a400f80ab004203a4747405d803e09b4055836f086213e402e861500e201d42d983611a3901c626c83190efd000e27c801f188e000c038413584da007a001c3fb003e311c001413182c6120a08bc347029d00be0178234821f10c401640f98172043a06cc631005900f6141803c8173058407c40a38bce15da050c3630269000e00f826d038602dc02e85ed0452058427c86130b1e02e40ef86590c422d440518003014102e602e801f00420d3c26d85a50a9617c202ec01f00ba02e406c88c504da22a4089cd3301d3007c13685571151036600f80bd04da032627c86130b1e33ec21b88ce817b3bd400f40b98042036202ec01f05060084762838d1196076c43c402184da016200fc01f0042376c05c805d113207ac137888e80bb02e40108ddb00ba225a03cc079112502e605c805d003e00846ed81511afe1c6433d819104de22a205ccdcb0041007e010801f1bb6219202ec087095a057202dc4950179008602d80210192017424a89890172261202ec05b000e00844b980c9188626346ec870d0c8a052c4c384d908661402010c02100b6052c06484f900ba310c07485830c2e15cc5eb40e9892a283405c8a0480bb03240a581150ad602b402e80b906710176003801f0296016c01080c91886017475d81150ad6141436d8c5d0642247c08b81090bbe0a3403f81a1095a282a02ecebb13ae0e9c508402180ba0084190870b0c7215d406481150cce15aa010c05d00b6052c064801f0066008405c8a0c8043021c00380c90296016c4eb802113da04542b584ad0bbe068202ec0c900ba02e402e814b019204542b580ad0671017607480c90296016c02e84f902f228542c186170ae612542568c2e81d3007c019405d9886284202dc05b00ba052c064800702f205ec09884d9000e2e840ed81530d321914282849301d2044a0a9c1770263001c5d0836d03b625ec1d58c59022a15ac163812702a625e4098849512e20c2c08482eb051a01fc1f2417b92ee19744cc40e9810e045418281a105d603a202dc05d0296007c47a84d9000e23b402d88f702f605e447d85a5063623cc19b80fd010e129c64688ee82f7017400f805b11ee032401980b9822a0d540a9856b077a029405c41799886032202dc05d003e052c47a84d9000e23b40648c4300b623ea0bbc36d03b638a20a9c1150942110c0de856b0346068419480a500fe065a02ec05d0296032408a84a106aa15ac01f80a5067202e4240414f86d23bea02ec01f0692052c064800702a6) (ReplayFast.packedGroup 6 0x365c129842b05d201a207dc091018a0da4037806b06a20bcc635409180220242055c06f00d6052408783710122004406280ab00b6085c2b883db00ce03ec34680bd06ba01a2055c06f00d6024400880c5069605240878371171e311c05584d700d202f42b782f31ae105260fe8090807700ec08881370292282c502856f145d0526088814900c627d20a4c111073e018c4fd4137802211c4442411188e2306c49d40f78b76126424740ad86ea018a04dc0730022026a052c5710ade25ba04ec93b08760272008c44701ee004408886fc8023004405280ad04e232bc14782070222075425d86ff01e239c4071806f04de163c09b85830b39044606b801187020d5c0dc81bf097607540e880cb002204440ad40f7851e0d5c2c380f7037206fc25d81d5019608ac00e40f78b0e09bc1c080ad051a02cc052821301ee09fc11385370a5e171410740f787020d5c0d8814903aa074407b80110686130437f414987020d5c25d84c9036a1bfa03cc11300f2389c21a40d980da03640758e270ade000423f4141815e07d2000c0011c6101be000806e805b0004016413b8002257a09bc001133904d60008e368257000440441238002206a08bc001120d044e00088da821f00044fc410d800227c2083c001143903e60008a1281e7000449140eb800224a206cc00112390356000884c8193000450740c580022822061c00113b102f60008854817300044c140b58002265a058c00113150276000893e8137000447340958002255a049c00112d1024600088cc80f3000446940738002222a038c001136d01b6000892e80d7000450f406980022862033c00113bd017600089be80b700044c840599bf2045408484ab014a177c09781a080af046c02ac5af08b101362088292808b2cc42378bd28083282c0008a1708760f8a01ec001119100d627083ea800b00d40028c97116900ee30782d4806b3bdc43f401789c228c2002c005006a00041b78ef70076289c4cd8017197a306c50180631391005e496855b002d00ee77b854b0002235c74a86eb11a100d60008295000a22d41b78d250e2a317445b834b1b6e1bac459401d80020a5200bc26d1391001600280010b2e01bc27184ab1aee007401a890d13c2148c00b4035800201bc2558d7704da0dbc69287190c56228443581071165007625788b0802f09b44d14005800a2242003c3b91c4617d422a40059dee226a000c017000a076c0ee8001000e00d43e787e100361f5473b8017000a00d40ee800103b61f3c00387e1003a1f5c6fd81170fb100d601a80170076311c0038001000a077401e8149018900f601a80170076311c000800503ba0e2c0b58054806b00ec2778017188e02d40338007000200140ee838b00ae218440e801b09ee20ac148832e800f00ec0008017000a07740ed838b09f201a443b868d00ce311c1b787ed00ae301402a4005800a0004003803504de005c01e81d9008201640224041808200f41d2804d115637ec16988a28083005c01e804d030500f63ea804d00b500d60038001000a005c27c88770fb600744578035114a006c1d288c6806b0014003801d009a22ba003c0b1008202e46238035007a001426d8a4900360d1400382671311001e02080b9188e001c01e800509b601ac02e83b112e5017602080b9016a00f401a8415098e0bbc0fe812313d500d60588041007600f400285ed09f2184c01a805d086e26c201ac03b0b1e13e42f686130a6601641a784db06f2181c38a8c5d0be6159c01a842b00e2113c788403586f200ec303871518ba1c6c322858f09f217b43098c4709b630ac2808095092e00d2020c03b007a000403480d4807b00ec6238001000a136c00b803d03b205ac478403d8fde0edc4094005807a0104465826f002e0004036801d116e001446c8dfb012602744604005802e0004002806c808300f4020826f012201cc002858f00b201e445188ab013a024a03ccd330e2a09c403c88bf0a62148444d8b07064901e669987190cf6145404980c1024e04dc03c409180e637ec002888880e7005c0008eec808300f400b84f900021f6c2058877003a22bc02088b905de231c00d88a5092234cc38a8073112a0c9425b8dd080e73bd401d4041802e13e40008877007637ec46380410152153c0698213010a230a020c01709f200040028876807b02c4033801709f2184c000803b14921a34039884f188e0d144ed898d007a27cc1778277142a006c4dc858f1616162a01ec017000207f4039401d8002010401e4017802e000400e406b892e01a200bc01704de000427c8314806b01ac4c440178862024404d8005013602f401a80910936142445586d91bf6005a04dc0b1017a024402c8727013600d4452409b8b1e026c05ec0c9006b036401a409b817213e46f78538806b024405e80c30002026c02c803506f212d43f08515086206ea061c0bd018602447518058818700043ed40bd816202f4000803b188e030a074c149021903560a4884a818734cc2f080c2817b02c4000803b1bde311c12d884e812302f406a8869017a035400087eb012202c4362890081ab035406cc3790c0e1c6c218873e81ab000405e803d0fda00043e78001016207cc3f740bd817a0ecc06a843101e60f7a05ec3b301aa0244362803b0162036407480bd136103a605880910d8a26d206cc4310d49))) (q (ReplayFast.packedGroup 6 0x2427a8027004a09b42c78015178a0ff41ff8bd5048e2d0a00ac0ad001213cc27a8027003e009426584c904da163c00080e30a162d0c0388055080600541648bd5059e345a00bc439002d009e00082711a2a104200fc025001213d4263826d0b1e002c0568d1504e208a407280e101b6005c00f802916922d7401384030056075c0e28bf9114900ae6cb886e805310bc03a8872804f22a40638872804b002427a826d0b1e002c68a800104e210445d94009801205d400cc03b00650026136858f001608a45d98a7b001200645e280e501be2cb45aa804b004a2e6410582d905b600bc013401994f609b41148019165a00945cc8e1d04160b6416d8bbb005e0144013ccd9172500960148229009e01dc66c8633172632dc11f82411686295c5ea401981c2036c00c4009801609b42c78bb3015a08a45c0802500122e8a012c171165a007e07280e101b62f1400ccb4316aa00ac1ff808b013e18fc351859a801309b42c780ad00120394038851717b50026136858f170209c40558bdb04da163c5e2800b000209c4187860f0622158c5d985af06c629f453d82290732091c11c82411686353c0c98b9300122e64012802717762cb41ee86d6801709c400c801f015600d40218019003e002c0568d15000209b413884c9099613cc2c78045009a0604030841100e32f34596817317010186000801502660b3c6c3404d808a09b42c784f3006a007c00c800b015a3454030804d00a901860218001002a04cc6ad845301ce0d6c13d823f056101565e68ba3030e2cb2026c0550099011600f80a1008901560c2816d17190136601816f1711011601a845301c2006400f80c101b605fc279800b0cbe12ec68a800104e2355c1b18157010209f418884110cb500d600c801f001634540008271008a036c02683110a7a055427980dd082200d2029c4bd16b5013600c801f04e20132022c2710032007c0568001008a013626f8155098a01546ab40458622056200fc4a9003d00d65cf8b9d08462d4a00fcd15110900660058d15000209c407184390876006428b801f093a11f403c804c803f0064285843b08721134288851701c6039400580ad000209c422781010892007c122854501220ad415b827b061d007e030808901ee1a441884019887210ec08080e301ca002c0568d15000209c400f807100862de4225825709be149c01a850f00c203dc125832d06b613540928019073900d62088044803f10e421d810101c6039400580ad1a2a0004138801f0d72095c26f8549006a146c60a84c5002a104422c846d05320d6c07d82b0806b095c2a484df0d7204042878061006a056426f83111dc2183a01ac44b1ab603dc348401f808611f40ac8c5f182a0c4430782491d15002e00081b309ea002c07180df087210ec35581cf020202741c286b909be00340ad849d088630540518dd28017002c01a827100a613d40d984df089a112428e860f06c6007a029c4f50155002e27a8271001a006405380cb0016039c10880aa806b00d416a827100a502b668a80010fa1014e307844d00a5028621c82711aee355a04ec3271c8902462548311005a113c12b853d0b26127423e407986b61134209844f02022f9203ac1d7118901c60b1813100e205940be8b7e80e32cac0b48b2080030004001c4ad095604ea000c2710002046c00e80031aee379a005c5950dbd000e000811b022a09c408880010006063408d801d09be09b41388563182a13cc2218d0f091610ec2aa830900c2170c16582d101ee163c30780a109a61bb2001c0010236007408a800304da09c40d38127001600142b18143085610e421d88e312b62fe404e400b8002046c00e800b08e200ea005c00102360074138826d0006069c093800b008235dc010843b1db20fbc1e884530539008650289b100ea245a005c01d0bda355c21d89508003000427584bb015d0006048800b000609b4138811f004202dc12180a701c608dc12381a90342081c0a2807100de000430b8113080210bc056407182ea131426484cb08b20e241a1829706110086048800b000609b4138807108e210ec0ba81a90342158c07384cb0042093c10f8465059e1bb46ab4071823e01ca000c06f01b20004064840500e100060008078815f02440ba80728017000c136800d001602bc1de8141003a137c21d8d430355024606780908223001444140fb85ae11aa07bc33d0441033e26f813a8123047c442408399ce0022001c07f0106021c07280e101b6024406784e306c612ac29a80c11aee13140bf800302320afa067c09101ca09c46f540c1897e1b82056cbc9184e15bc2004091810e04ea031c2fd01ed00ee048811101f60dac060803b00c627dc77b88bb1882273201dc0910076138c067814d029603ec06080ad0221052e70283a0815b02b445d403b81f60304048811106d604dc01d40c181f6018404883850d56030465e81111d1e1c7414288510c5a085418b870503fa21ec3ee820505f222c2067c091022213d40e88367070a03ec0e780cb019e04dc0608e8f0e3a21443168317071e0bac4ea80db087e20f207dc091026e2542055c51f1aa21462048c0ab00ba0244136805a812303ec04880c481f70dbc1c580ab00ba03ec0878469029304ac64a40fb80de01ac2b880ab00ba034c1c38091018a03ec05e83f9020a153c0838139027e) (q (ReplayFast.packedGroup 6 0x48409681ad09320dec6928011002a1c5438b871b0b4632cc00b822d0c9e195c1178219043606240e5804b0055004e003800f00060014090812d0012018c020400f988200140038003024200244a14007800a310400180090002001c2cf8972800f000c00282fd001e04b400e849900120004003898d1956038c07085bb16021c5c00586cb0952010c23a400f868e1062003c003025a018a002cc410006007c000800505fe3bdc07a8d72800b007c00488e08007000c012801c800700740028003001210e46f78d56800b1f440018005003a10e428f8053001200bc3074005801200740018439000a0304029851f09c2001c6ab4005803a10e428f8009000a036c070807f005203b408c80330c1d001600e84e108723774004801919aa1a2416f81a70052006c1844003803a00b4002800f000600f4009401b9946159434486d2802b15cc4a94013803a158c00a801b00020384010803f017e023c00c801301ae011c1c1870700fa09a200ac0090052005401d80e6802b036c010801901a2033406d801d0002158c0848119079200541c8401b80b20072007c005003a00b400784ab00fe039407080db003a000402980c1003604bc01b803080370c0c13d8097053e0ccc1958e890316214a007c02d000a0c0c6398003800600b2002c01d005a12ac002400d808a35ca002c00b000a00b400e843b003a014c0048309005e355a002c02d0076007401684ab005a0034002802d022a009a002c01d034e007c01380f102be0194000800f01ce10ec004895118e60012006c01d005a007c004800109e61294014801b0876039407180df034e051c09e8023001a088c01a84cd07ee00e40248269064e2a3c0264023828e129401180268037002400d404d910e21ec69b888280930984173820d0b11006e00d801c808f0024014401f8012007c0144045869221ea00ac4ad008d00260248001009e00540268009008a0074028805506a208c404c8b3906a23ac444340558cde19d4629870b0642371c47240518002013c0048045126a148c46e404f800232bc43d8caf0012011410b86b510c901360248009008a00040268caf10f6318c43c404d80920024022800111d224e421389668093007401e801d0c16009428f404584de0074022860b1282002413788df009209bc0008caf014a24c41a88db909ba24f2024c26f10f9011600e81e70015010e1e18018803b00746208072807b10ec005403b810e002a01ac391053d00ce21c851f1b16131427085b90bea1162002c38b000900be2748056801304dc004402b83c207ba014c00104e5009e0d4815900590096254800a80430fbc005401987da002a008c5bb093218a2005c885002232bc0058019122e00cc0088021140e0a1c68288468043002c00884a3018900660058011018a10e405d80e880230064034800b018a0044079803300420064005826f01890086202805c803300a400c8c410042009c1908e951a2a25d2010c70b0c721c0c00c802116720264014802509ba1a7a012cc53004200446bf8920803300840088019124a286c68a80251325009e6208d1b13b9008600589508033006400580210c16281401389b10076101448b40278042002c3058a0505c2009c48b4029804200a4305800b140a15cc68a89848053345452c40219a2a008403d803b00662f6a010c03b006634542c18a5917ad002e00588851a2a24cc00c8c92803713cc25280aa801700ec079836d006601bc035801b033a0174442826d00b639d478085710d2a135c62e8c77001617ba00dc0bd005e00a4015802105e6221400d805d1a661c743168eb305ee016a015c0291bf600ba014c107005e02f4442802b005100be037806b01e600cc1c5812b0cd500ae1778c4100cd00a60fe8020804f00940008932804b123462e8321004a01bc0354025838600cc4428c5d064235fc38e862d090a0fec1d981c300660094621802d050e32ac013853b140d009e137860b182a26f2012c9c104de282a010c019021e008401289ea804300ec019826f135600844fa803b004d00860878439005200cc2b18020805304dc0874027880a244a012cc9312fe345445d40218a62020a00fcc1b0011005e094827901fe11040774015802a3c244b340158ae215bc49a400b80ce169403540098002002c00482728017002c00b834b002a00ec000836f1d1e1c5438e8c5d0c5a1e0405a801f0172008409182f3071d008605480d30a9e0214103401f803e21ea00bc0150012000405840158012034c005801b0a9e00ec00b80f9002a0354010810d003e00f2010c00b0012094c17780c901861a3401e40159a3a04fc09c810d04a60054064401f8206007200bc009002e0dbc0a440178a9e002c2b8835101a6041409f81391d1e18dc38a842b18ba039c2f9828b051a389a00ac28b0675002e03780928013070c04d400184da09c4004806f0002163c29c4001801200741ad806f000209b4138800b011a00b404a81d7022e01b41cf80ea80170024039800904e201bc136858f0c26007400082291cba02cc676810b023a0124171813500be39c46058b3b183a0a941a08bf68013002c056826d04e2163c00484c709ea007c00b8027165a00540128bc50876142c0388bcd024e061c01089bb0b222482012c009002a0094136858f09ea009c114842b09862e4c12086ba802b) (ReplayFast.packedGroup 2 0x4800d000221ec6208009000e002c0028003003e000400788f712f2075c330400f801200360038daa8013001400489550017007427981750015001e17f8002800b001400180090002220c17f800c800b003c0018005000e00240098def195637c404c80fd05fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22145 : (runProg 6 (evenMask 217) (s22145,get4 s22145 0) p22145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [12] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h39 h52 h56 h60 h63 h64 h72 h80 h84 h88 h103 h106 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u51 := (R u60 (R u56 (R u52 Z2633 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2639 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2645 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2646 52) 56) 60)
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s22145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4941 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,Z5678,Z934,Z934⟩,⟨Z1940,(R Z7711 u64 64),Z1940,Z1940⟩,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩,⟨⟨(R u72 Z174 72),(R (R (R Z5076 u14 14) u20 20) u84 84),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1304,(R Z6341 u80 80),Z1304,Z1304⟩,Z2224,Z3564⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z5224,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1440,Z6682,Z1440,Z1440⟩,(R (R Z2456 u47 47) u64 64),Z3868⟩,⟨⟨Z582,Z5445,Z582,Z582⟩,⟨(R u93 Z1582 93),(R (R Z7303 u55 55) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2783 u120 120),(R (R Z4277 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,Z4968,Z35,Z35⟩,⟨(R u93 Z1077 93),Z5802,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1976,(R Z7808 u55 55),Z1976,Z1976⟩,Z3325⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z5102 u14 14),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1345,Z6430,Z1345,Z1345⟩,(R u106 Z2272 106),Z3633⟩,⟨⟨(R u106 Z504 106),(R Z5268 u36 36),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1477 29),(R Z6764 u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2487 u80 80),(R Z4052 u14 14)⟩,⟨⟨(R Z613 u80 80),Z5512,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u88 Z1650 88),(R Z7437 u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2946,(R Z4431 u36 36)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4996,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1134 88),Z6082,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u45 Z2096 45),Z3380⟩,⟨⟨Z300,(R Z5136 u14 14),Z300,Z300⟩,⟨Z1370,Z6544,Z1370,Z1370⟩,(R u109 Z2316 109),Z3684⟩,⟨⟨Z544,(R (R Z5338 u20 20) u84 84),Z544,Z544⟩,⟨(R u93 Z1498 93),(R Z6941 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2521 113),(R Z4135 u14 14)⟩,⟨⟨Z722,(R Z5549 u36 36),Z722,Z722⟩,⟨Z1761,(R Z7461 u80 80),Z1761,Z1761⟩,(R u63 Z3018 63),(R Z4583 u36 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5045,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1183 88),(R Z6232 u64 64),(R u88 Z1183 88),(R u88 Z1183 88)⟩,Z2189,Z3495⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z5197 u20 20) u84 84),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1408,Z6610,Z1408,Z1408⟩,(R u109 Z2357 109),Z3763⟩,⟨⟨Z565,(R (R (R Z5380 u20 20) u36 36) u84 84),Z565,Z565⟩,⟨(R u93 Z1534 93),(R Z7163 u55 55),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2714 113),Z4211⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5619,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1857,Z7493,Z1857,Z1857⟩,(R u60 Z3068 60),(R Z4915 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4947 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z962 u51 51),(R Z5712 u36 36),(R Z962 u51 51),(R Z962 u51 51)⟩,⟨Z1947,Z7725,Z1947,Z1947⟩,(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩,⟨⟨(R Z191 u84 84),(R (R (R Z5082 u14 14) u20 20) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1321,(R (R Z6348 u64 64) u80 80),Z1321,Z1321⟩,Z2237,Z3578⟩,⟨⟨(R u106 Z489 106),Z5233,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6696 u55 55),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R (R Z2460 u47 47) u64 64),Z3876⟩,⟨⟨Z589,Z5458,Z589,Z589⟩,⟨(R Z1604 u127 127),(R Z7349 u55 55),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z4306 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4974,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R Z5972 u80 80),Z1095,Z1095⟩,⟨(R (R (R u39 Z2003 39) u47 47) u55 55),(R Z7813 u55 55),(R (R (R u39 Z2003 39) u47 47) u55 55),(R (R (R u39 Z2003 39) u47 47) u55 55)⟩,Z3333⟩,⟨⟨(R u72 Z277 72),(R Z5106 u14 14),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1349,Z6500,Z1349,Z1349⟩,(R u106 Z2279 106),Z3641⟩,⟨⟨Z516,Z5280,Z516,Z516⟩,⟨(R u93 Z1485 93),(R Z6782 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2508 113),Z4063⟩,⟨⟨(R Z617 u80 80),Z5521,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7443 u64 64) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2979,Z4448⟩⟩,⟨⟨⟨Z88,Z5003,Z88,Z88⟩,⟨Z1140,Z6150,Z1140,Z1140⟩,(R u106 Z2164 106),Z3417⟩,⟨⟨(R Z321 u8 8),(R Z5143 u14 14),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1389,Z6560,Z1389,Z1389⟩,(R u109 Z2320 109),Z3718⟩,⟨⟨Z548,(R (R Z5347 u20 20) u84 84),Z548,Z548⟩,⟨(R u29 Z1502 29),(R Z7012 u55 55),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2556 113),(R Z4148 u14 14)⟩,⟨⟨(R Z748 u47 47),Z5575,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R Z1812 u103 103),(R (R Z7467 u64 64) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R (R Z3048 u124 124) u127 127),Z4615⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5059 u14 14),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1200,(R Z6280 u55 55),Z1200,Z1200⟩,Z2199,Z3503⟩,⟨⟨(R u1 Z408 1),(R (R Z5206 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,Z6624,Z1412,Z1412⟩,(R u109 (R u106 Z2361 106) 109),Z3773⟩,⟨⟨Z569,(R (R Z5410 u20 20) u84 84),Z569,Z569⟩,⟨(R u29 Z1554 29),Z7181,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u56 Z2736 56),Z4231⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5645,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1866,Z7539,Z1866,Z1866⟩,(R u109 (R u93 Z3150 93) 109),Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4954,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z986 u84 84),Z5723,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1960,(R Z7744 u55 55),Z1960,Z1960⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u65 Z227 65),(R Z5089 u14 14),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,Z6382,Z1330,Z1330⟩,Z2241,Z3613⟩,⟨⟨Z496,Z5247,Z496,Z496⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6706 u64 64),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,Z2472,Z3880⟩,⟨⟨Z599,(R Z5468 u36 36),Z599,Z599⟩,⟨(R Z1629 u64 64),(R Z7403 u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4981 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1119 u24 24),Z6012,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z7829 u55 55) u64 64),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,Z3351⟩,⟨⟨(R u72 Z286 72),(R (R Z5117 u14 14) u36 36),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1355,Z6516,Z1355,Z1355⟩,(R Z2293 u124 124),Z3649⟩,⟨⟨Z531,(R (R Z5313 u20 20) u84 84),Z531,Z531⟩,⟨(R u93 Z1489 93),(R (R Z6792 u64 64) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2512 113),Z4087⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5532 u36 36),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7448 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u106 Z2992 106),(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5012 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1165,Z6184,Z1165,Z1165⟩,(R u106 Z2178 106),Z3460⟩,⟨⟨(R u72 Z332 72),(R Z5159 u14 14),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1393,Z6576,Z1393,Z1393⟩,(R u109 Z2325 109),Z3735⟩,⟨⟨Z556,(R (R (R Z5363 u20 20) u36 36) u84 84),Z556,Z556⟩,⟨(R u29 Z1509 29),(R (R Z7033 u55 55) u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2613 113),(R Z4156 u14 14)⟩,⟨⟨(R Z773 u80 80),Z5592,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1817 u103 103),(R Z7472 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u60 (R u52 Z3054 52) 60),(R (R (R Z4905 u14 14) u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5063 u14 14) u36 36),Z141,Z141⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z6316 u80 80),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,(R Z2211 u47 47),Z3528⟩,⟨⟨(R u65 Z434 65),Z5211,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1417 60),(R Z6640 u55 55),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2365 109),Z3829⟩,⟨⟨Z573,Z5431,Z573,Z573⟩,⟨(R u29 Z1564 29),(R Z7200 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u56 Z2749 56),(R (R Z4256 u20 20) u84 84)⟩,⟨⟨(R (R Z906 u20 20) u50 50),Z5658,(R (R Z906 u20 20) u50 50),(R (R Z906 u20 20) u50 50)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7544,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R Z3181 u61 61) u64 64),(R Z4927 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4960,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1050 29),(R Z5756 u36 36),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1972,(R Z7787 u55 55),Z1972,Z1972⟩,Z3317⟩,⟨⟨Z247,(R Z5093 u14 14),Z247,Z247⟩,⟨Z1341,Z6408,Z1341,Z1341⟩,(R u60 Z2252 60),Z3618⟩,⟨⟨(R u106 Z500 106),Z5259,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u29 Z1471 29),(R Z6749 u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R Z2483 u80 80),Z3884⟩,⟨⟨Z606,Z5479,Z606,Z606⟩,⟨Z1639,(R (R Z7419 u55 55) u80 80),Z1639,Z1639⟩,Z2893,Z4362⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4989,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1125 88),(R Z6028 u64 64),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u72 Z2071 72),Z7846,(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z3357⟩,⟨⟨Z290,(R Z5127 u14 14),Z290,Z290⟩,⟨Z1359,(R Z6532 u64 64),Z1359,Z1359⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3675⟩,⟨⟨Z539,(R (R Z5325 u20 20) u84 84),Z539,Z539⟩,⟨(R u93 Z1493 93),Z6876,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2516 113),(R Z4124 u14 14)⟩,⟨⟨(R Z718 u80 80),Z5540,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u106 Z1749 106),(R Z7454 u80 80),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u60 Z3003 60),(R Z4555 u36 36)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5023,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1178 88),Z6208,(R u88 Z1178 88),(R u88 Z1178 88)⟩,(R u106 Z2185 106),Z3470⟩,⟨⟨(R u72 Z383 72),(R Z5181 u14 14),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1400,Z6592,Z1400,Z1400⟩,(R u45 Z2331 45),Z3758⟩,⟨⟨Z561,(R (R Z5371 u20 20) u84 84),Z561,Z561⟩,⟨(R u93 Z1530 93),(R (R Z7081 u64 64) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2617 113),(R Z4172 u14 14)⟩,⟨⟨Z784,Z5603,Z784,Z784⟩,⟨Z1849,(R (R Z7484 u55 55) u80 80),Z1849,Z1849⟩,(R u60 (R u52 Z3061 52) 60),(R Z4909 u14 14)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5071 u14 14),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u29 Z1260 29),(R Z6332 u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2217,Z3538⟩,⟨⟨(R u65 Z447 65),Z5217,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1425,(R Z6674 u55 55),Z1425,Z1425⟩,Z2435,Z3859⟩,⟨⟨Z578,Z5437,Z578,Z578⟩,⟨(R u63 (R u29 Z1568 29) 63),Z7285,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,Z2778,(R (R Z4272 u20 20) u84 84)⟩,⟨⟨(R Z930 u84 84),(R Z5667 u36 36),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1920 u103 103),Z7625,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3198,Z4935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4942 u20 20) u36 36) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z936,Z5696,Z936,Z936⟩,⟨Z1943,(R Z7714 u55 55),Z1943,Z1943⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩,⟨⟨(R u72 Z178 72),(R (R (R Z5077 u14 14) u20 20) u84 84),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1307,(R Z6342 u80 80),Z1307,Z1307⟩,Z2225,Z3566⟩,⟨⟨(R Z483 u42 42),Z5226,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1442,(R Z6688 u64 64),Z1442,Z1442⟩,(R Z2457 u47 47),Z3873⟩,⟨⟨Z583,Z5449,Z583,Z583⟩,⟨(R u93 Z1590 93),(R Z7305 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2784 u120 120),(R (R Z4280 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4969 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),Z5805,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1984 39),Z7809,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3327⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z5103 u14 14),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1346,Z6432,Z1346,Z1346⟩,Z2273,Z3635⟩,⟨⟨(R u106 Z505 106),(R Z5272 u36 36),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1478 29),Z6768,(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R (R (R u49 Z2505 49) u50 50) u51 51),Z4055⟩,⟨⟨(R Z614 u80 80),Z5515,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z7440 u55 55) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u60 Z2950 60),(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4997,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1135 88),Z6084,(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u109 (R u106 Z2110 106) 109),Z3384⟩,⟨⟨(R u39 Z316 39),(R (R Z5138 u14 14) u36 36),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1380,Z6550,Z1380,Z1380⟩,(R u109 Z2317 109),Z3686⟩,⟨⟨Z545,(R (R Z5341 u20 20) u84 84),Z545,Z545⟩,⟨(R u93 Z1499 93),(R (R Z6942 u55 55) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2553 113),(R Z4136 u14 14)⟩,⟨⟨Z724,Z5554,Z724,Z724⟩,⟨Z1765,(R Z7463 u80 80),Z1765,Z1765⟩,Z3041,(R Z4584 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5049,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1184 88),(R Z6236 u80 80),(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2191,Z3496⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R (R Z5198 u20 20) u36 36) u84 84),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1409,Z6612,Z1409,Z1409⟩,(R u109 Z2358 109),Z3764⟩,⟨⟨Z566,(R (R Z5384 u20 20) u84 84),Z566,Z566⟩,⟨(R u93 Z1535 93),Z7165,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2720 113),(R Z4215 u36 36)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5620,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,Z7514,Z1859,Z1859⟩,(R u60 (R u52 Z3072 52) 60),(R Z4916 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4950 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z983 u84 84),(R Z5715 u36 36),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1948,(R (R Z7729 u55 55) u64 64),Z1948,Z1948⟩,Z3306⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5083 u14 14) u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1322,Z6360,Z1322,Z1322⟩,Z2238,Z3589⟩,⟨⟨Z491,Z5238,Z491,Z491⟩,⟨(R Z1462 u124 124),(R (R Z6697 u55 55) u64 64),(R Z1462 u124 124),(R Z1462 u124 124)⟩,Z2466,Z3877⟩,⟨⟨Z593,Z5459,Z593,Z593⟩,⟨Z1606,(R Z7352 u64 64),Z1606,Z1606⟩,(R (R Z2835 u120 120) u127 127),(R (R Z4307 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4977,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z5988,Z1114,Z1114⟩,⟨Z2030,(R (R Z7814 u55 55) u64 64),Z2030,Z2030⟩,Z3335⟩,⟨⟨Z281,(R Z5109 u14 14),Z281,Z281⟩,⟨Z1351,Z6504,Z1351,Z1351⟩,(R u106 Z2281 106),Z3642⟩,⟨⟨Z518,Z5283,Z518,Z518⟩,⟨(R u93 Z1486 93),(R Z6786 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2509 113),Z4079⟩,⟨⟨Z618,(R Z5522 u36 36),Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7444 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u106 Z2989 106),Z4463⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5006,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,(R Z6168 u64 64),Z1146,Z1146⟩,(R u106 Z2171 106),Z3424⟩,⟨⟨(R u72 Z328 72),(R Z5146 u14 14),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1390,Z6564,Z1390,Z1390⟩,(R u109 Z2321 109),Z3719⟩,⟨⟨Z550,(R (R Z5350 u20 20) u84 84),Z550,Z550⟩,⟨(R u29 Z1504 29),(R Z7015 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2557 113),(R (R Z4151 u14 14) u36 36)⟩,⟨⟨(R Z750 u47 47),Z5587,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1813 u103 103),(R Z7469 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z3049 u124 124),Z4616⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5060 u14 14),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1229 88),(R Z6292 u64 64),(R u88 Z1229 88),(R u88 Z1229 88)⟩,Z2203,Z3505⟩,⟨⟨(R u1 Z414 1),Z5208,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,(R Z6628 u64 64),Z1413,Z1413⟩,(R u109 (R u106 Z2362 106) 109),Z3823⟩,⟨⟨Z570,Z5418,Z570,Z570⟩,⟨(R u29 Z1555 29),(R Z7187 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u56 Z2737 56),Z4235⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5653 u36 36),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1867 u116 116),Z7541,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u109 (R u93 Z3151 93) 109),Z4923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4955,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,Z5738,Z988,Z988⟩,⟨Z1962,(R Z7747 u64 64),Z1962,Z1962⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u65 Z232 65),(R Z5090 u14 14),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1335,Z6392,Z1335,Z1335⟩,Z2242,Z3614⟩,⟨⟨Z497,(R Z5248 u36 36),Z497,Z497⟩,⟨(R u29 Z1468 29),(R Z6708 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2473,Z3881⟩,⟨⟨Z600,(R Z5471 u36 36),Z600,Z600⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z7407 u55 55) u80 80),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R (R Z2839 u103 103) u127 127),Z4334⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4982,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1121 u24 24),(R Z6013 u55 55),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u56 Z2044 56),Z7830,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3352⟩,⟨⟨(R u72 Z287 72),(R Z5118 u14 14),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1356,(R Z6520 u55 55),Z1356,Z1356⟩,(R u45 Z2298 45),Z3651⟩,⟨⟨Z533,(R (R (R Z5317 u20 20) u36 36) u84 84),Z533,Z533⟩,⟨(R u93 Z1490 93),Z6798,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2513 113),Z4099⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5533,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7449 u55 55) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2994 u124 124),Z4519⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5015 u36 36),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1172 u24 24) u55 55),Z6192,(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,(R u106 Z2182 106),Z3463⟩,⟨⟨(R u72 Z334 72),(R Z5160 u14 14),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1394,Z6582,Z1394,Z1394⟩,(R u109 Z2326 109),Z3739⟩,⟨⟨Z557,(R (R Z5364 u20 20) u84 84),Z557,Z557⟩,⟨(R u93 Z1527 93),(R Z7071 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2614 113),(R Z4167 u14 14)⟩,⟨⟨(R Z774 u80 80),Z5596,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1845,(R (R Z7473 u64 64) u80 80),Z1845,Z1845⟩,(R u60 Z3055 60),(R Z4906 u14 14)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z5064 u14 14),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R Z6318 u80 80),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,(R Z2212 u47 47),Z3530⟩,⟨⟨(R u65 Z440 65),(R Z5212 u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1419,Z6644,Z1419,Z1419⟩,(R u109 Z2409 109),Z3830⟩,⟨⟨Z574,Z5432,Z574,Z574⟩,⟨(R u29 Z1565 29),Z7207,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u56 Z2750 56),(R (R Z4258 u20 20) u84 84)⟩,⟨⟨(R (R Z907 u20 20) u50 50),Z5661,(R (R Z907 u20 20) u50 50),(R (R Z907 u20 20) u50 50)⟩,⟨(R u109 Z1905 109),(R Z7545 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z3182 u61 61) u64 64),Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4961,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1051 29),(R Z5759 u36 36),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1973,Z7789,Z1973,Z1973⟩,Z3318⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z5096 u14 14),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1342,Z6412,Z1342,Z1342⟩,(R u60 Z2261 60),Z3619⟩,⟨⟨(R u106 Z501 106),Z5262,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u29 Z1473 29),Z6753,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R Z2484 u80 80),Z3885⟩,⟨⟨Z607,Z5497,Z607,Z607⟩,⟨(R u88 Z1641 88),(R Z7421 u80 80),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u113 Z2921 113),Z4364⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4991,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,(R Z6044 u80 80),Z1131,Z1131⟩,⟨(R u72 Z2074 72),(R Z7848 u64 64),(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z3359⟩,⟨⟨Z291,(R (R Z5128 u14 14) u36 36),Z291,Z291⟩,⟨Z1360,Z6536,Z1360,Z1360⟩,(R u109 Z2313 109),Z3677⟩,⟨⟨Z541,(R (R (R Z5330 u20 20) u36 36) u84 84),Z541,Z541⟩,⟨(R u93 Z1495 93),(R (R Z6880 u55 55) u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2517 113),(R (R (R Z4126 u14 14) u20 20) u84 84)⟩,⟨⟨(R Z719 u80 80),(R Z5542 u36 36),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1750,(R (R Z7457 u55 55) u80 80),Z1750,Z1750⟩,(R u63 (R u60 Z3005 60) 63),(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5024,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1179 88),Z6214,(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R u106 Z2186 106),Z3471⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5185 u14 14),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1403,Z6596,Z1403,Z1403⟩,(R u45 Z2332 45),Z3759⟩,⟨⟨Z562,(R (R (R Z5373 u20 20) u36 36) u84 84),Z562,Z562⟩,⟨(R u93 Z1531 93),Z7087,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2681,(R Z4183 u14 14)⟩,⟨⟨Z787,Z5606,Z787,Z787⟩,⟨Z1851,(R (R (R Z7485 u55 55) u64 64) u80 80),Z1851,Z1851⟩,(R u60 Z3062 60),(R Z4910 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z5073 u14 14) u20 20) u84 84),(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨(R u93 Z1281 93),(R (R Z6334 u55 55) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2220,Z3540⟩,⟨⟨Z455,Z5220,Z455,Z455⟩,⟨(R u60 Z1426 60),(R Z6676 u55 55),(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2446,Z3860⟩,⟨⟨Z579,Z5441,Z579,Z579⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z7296 u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,Z2780,(R (R (R Z4274 u20 20) u36 36) u84 84)⟩,⟨⟨(R Z931 u84 84),(R Z5670 u36 36),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1924,Z7705,Z1924,Z1924⟩,Z3207,(R (R Z4937 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4943 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z959 u20 20) u51 51),(R Z5708 u36 36),(R (R Z959 u20 20) u51 51),(R (R Z959 u20 20) u51 51)⟩,⟨Z1945,Z7715,Z1945,Z1945⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u72 Z180 72),(R (R (R (R Z5078 u14 14) u20 20) u36 36) u84 84),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1315,(R Z6344 u80 80),Z1315,Z1315⟩,Z2235,Z3574⟩,⟨⟨Z486,Z5229,Z486,Z486⟩,⟨Z1445,(R Z6692 u55 55),Z1445,Z1445⟩,(R (R Z2458 u47 47) u64 64),Z3874⟩,⟨⟨Z584,(R Z5454 u36 36),Z584,Z584⟩,⟨(R u93 Z1591 93),(R (R Z7306 u64 64) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2785,(R (R Z4295 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4970,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),Z5809,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),Z7810,(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩,Z3328⟩,⟨⟨(R u72 Z275 72),(R Z5104 u14 14),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1347,(R Z6448 u64 64),Z1347,Z1347⟩,Z2275,Z3637⟩,⟨⟨Z506,(R Z5275 u36 36),Z506,Z506⟩,⟨(R (R u29 Z1483 29) u61 61),Z6772,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2506 113),(R (R Z4058 u20 20) u84 84)⟩,⟨⟨Z615,Z5516,Z615,Z615⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7441 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u60 Z2959 60),Z4435⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5000,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1136 88),Z6092,(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R u109 (R u106 Z2116 106) 109),Z3403⟩,⟨⟨(R u39 Z319 39),(R Z5139 u14 14),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1383,Z6552,Z1383,Z1383⟩,(R u109 Z2318 109),Z3688⟩,⟨⟨Z546,(R (R (R Z5342 u20 20) u36 36) u84 84),Z546,Z546⟩,⟨Z1500,(R Z6944 u80 80),Z1500,Z1500⟩,(R u113 Z2554 113),(R Z4140 u14 14)⟩,⟨⟨Z729,Z5557,Z729,Z729⟩,⟨(R (R Z1789 u36 36) u51 51),(R (R Z7464 u55 55) u80 80),(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,(R (R Z3046 u124 124) u127 127),Z4599⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5057 u14 14) u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1186,Z6244,Z1186,Z1186⟩,Z2197,Z3498⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5199 u20 20) u84 84),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1410,(R Z6616 u55 55),Z1410,Z1410⟩,(R u109 Z2359 109),Z3765⟩,⟨⟨Z567,(R (R Z5385 u20 20) u84 84),Z567,Z567⟩,⟨(R u93 Z1536 93),(R Z7173 u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2731,(R Z4216 u36 36)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5623,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1862,Z7523,Z1862,Z1862⟩,(R (R u60 Z3075 60) u64 64),(R Z4919 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4952,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z984 u84 84),Z5719,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1949,Z7730,Z1949,Z1949⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5086 u14 14) u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1323,Z6370,Z1323,Z1323⟩,Z2239,Z3591⟩,⟨⟨(R u106 Z492 106),Z5241,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z6700 u55 55) u64 64),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,Z2467,Z3878⟩,⟨⟨Z594,Z5462,Z594,Z594⟩,⟨Z1612,(R Z7379 u55 55),Z1612,Z1612⟩,(R (R Z2836 u103 103) u120 120),Z4318⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4979,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1117 u24 24),Z5996,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z2032 39),Z7825,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3339⟩,⟨⟨(R u72 Z284 72),(R Z5113 u14 14),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1353,Z6508,Z1353,Z1353⟩,(R u106 Z2283 106),Z3644⟩,⟨⟨Z519,Z5301,Z519,Z519⟩,⟨(R u93 Z1487 93),(R (R Z6789 u55 55) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2510 113),(R Z4083 u36 36)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5523,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7445 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2990,Z4471⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5007,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,(R Z6176 u80 80),Z1148,Z1148⟩,(R u106 Z2176 106),Z3427⟩,⟨⟨(R u72 Z329 72),(R (R Z5152 u14 14) u36 36),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1391,(R Z6568 u64 64),Z1391,Z1391⟩,(R u109 Z2322 109),Z3722⟩,⟨⟨Z551,(R (R (R Z5353 u20 20) u36 36) u84 84),Z551,Z551⟩,⟨(R u29 Z1505 29),(R Z7021 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2558 113),(R (R Z4152 u14 14) u36 36)⟩,⟨⟨(R Z771 u80 80),(R Z5588 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1814 u103 103),(R (R Z7470 u55 55) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R Z3050 u124 124) u127 127),Z4687⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5061 u14 14),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z6300 u80 80),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,Z2209,Z3506⟩,⟨⟨(R u1 Z415 1),Z5209,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1414,Z6634,Z1414,Z1414⟩,(R u109 Z2363 109),Z3826⟩,⟨⟨Z571,Z5420,Z571,Z571⟩,⟨(R u29 Z1556 29),(R Z7191 u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2743,Z4247⟩,⟨⟨Z883,Z5654,Z883,Z883⟩,⟨(R Z1869 u116 116),(R Z7542 u55 55),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3158,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4956 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z5741,Z1042,Z1042⟩,⟨Z1969,Z7761,Z1969,Z1969⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u65 Z233 65),(R Z5091 u14 14),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1336,Z6396,Z1336,Z1336⟩,(R u60 Z2248 60),Z3615⟩,⟨⟨(R u106 Z498 106),Z5249,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u29 Z1469 29),(R Z6712 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2475,Z3882⟩,⟨⟨Z601,Z5475,Z601,Z601⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z7409 u80 80),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,(R u56 (R u52 Z2852 52) 56),Z4336⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4985,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1122 88),(R Z6016 u55 55),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2067,(R Z7844 u55 55),Z2067,Z2067⟩,Z3353⟩,⟨⟨(R u72 Z288 72),(R Z5121 u14 14),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1357,Z6524,Z1357,Z1357⟩,(R u45 Z2299 45),Z3671⟩,⟨⟨Z534,(R (R Z5318 u20 20) u84 84),Z534,Z534⟩,⟨(R u93 Z1491 93),Z6832,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2514 113),Z4115⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5536,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z7451 u80 80),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,Z2999,Z4531⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5016 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1175 88),Z6200,(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u106 Z2183 106),Z3464⟩,⟨⟨(R Z352 u103 103),(R Z5163 u14 14),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1395,Z6584,Z1395,Z1395⟩,(R u109 Z2328 109),Z3741⟩,⟨⟨Z559,(R (R Z5367 u20 20) u84 84),Z559,Z559⟩,⟨(R u93 Z1528 93),(R (R Z7078 u55 55) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2615 113),(R Z4168 u14 14)⟩,⟨⟨Z776,(R Z5598 u36 36),Z776,Z776⟩,⟨Z1846,(R (R Z7479 u55 55) u80 80),Z1846,Z1846⟩,(R u60 Z3056 60),(R Z4907 u14 14)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5067 u14 14),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1254,(R Z6320 u80 80),Z1254,Z1254⟩,(R Z2214 u47 47),Z3531⟩,⟨⟨(R u65 Z441 65),Z5213,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1420 60),Z6648,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2412 109),Z3854⟩,⟨⟨Z576,(R Z5433 u36 36),Z576,Z576⟩,⟨(R u63 (R u29 Z1566 29) 63),Z7241,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,Z2754,(R (R Z4266 u20 20) u84 84)⟩,⟨⟨Z926,(R Z5663 u36 36),Z926,Z926⟩,⟨(R u109 Z1906 109),Z7559,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3195,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4964,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),(R Z5774 u36 36),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1974,(R (R Z7793 u55 55) u64 64),Z1974,Z1974⟩,Z3319⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z5097 u14 14),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1343,Z6416,Z1343,Z1343⟩,(R u106 Z2269 106),Z3620⟩,⟨⟨Z502,Z5263,Z502,Z502⟩,⟨(R u29 Z1474 29),Z6757,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R Z2485 u80 80),Z3886⟩,⟨⟨Z611,Z5501,Z611,Z611⟩,⟨Z1645,(R Z7435 u80 80),Z1645,Z1645⟩,(R u113 Z2928 113),(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4992 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1132 88),Z6060,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7850 u55 55) u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3373⟩,⟨⟨Z293,(R Z5129 u14 14),Z293,Z293⟩,⟨Z1368,Z6540,Z1368,Z1368⟩,(R u109 Z2314 109),Z3680⟩,⟨⟨Z542,(R (R Z5331 u20 20) u84 84),Z542,Z542⟩,⟨(R u93 Z1496 93),(R Z6936 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2518 113),(R Z4131 u14 14)⟩,⟨⟨(R Z720 u80 80),(R Z5545 u36 36),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u106 Z1753 106),(R Z7459 u80 80),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u63 (R u60 Z3006 60) 63),(R Z4567 u36 36)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5027,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1180 88),Z6216,(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u106 Z2187 106),Z3488⟩,⟨⟨(R u72 Z386 72),(R (R Z5193 u20 20) u84 84),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1406,(R Z6600 u64 64),Z1406,Z1406⟩,(R u45 Z2337 45),Z3761⟩,⟨⟨Z563,(R (R (R Z5376 u20 20) u36 36) u84 84),Z563,Z563⟩,⟨(R u93 Z1532 93),(R Z7148 u55 55),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2708 113),(R Z4184 u14 14)⟩,⟨⟨Z796,(R Z5608 u36 36),Z796,Z796⟩,⟨Z1853,(R Z7486 u80 80),Z1853,Z1853⟩,(R u60 (R u52 Z3066 52) 60),(R (R Z4911 u14 14) u36 36)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),(R (R (R Z5074 u14 14) u20 20) u84 84),(R (R (R Z167 u8 8) u20 20) u36 36),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨(R u93 Z1286 93),(R (R Z6336 u55 55) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2221,Z3542⟩,⟨⟨Z459,Z5222,Z459,Z459⟩,⟨(R u60 Z1429 60),Z6678,(R u60 Z1429 60),(R u60 Z1429 60)⟩,Z2448,Z3861⟩,⟨⟨Z580,Z5443,Z580,Z580⟩,⟨(R u93 Z1580 93),(R Z7298 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2781 u120 120),(R (R (R Z4275 u20 20) u36 36) u84 84)⟩,⟨⟨(R Z932 u84 84),Z5674,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1936,Z7707,Z1936,Z1936⟩,Z3208,(R (R Z4939 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4946 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z960 u20 20) u51 51),(R Z5711 u36 36),(R (R Z960 u20 20) u51 51),(R (R Z960 u20 20) u51 51)⟩,⟨Z1946,Z7716,Z1946,Z1946⟩,(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩,⟨⟨(R u72 Z185 72),(R (R (R Z5079 u14 14) u20 20) u84 84),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1316,(R (R Z6346 u64 64) u80 80),Z1316,Z1316⟩,Z2236,Z3575⟩,⟨⟨Z488,Z5230,Z488,Z488⟩,⟨Z1451,(R Z6693 u55 55),Z1451,Z1451⟩,(R (R Z2459 u47 47) u64 64),Z3875⟩,⟨⟨Z585,Z5455,Z585,Z585⟩,⟨(R u93 Z1593 93),Z7312,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2786 u120 120),(R (R Z4296 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4973,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1091,Z5855,Z1091,Z1091⟩,⟨(R (R (R u39 Z2001 39) u47 47) u55 55),(R Z7811 u64 64),(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R u39 Z2001 39) u47 47) u55 55)⟩,Z3331⟩,⟨⟨(R u72 Z276 72),(R (R Z5105 u14 14) u36 36),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1348,Z6496,Z1348,Z1348⟩,Z2277,Z3639⟩,⟨⟨Z512,Z5279,Z512,Z512⟩,⟨(R u93 Z1484 93),(R Z6778 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2507 113),(R (R Z4060 u20 20) u84 84)⟩,⟨⟨(R Z616 u80 80),Z5519,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7442 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u106 Z2978 106),Z4447⟩⟩,⟨⟨⟨Z87,(R Z5002 u36 36),Z87,Z87⟩,⟨(R u88 Z1137 88),(R Z6100 u64 64),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u109 Z2122 109),Z3413⟩,⟨⟨(R u39 Z320 39),(R Z5142 u14 14),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1388,(R Z6556 u55 55),Z1388,Z1388⟩,(R u109 Z2319 109),Z3716⟩,⟨⟨Z547,(R (R Z5343 u20 20) u84 84),Z547,Z547⟩,⟨(R u29 Z1501 29),Z6951,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2555 113),(R Z4147 u14 14)⟩,⟨⟨(R Z747 u47 47),Z5572,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1800,(R Z7466 u80 80),Z1800,Z1800⟩,(R (R Z3047 u124 124) u127 127),Z4614⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5058 u14 14),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1191,Z6274,Z1191,Z1191⟩,Z2198,Z3500⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z5203 u20 20) u84 84),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1411,Z6620,Z1411,Z1411⟩,(R u109 (R u106 Z2360 106) 109),Z3767⟩,⟨⟨Z568,(R (R Z5388 u20 20) u84 84),Z568,Z568⟩,⟨Z1553,Z7177,Z1553,Z1553⟩,Z2734,Z4219⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5641,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1865 u116 116),Z7531,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z4921 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4953,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z985 u84 84),Z5720,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1950,(R Z7732 u64 64),Z1950,Z1950⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨(R u65 Z226 65),(R Z5088 u14 14),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,Z6372,Z1327,Z1327⟩,Z2240,Z3596⟩,⟨⟨(R u106 Z495 106),Z5242,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6704,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,Z2469,Z3879⟩,⟨⟨Z595,(R Z5464 u36 36),Z595,Z595⟩,⟨(R (R Z1628 u24 24) u64 64),Z7390,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),Z4327⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4980,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1118 u24 24),Z6010,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z7826 u64 64),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,Z3341⟩,⟨⟨(R u72 Z285 72),(R Z5116 u14 14),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1354,Z6514,Z1354,Z1354⟩,Z2286,Z3647⟩,⟨⟨Z522,Z5305,Z522,Z522⟩,⟨(R u93 Z1488 93),(R Z6791 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2511 113),(R Z4084 u36 36)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5526,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7446 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u106 Z2991 106),(R Z4515 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5010,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1160,Z6180,Z1160,Z1160⟩,(R u106 Z2177 106),Z3434⟩,⟨⟨(R u72 Z331 72),(R (R Z5155 u14 14) u36 36),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1392,Z6572,Z1392,Z1392⟩,(R u109 Z2323 109),Z3733⟩,⟨⟨Z555,(R (R Z5358 u20 20) u84 84),Z555,Z555⟩,⟨(R u29 Z1507 29),Z7029,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2612 113),(R Z4155 u14 14)⟩,⟨⟨(R Z772 u80 80),Z5589,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1815,(R Z7471 u80 80),Z1815,Z1815⟩,(R Z3051 u127 127),(R Z4904 u14 14)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5062 u14 14),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z6308 u80 80),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,(R Z2210 u47 47),Z3527⟩,⟨⟨Z429,Z5210,Z429,Z429⟩,⟨Z1416,Z6636,Z1416,Z1416⟩,(R u109 Z2364 109),Z3827⟩,⟨⟨Z572,Z5422,Z572,Z572⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z7195 u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u56 Z2748 56),(R (R Z4254 u20 20) u84 84)⟩,⟨⟨Z900,Z5657,Z900,Z900⟩,⟨(R Z1870 u116 116),Z7543,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R (R Z3180 u61 61) u64 64),Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4957,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),Z5745,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1971,(R Z7781 u64 64),Z1971,Z1971⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z244,(R (R Z5092 u14 14) u36 36),Z244,Z244⟩,⟨Z1337,(R Z6400 u64 64),Z1337,Z1337⟩,Z2249,Z3617⟩,⟨⟨Z499,(R Z5258 u36 36),Z499,Z499⟩,⟨(R u29 Z1470 29),Z6748,(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2478,Z3883⟩,⟨⟨Z605,Z5476,Z605,Z605⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R Z7410 u64 64) u80 80),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),Z4347⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4986,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1124 88),Z6024,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u72 Z2069 72),(R (R Z7845 u55 55) u64 64),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z3355⟩,⟨⟨(R u72 Z289 72),(R Z5125 u14 14),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1358,Z6528,Z1358,Z1358⟩,(R u45 Z2301 45),Z3672⟩,⟨⟨Z536,(R (R Z5322 u20 20) u84 84),Z536,Z536⟩,⟨(R u93 Z1492 93),(R Z6838 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2515 113),(R Z4123 u14 14)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5537,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1736 u36 36) u42 42) u50 50),(R (R Z7452 u64 64) u80 80),(R (R (R Z1736 u36 36) u42 42) u50 50),(R (R (R Z1736 u36 36) u42 42) u50 50)⟩,(R u63 (R u60 Z3000 60) 63),Z4547⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5019 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1177 88),Z6204,(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u106 Z2184 106),Z3465⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z5178 u14 14),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1396,(R Z6588 u55 55),Z1396,Z1396⟩,Z2329,Z3756⟩,⟨⟨Z560,(R (R Z5368 u20 20) u84 84),Z560,Z560⟩,⟨(R u93 Z1529 93),(R Z7080 u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2616 113),(R Z4171 u14 14)⟩,⟨⟨Z783,Z5599,Z783,Z783⟩,⟨Z1848,(R (R Z7482 u64 64) u80 80),Z1848,Z1848⟩,(R u60 (R u52 Z3060 52) 60),(R Z4908 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R Z5068 u14 14),(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u29 Z1255 29),(R Z6330 u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2215 u47 47),Z3536⟩,⟨⟨(R u65 Z446 65),Z5216,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1423 60),(R Z6652 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2421 109),Z3858⟩,⟨⟨Z577,Z5434,Z577,Z577⟩,⟨(R u29 Z1567 29),(R Z7247 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2769,(R (R Z4270 u20 20) u84 84)⟩,⟨⟨Z929,(R Z5666 u36 36),Z929,Z929⟩,⟨(R u109 Z1917 109),(R (R Z7563 u55 55) u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z3196,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4966,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R Z5781 u36 36),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,Z7801,Z1975,Z1975⟩,Z3320⟩,⟨⟨(R Z270 u8 8),(R Z5100 u14 14),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1344,Z6424,Z1344,Z1344⟩,(R u106 Z2270 106),Z3632⟩,⟨⟨(R u106 Z503 106),Z5266,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1475 29),(R Z6763 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R Z2486 u80 80),(R Z4051 u14 14)⟩,⟨⟨(R Z612 u80 80),Z5510,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u88 Z1647 88),(R Z7436 u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u113 Z2933 113),Z4427⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4993,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1133 88),Z6072,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2083,(R (R Z7851 u55 55) u64 64),Z2083,Z2083⟩,Z3375⟩,⟨⟨Z298,(R Z5132 u14 14),Z298,Z298⟩,⟨Z1369,Z6541,Z1369,Z1369⟩,(R u109 Z2315 109),Z3682⟩,⟨⟨Z543,(R (R Z5335 u20 20) u84 84),Z543,Z543⟩,⟨(R u93 Z1497 93),(R Z6938 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2519 113),(R Z4132 u14 14)⟩,⟨⟨(R Z721 u80 80),(R Z5546 u36 36),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u106 Z1756 106),(R (R Z7460 u64 64) u80 80),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u60 Z3009 60),(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5042,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1181 88),Z6224,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u106 Z2188 106),Z3489⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z5194 u20 20) u84 84),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1407,Z6604,Z1407,Z1407⟩,(R u109 (R u106 Z2356 106) 109),Z3762⟩,⟨⟨Z564,(R (R (R Z5377 u20 20) u36 36) u84 84),Z564,Z564⟩,⟨(R u93 Z1533 93),(R Z7157 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2713 113),Z4195⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z5612 u36 36),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1855,(R (R Z7488 u64 64) u80 80),Z1855,Z1855⟩,(R u60 (R u52 Z3067 52) 60),(R Z4912 u14 14)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R (R Z5075 u14 14) u20 20) u84 84),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u93 Z1292 93),(R Z6340 u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2223,Z3543⟩,⟨⟨Z462,Z5223,Z462,Z462⟩,⟨(R u60 Z1432 60),Z6680,(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2453,Z3866⟩,⟨⟨Z581,(R Z5444 u36 36),Z581,Z581⟩,⟨(R u93 Z1581 93),(R Z7300 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2782 u120 120),(R (R (R Z4276 u20 20) u36 36) u84 84)⟩,⟨⟨(R Z933 u84 84),Z5675,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1937,Z7710,Z1937,Z1937⟩,Z3209,(R (R Z4940 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22145 ok22145)
