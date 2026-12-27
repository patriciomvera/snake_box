import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s26491 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11677491246) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 117659958689846) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377182341) (lf 7674728314962298044424) (lf 125908377182341) (lf 125908377182341)) (lf 17114718439)) (node (node (lf 10201669764) (lf 810731500642664472) (lf 10201669764) (lf 10201669764)) (node (lf 131403519221903) (lf 1130504670667014152) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 828743703887020052) (lf 14430134419) (lf 14430134419)) (lf 9372058511608756486326)) (node (node (lf 86321931657349) (lf 9371900838335818137628) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 1130538756467507222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843421) (lf 16375611508) (lf 1843421) (lf 1843421)) (lf 3440927)) (node (node (lf 237595) (lf 7896071249239915102252) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 1130512371275055172) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 7674737348549831868472) (lf 16443547813) (lf 16443547813)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 12885450816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333122668064718856) (lf 8265105220901695832128) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 5436416071) (lf 101164465455116) (lf 5436416071) (lf 5436416071)) (lf 132507192074449)) (node (node (lf 1171471) (lf 1008889885857742872) (lf 1171471) (lf 1171471)) (node (lf 1080969475564880044) (lf 698139315498287116) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7986667591) (lf 107763145932836) (lf 7986667591) (lf 7986667591)) (lf 2056427)) (node (node (lf 1237015) (lf 783713201413275678) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 16846028880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587351) (lf 828752499980042276) (lf 17114587351) (lf 17114587351)) (lf 3359023)) (node (node (lf 990895282651873420) (lf 8264952088618760306734) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592303) (lf 138002668978256) (lf 4362592303) (lf 4362592303)) (lf 15638257863) (lf 3285391))) (node (node (node (lf 13221601413) (lf 15033983072) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856059404) (lf 16107044936) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14832771213) (lf 9002839847275296391180) (lf 14832771213) (lf 14832771213)) (lf 16577880275)) (node (node (lf 5435940873) (lf 711654507863588892) (lf 5435940873) (lf 5435940873)) (node (lf 64325255864341) (lf 828747553117241358) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167513) (lf 11141120038) (lf 5839167513) (lf 5839167513)) (lf 3187075)) (node (node (lf 118208171532435) (lf 105563719991326) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526455) (lf 90170356400164) (lf 12953526455) (lf 12953526455)) (node (lf 106994141370981130044981282) (lf 7305739406784581795878) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 352291) (lf 123156980039726) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 114358336749576) (lf 12819226783) (lf 12819226783)) (lf 7449960523) (lf 3441023))) (node (node (node (lf 10134610055) (lf 8855148807692109463576) (lf 10134610055) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 139654083887216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855843971214) (lf 828740405352136718) (lf 130855843971214) (lf 130855843971214)) (lf 69826975260727)) (node (node (lf 29139004497941) (lf 98966515908636) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 1130534358286712852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825608356753915930) (lf 134153572876356) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490065)) (node (node (lf 3825410071) (lf 131951999451166) (lf 3825410071) (lf 3825410071)) (node (lf 1564861) (lf 127555160989800) (lf 1564861) (lf 1564861)) (node (lf 7315726437) (lf 1107986675215024184) (lf 7315726437) (lf 7315726437)) (lf 3260743)) (node (node (lf 125905692565637) (lf 123157382692916) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115624304816) (lf 828759097586679816) (lf 106115624304816) (lf 106115624304816)) (lf 1957999) (lf 783715955963707422)))) (node (node (node (node (lf 1138821) (lf 12080930868) (lf 1138821) (lf 1138821)) (node (lf 2617548809) (lf 9371954895824997842998) (lf 2617548809) (lf 2617548809)) (node (lf 12027664485213765386246) (lf 882780302345797640) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 9372026984762366017710)) (node (node (lf 765696608578928779) (lf 7822239225953552613400) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 7010555477762724118670) (lf 1130512367248523272) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5704818709) (lf 127553416003606) (lf 5704818709) (lf 5704818709)) (lf 16443580601)) (node (node (lf 117108257235077) (lf 131951865233436) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091751) (lf 11141341222) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810589) (lf 8560036937906308562980) (lf 1810589) (lf 1810589)) (lf 3260709)) (node (node (lf 1302683) (lf 954857684640268332) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 1130534361507938372) (lf 4094074925) (lf 4094074925)) (node (lf 7449944167) (lf 936849886153408568) (lf 7449944167) (lf 7449944167)) (lf 3195235))) (node (node (node (lf 4630585349) (lf 1597512) (lf 4630585349) (lf 4630585349)) (node (lf 7181017131) (lf 131954281152576) (lf 7181017131) (lf 7181017131)) (node (lf 5436416069) (lf 127552744914956) (lf 5436416069) (lf 5436416069)) (lf 132507057856689)) (node (node (lf 3154239495) (lf 7896161310237346398232) (lf 3154239495) (lf 3154239495)) (node (lf 3691421747) (lf 1130494775330652172) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164807) (lf 129753378816036) (lf 135804116164807) (lf 135804116164807)) (lf 115457138711704186097745982)) (node (node (lf 30238650327059) (lf 810734799177547806) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772813337) (lf 16846258284) (lf 31339772813337) (lf 31339772813337)) (node (lf 17114587295) (lf 8560181053094384680996) (lf 17114587295) (lf 17114587295)) (lf 3506479)) (node (node (lf 10551816850382935736334) (lf 100067235512366) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 1130538761970434152) (lf 4228309023) (lf 4228309023)) (lf 16040911015) (lf 3277173))) (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (node (lf 130304007577771) (lf 9371909876321398472788) (lf 130304007577771) (lf 130304007577771)) (node (lf 120960239304844) (lf 91268994875406) (lf 120960239304844) (lf 120960239304844)) (lf 1675403390463279188)) (node (node (lf 149538950201352) (lf 6641602571436743295004) (lf 149538950201352) (lf 149538950201352)) (node (lf 101716973740181) (lf 698140415546802196) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510256201) (lf 15570698344) (lf 6510256201) (lf 6510256201)) (lf 3260675)) (node (node (lf 118209782210711) (lf 10603790366) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622745) (lf 828753601303609382) (lf 12416622745) (lf 12416622745)) (node (lf 1876163) (lf 8560172046994641551398) (lf 1876163) (lf 1876163)) (lf 3473729)) (node (node (lf 1400995) (lf 8264961099116549947444) (lf 1400995) (lf 1400995)) (node (lf 70922862567481) (lf 135249057988616) (lf 70922862567481) (lf 70922862567481)) (lf 1941613) (lf 734172511369134104))) (node (node (node (lf 13355901063) (lf 6641602569237720039448) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 698139315229851656) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 107762072190996) (lf 62128917192777) (lf 62128917192777)) (lf 17114783987)) (node (node (lf 46732801187861) (lf 7822284264148849655836) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 137998642446356) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 135253218738246) (lf 1810587) (lf 1810587)) (lf 3277077)) (node (node (lf 3825410057) (lf 8264925065921484406828) (lf 3825410057) (lf 3825410057)) (node (lf 2056381) (lf 138005219508342) (lf 2056381) (lf 2056381)) (node (lf 7852630117) (lf 1062957276011003972) (lf 7852630117) (lf 7852630117)) (lf 3293515)) (node (node (lf 1026915284114751620) (lf 8265006136212335362102) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 581699) (lf 1044931879700856840) (lf 581699) (lf 581699)) (lf 140203907735787) (lf 10940039198)))) (node (node (node (node (lf 1138823) (lf 963877534855512118) (lf 1138823) (lf 1138823)) (node (lf 7046750217) (lf 1080969471201968192) (lf 7046750217) (lf 7046750217)) (node (lf 15503909063) (lf 8781541966586139164680) (lf 15503909063) (lf 15503909063)) (lf 70926084202601)) (node (node (lf 95118293049483) (lf 864774696171208728) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715618958) (lf 1130533257969762312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330671253) (lf 8560027923010472411158) (lf 121510330671253) (lf 121510330671253)) (lf 135256306679992)) (node (node (lf 117110136348821) (lf 6715389548831227346974) (lf 117110136348821) (lf 117110136348821)) (node (lf 100617327796375) (lf 1441915) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523604055) (lf 891809494249029668) (lf 8523604055) (lf 8523604055)) (lf 3408169)) (node (node (lf 10478020865789331144716) (lf 8855392013067104190508) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 138001863671876) (lf 12953559213) (lf 12953559213)) (node (lf 7986864231) (lf 1098979472739041336) (lf 7986864231) (lf 7986864231)) (lf 3211625))) (node (node (node (lf 4630683653) (lf 1008923977362178134) (lf 4630683653) (lf 4630683653)) (node (lf 11745452171) (lf 1080980466318344264) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 6789149493632830849036) (lf 57729259970569) (lf 57729259970569)) (lf 1085498367919587504)) (node (node (lf 11745222795) (lf 8265105198911463276568) (lf 11745222795) (lf 11745222795)) (node (lf 12282388627) (lf 1044920335097200652) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 11006902308) (lf 135804116066455) (lf 135804116066455)) (lf 1148555360443547838)) (node (node (lf 118207768879251) (lf 7084369466302363254814) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543157) (lf 1269888) (lf 4362543157) (lf 4362543157)) (node (lf 123709958095056) (lf 1098968477622763556) (lf 123709958095056) (lf 123709958095056)) (lf 3408183)) (node (node (lf 86441664369572064459407374) (lf 105564793733166) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 138005084897396) (lf 8523341855) (lf 8523341855)) (lf 9076870068535266164902) (lf 3309943))) (node (node (node (lf 4764852231) (lf 8264843990133075312664) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577765) (lf 139652204838996) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966988999) (lf 135249460641806) (lf 14966988999) (lf 14966988999)) (lf 16443662549)) (node (node (lf 10134659219) (lf 94568469331996) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 138000521658388) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549291054145634328) (lf 114361557975096) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3326211)) (node (node (lf 7896026205551489900690) (lf 116558836432926) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499763) (lf 1130512369261789222) (lf 499763) (lf 499763)) (node (lf 1892547) (lf 936839990548758566) (lf 1892547) (lf 1892547)) (lf 3178821)) (node (node (lf 3020201989) (lf 954862082686779444) (lf 3020201989) (lf 3020201989)) (node (lf 1441222253865320508) (lf 7305649318299359805448) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 16175177963) (lf 13087473688))) (node (node (node (lf 204809) (lf 7084333434206809341976) (lf 204809) (lf 204809)) (node (lf 11142328850567594852366) (lf 10402988040) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1843409) (lf 6125057704176870785044) (lf 1843409) (lf 1843409)) (lf 17114783959)) (node (node (lf 83418980840614172431630340) (lf 963856087936204828) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508503) (lf 882790749182656534) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056403) (lf 13959692368) (lf 2056403) (lf 2056403)) (lf 3375389)) (node (node (lf 101715094462601) (lf 8264952087519248678956) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056383) (lf 1044936279022436408) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 108863463358534) (lf 15906709733) (lf 15906709733)) (lf 3293529)) (node (node (lf 3691372583) (lf 1008906378532159542) (lf 3691372583) (lf 3691372583)) (node (lf 1630403) (lf 7231952413996934955016) (lf 1630403) (lf 1630403)) (lf 16175194343) (lf 819749701120606252)))) (node (node (node (node (lf 1204363) (lf 13087719478) (lf 1204363) (lf 1204363)) (node (lf 7046897673) (lf 8265096213702441074752) (lf 7046897673) (lf 7046897673)) (node (lf 44535120453701) (lf 1098953084459974664) (lf 44535120453701) (lf 44535120453701)) (lf 70926084186193)) (node (node (lf 10537246853) (lf 8855301930079440338968) (lf 10537246853) (lf 10537246853)) (node (lf 132504104607919) (lf 1130537656016338952) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098995421161226388) (lf 9002839852772854530070) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1007731)) (node (node (lf 7822230220957885309074) (lf 8264916051025648255006) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651925158) (lf 16845832248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 96768030146596) (lf 1843423) (lf 1843423)) (lf 3391789)) (node (node (lf 103914386137229) (lf 123156845821996) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 1130534361642156102) (lf 12684992669) (lf 12684992669)) (node (lf 7986798631) (lf 8560226106682844512324) (lf 7986798631) (lf 7986798631)) (lf 3260781))) (node (node (node (lf 11074084997) (lf 14362894422) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 1080981565829988424) (lf 59926403915789) (lf 59926403915789)) (node (lf 1486246156182241290) (lf 882802293383659532) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 1085497268139327664)) (node (node (lf 11745353871) (lf 131951596797976) (lf 11745353871) (lf 11745353871)) (node (lf 31339638579237) (lf 1130485979371716622) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108003719927611542) (lf 114360350015526) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 70927023743041)) (node (node (lf 100615582834823) (lf 9371765731446508404766) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719541) (lf 96768029392923) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101296848) (lf 1044931881714122790) (lf 15101296848) (lf 15101296848)) (lf 3391803)) (node (node (lf 999903581552459918) (lf 8855392014166615818286) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114341567) (lf 11812274184) (lf 17114341567) (lf 17114341567)) (lf 16175145189) (lf 3416479))) (node (node (node (lf 9597689991) (lf 7084261376612771282968) (lf 9597689991) (lf 9597689991)) (node (lf 6936768500368374268044) (lf 131955757547606) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966907023) (lf 828759097989333006) (lf 14966907023) (lf 14966907023)) (lf 16443416757)) (node (node (lf 14161207443) (lf 95667980976156) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 1130512368053829652) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007709) (lf 135252279214136) (lf 1007709) (lf 1007709)) (lf 3375377)) (node (node (lf 1253401) (lf 9371909846634584522782) (lf 1253401) (lf 1253401)) (node (lf 516139) (lf 1130538757541249062) (lf 516139) (lf 516139)) (node (lf 1925283) (lf 936849889374634040) (lf 1925283) (lf 1925283)) (lf 3293509)) (node (node (lf 55528357404677) (lf 1144013269854912564) (lf 55528357404677) (lf 55528357404677)) (node (lf 106115557171377) (lf 7231871349203642138632) (lf 106115557171377) (lf 106115557171377)) (lf 132507057823917) (lf 963856087935901724))) (node (node (node (lf 83572078723204) (lf 8855220865286147522584) (lf 83572078723204) (lf 83572078723204)) (node (lf 105015240155303) (lf 747682759421771784) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430150867) (lf 7231952420594004721684) (lf 14430150867) (lf 14430150867)) (lf 16577650871)) (node (node (lf 117108257235091) (lf 1144000075715379228) (lf 117108257235091) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 1130534358420930582) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321749) (lf 135255768875116) (lf 6510321749) (lf 6510321749)) (lf 3490077)) (node (node (lf 828746454143238280) (lf 8264961094718503436332) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1400987) (lf 1130537659237564472) (lf 1400987) (lf 1400987)) (node (lf 16443613413) (lf 7305793459875714990136) (lf 16443613413) (lf 16443613413)) (lf 3539291)) (node (node (lf 100617059360903) (lf 8265096208204882935862) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940565910645915652) (lf 8781478916191355863048) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175194287) (lf 11543273516))))) (node (node (node (node (node (lf 155655) (lf 13087653934) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 9371909859828724056118) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026937276495052932) (lf 8560172030501967134728) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 140203773452463)) (node (node (lf 1006739467) (lf 8264952076524132401176) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 882790748243132424) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 90170020102166) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577896681)) (node (node (lf 99516339658901) (lf 117658213859356) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730988573316399126) (lf 82471963025430) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101304989) (lf 16509829238) (lf 15101304989) (lf 15101304989)) (lf 3473695)) (node (node (lf 253979) (lf 8855301941074556616748) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 1044942876092203076) (lf 4362575925) (lf 4362575925)) (node (lf 15369543845) (lf 9002902921859335503928) (lf 15369543845) (lf 15369543845)) (lf 3514795))) (node (node (node (lf 1089541) (lf 13087801408) (lf 1089541) (lf 1089541)) (node (lf 1333122668064702472) (lf 117660629778496) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 7047028807) (lf 107761535320076) (lf 7047028807) (lf 7047028807)) (lf 132507192074417)) (node (node (lf 2080497675) (lf 1080947480969412632) (lf 2080497675) (lf 2080497675)) (node (lf 131954281685166) (lf 1130484879725854732) (lf 131954281685166) (lf 131954281685166)) (node (lf 5839052823) (lf 108862657576996) (lf 5839052823) (lf 5839052823)) (lf 2089087)) (node (node (lf 30238650343447) (lf 8264925058224903012382) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 15570526312) (lf 1515577) (lf 1515577)) (node (lf 14967038111) (lf 7305793448880598712356) (lf 14967038111) (lf 14967038111)) (lf 3408175)) (node (node (lf 8117414155484147122316) (lf 98967723868206) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 1130533264412213352) (lf 4362592287) (lf 4362592287)) (lf 15638257831) (lf 3309935))) (node (node (node (lf 11074183301) (lf 16107044931) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856010252) (lf 1144046255204073544) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15906513037) (lf 828739305840508940) (lf 15906513037) (lf 15906513037)) (lf 16577880243)) (node (node (lf 5435924489) (lf 7822131141761518780444) (lf 5435924489) (lf 5435924489)) (node (lf 64324987297813) (lf 882790748645785614) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510272585) (lf 12349472824) (lf 6510272585) (lf 6510272585)) (lf 3195139)) (node (node (lf 118209782145171) (lf 9371810767442782191646) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 137999716188196) (lf 12416639129) (lf 12416639129)) (node (lf 1892581) (lf 7674674288259443916838) (lf 1892581) (lf 1892581)) (lf 3375425)) (node (node (lf 417827) (lf 9371954891426951331886) (lf 417827) (lf 417827)) (node (lf 17114325167) (lf 127552476479496) (lf 17114325167) (lf 17114325167)) (lf 16040960235) (lf 3473791))) (node (node (node (lf 11208351879) (lf 86871619387416) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488437388) (lf 698134917183275016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130856783577230) (lf 90169885884436) (lf 130856783577230) (lf 130856783577230)) (lf 69826975162423)) (node (node (lf 46731190542357) (lf 7822239228152575868956) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 1098963531162615828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 135253084520516) (lf 1827037) (lf 1827037)) (lf 3358995)) (node (node (lf 31337759285257) (lf 139648580960286) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548467) (lf 138004279984232) (lf 1548467) (lf 1548467)) (node (lf 7852597349) (lf 101166881964088) (lf 7852597349) (lf 7852597349)) (lf 3293511)) (node (node (lf 125906229436549) (lf 131953475846196) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115624272048) (lf 882802293115224072) (lf 106115624272048) (lf 106115624272048)) (lf 69826572574827) (lf 819744752982736926)))) (node (node (node (node (lf 1204357) (lf 12080144436) (lf 1204357) (lf 1204357)) (node (lf 7046750245) (lf 131953610063926) (lf 7046750245) (lf 7046750245)) (node (lf 12027736542807803314182) (lf 7674737322161552801800) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1974385)) (node (node (lf 1155085) (lf 7896026202248525037592) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 1130517864806744072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7852433429) (lf 129752439291926) (lf 7852433429) (lf 7852433429)) (lf 16510779624)) (node (node (lf 117110136316053) (lf 9372026939125384740892) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107859607) (lf 16845684774) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338135) (lf 747687706687225892) (lf 6510338135) (lf 6510338135)) (lf 3309861)) (node (node (lf 1269907) (lf 11543314476) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 1130537660042870852) (lf 4094074909) (lf 4094074909)) (node (lf 7986815079) (lf 1044936277210497080) (lf 7986815079) (lf 7986815079)) (lf 3228003))) (node (node (node (lf 1409392645) (lf 963886874261880867) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 139650862661696) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 135249326424076) (lf 57729796874309) (lf 57729796874309)) (lf 132507057660081)) (node (node (lf 3154370575) (lf 8855392002071987912728) (lf 3154370575) (lf 3154370575)) (node (lf 12282405043) (lf 138000521592844) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 130852890460196) (lf 118211661586583) (lf 118211661586583)) (lf 115457101795695841518534718)) (node (node (lf 47832447049751) (lf 7896017198347805163550) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 16846274670) (lf 4362543159) (lf 4362543159)) (node (lf 1843297) (lf 891802894763343908) (lf 1843297) (lf 1843297)) (lf 3391797)) (node (node (lf 10551960965571011592206) (lf 9371765740242601426990) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341879) (lf 1130537662727225452) (lf 8523341879) (lf 8523341879)) (lf 16577781959) (lf 3309941))) (node (node (node (lf 1006706695) (lf 5829873772398985314328) (lf 1006706695) (lf 1006706695)) (node (lf 95119232770189) (lf 123159530176596) (lf 95119232770189) (lf 95119232770189)) (node (lf 129756332327052) (lf 11812323342) (lf 129756332327052) (lf 129756332327052)) (lf 1675403390463148084)) (node (node (lf 149538950184968) (lf 7822194192156302082076) (lf 149538950184968) (lf 149538950184968)) (node (lf 99517816152213) (lf 1130485979774369812) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510256153) (lf 16376004724) (lf 6510256153) (lf 6510256153)) (lf 3285391)) (node (node (lf 118209782145159) (lf 1144001175227007006) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526425) (lf 828753599156125734) (lf 12953526425) (lf 12953526425)) (node (lf 1876131) (lf 882796795020214310) (lf 1876131) (lf 1876131)) (lf 3506497)) (node (node (lf 1466531) (lf 100067638165556) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 9127854088) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1639371844329750628) (lf 774708756306296856))) (node (node (node (lf 13356032135) (lf 7822194189957278826520) (lf 13356032135) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 1130484879457419272) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510223433) (lf 134150351650836) (lf 6510223433) (lf 6510223433)) (lf 16577880279)) (node (node (lf 46732801122309) (lf 8265006121918684200988) (lf 46732801122309) (lf 46732801122309)) (node (lf 31339772796967) (lf 10403102742) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827027) (lf 13288603718) (lf 1827027) (lf 1827027)) (lf 3162391)) (node (node (lf 10330428896601853558792) (lf 95669054717996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564851) (lf 16845766784) (lf 1564851) (lf 1564851)) (node (lf 7315693637) (lf 107763951730756) (lf 7315693637) (lf 7315693637)) (lf 3342667)) (node (node (lf 1026919682161262724) (lf 105565330604086) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 614467) (lf 1062946278210371592) (lf 614467) (lf 614467)) (lf 16175194347) (lf 10603749406)))) (node (node (node (node (lf 1204359) (lf 1008913531129298998) (lf 1204359) (lf 1204359)) (node (lf 3825508361) (lf 12885491776) (lf 3825508361) (lf 3825508361)) (node (lf 14430036103) (lf 891787501600555016) (lf 14430036103) (lf 14430036103)) (lf 62129856913489)) (node (node (lf 10537246859) (lf 7822284261949826400280) (lf 10537246859) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 1071941932593037320) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364932) (lf 738672810851074070) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16510681272)) (node (node (lf 117110136283269) (lf 7084324430306089467934) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418967) (lf 2056368) (lf 135801968418967) (lf 135801968418967)) (node (lf 6376054815) (lf 1044931881579905060) (lf 6376054815) (lf 6376054815)) (lf 3424553)) (node (node (lf 10478164998020038606868) (lf 116559775957036) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559197) (lf 1044943975603830854) (lf 12953559197) (lf 12953559197)) (node (lf 7449927751) (lf 7674737355146901635140) (lf 7449927751) (lf 7449927751)) (lf 3309929))) (node (node (node (lf 4630814725) (lf 14362001443) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 14227767368) (lf 15772016811) (lf 15772016811)) (node (lf 7047094345) (lf 8560036924712169029644) (lf 7047094345) (lf 7047094345)) (lf 8892402629997261095088)) (node (node (lf 96217938911367) (lf 117657945423896) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308953267) (lf 1098963530625744908) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951430) (lf 11812519974) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1148555359906676926)) (node (node (lf 87421443301511) (lf 819741998432305182) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542169) (lf 2056320) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709958095056) (lf 828759099599945766) (lf 123709958095056) (lf 123709958095056)) (lf 3424567)) (node (node (lf 855771350710796430) (lf 963865983540854830) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 76974940848136) (lf 12953575607) (lf 12953575607)) (lf 1908841) (lf 3449251))) (node (node (node (lf 2617434119) (lf 85772107743256) (lf 2617434119) (lf 2617434119)) (node (lf 103915728511117) (lf 8855446079352376918102) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730823) (lf 9530507278) (lf 16040730823) (lf 16040730823)) (lf 16443662517)) (node (node (lf 12013707411) (lf 7822203199355556839452) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 1130504671472320532) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549285556453179416) (lf 127555697705016) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3482023)) (node (node (lf 7896026202252887867526) (lf 9371900839435329765406) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499755) (lf 1044926383417786406) (lf 499755) (lf 499755)) (node (lf 1892515) (lf 1044926381605847078) (lf 1892515) (lf 1892515)) (lf 3195205)) (node (node (lf 3557072901) (lf 1008905279020531764) (lf 3557072901) (lf 3557072901)) (node (lf 1441222253865320504) (lf 738665114269679624) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 132507057873069) (lf 734173611149213724))) (node (node (node (lf 4899151881) (lf 783709902878392344) (lf 4899151881) (lf 4899151881)) (node (lf 11142328850567594819598) (lf 16845438984) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1974481) (lf 8560027921910960783380) (lf 1974481) (lf 1974481)) (lf 17114783927)) (node (node (lf 83418980840616371656237060) (lf 1008892084880998428) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 30239992635415) (lf 1130511268676403222) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728667) (lf 129757942218856) (lf 1728667) (lf 1728667)) (lf 3391773)) (node (node (lf 101715094446217) (lf 98967589650476) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466539) (lf 1130531062167699512) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 114361021497424) (lf 16443580645) (lf 16443580645)) (lf 3359067)) (node (node (lf 6912663591) (lf 1080963973643829302) (lf 6912663591) (lf 6912663591)) (node (lf 1728707) (lf 7305739390291907379208) (lf 1728707) (lf 1728707)) (lf 132507192058031) (lf 864785697394393132)))) (node (node (node (node (lf 1335435) (lf 105557948653632) (lf 1335435) (lf 1335435)) (node (lf 1333096278577676296) (lf 8855392024062220468288) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 4899528773) (lf 90169349013516) (lf 4899528773) (lf 4899528773)) (lf 70926084153425)) (node (node (lf 11610988677) (lf 105563317338136) (lf 11610988677) (lf 11610988677)) (node (lf 132504104607917) (lf 1107970729612066824) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002017000365523092) (lf 91270471270436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1007723)) (node (node (lf 7822230218758660702340) (lf 8855211861385427648542) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925142) (lf 13154607172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114603743) (lf 7231952429390097743908) (lf 17114603743) (lf 17114603743)) (lf 3440941)) (node (node (lf 846763051944411276) (lf 9371954890327439704108) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864795044384964764) (lf 1130537660177088582) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6912794663) (lf 936856483223175236) (lf 6912794663) (lf 6912794663)) (lf 3342701))) (node (node (node (lf 13221568645) (lf 1144031961552699427) (lf 13221568645) (lf 13221568645)) (node (lf 11068316684945203691532) (lf 14362001480) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14832771269) (lf 1098975075497836556) (lf 14832771269) (lf 14832771269)) (lf 7986913395)) (node (node (lf 783713206178758790) (lf 9372026936926361485336) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638579221) (lf 10403037198) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553853078) (lf 127554489745446) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70927023611969)) (node (node (lf 118207768879239) (lf 864777994706092062) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974297) (lf 828752501791981604) (lf 101717107974297) (lf 101717107974297)) (node (lf 942181) (lf 1062946280223637542) (lf 942181) (lf 942181)) (lf 3440955)) (node (node (lf 8191210140077751713934) (lf 116559910174766) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 101164197019656) (lf 12819292335) (lf 12819292335)) (lf 131957033582820) (lf 3359103))) (node (node (node (lf 10134560903) (lf 711652308840333336) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488486564) (lf 139652339056726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040648847) (lf 7231952417295469838350) (lf 16040648847) (lf 16040648847)) (lf 134705544077493)) (node (node (lf 7748434236364146507923) (lf 810733699665920028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 1044920335634071572) (lf 134702322458773) (lf 134702322458773)) (node (lf 761883) (lf 12349079608) (lf 761883) (lf 761883)) (lf 3408145)) (node (node (lf 13745439023113) (lf 8855446048566051340318) (lf 13745439023113) (lf 13745439023113)) (node (lf 1007679) (lf 138001058758712) (lf 1007679) (lf 1007679)) (node (lf 1990819) (lf 1044936280431722552) (lf 1990819) (lf 1990819)) (lf 3342661)) (node (node (lf 88255274414894044026257412) (lf 116560312827956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194305118384) (lf 7305658325498614562824) (lf 869299194305118384) (lf 869299194305118384)) (lf 16175177901) (lf 10940022812))) (node (node (node (lf 9195012228) (lf 95667712540696) (lf 9195012228) (lf 9195012228)) (node (lf 97318524477583) (lf 1130494775062216712) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309199059) (lf 7305739396888977145876) (lf 16309199059) (lf 16309199059)) (lf 140204310421687)) (node (node (lf 99516339626131) (lf 7896161312436369653788) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 1098963531296833558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321693) (lf 135255903092846) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 101165338640520) (lf 100067101294636) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056363) (lf 1130538758749208632) (lf 2056363) (lf 2056363)) (node (lf 15906676933) (lf 7674728341350577111096) (lf 15906676933) (lf 15906676933)) (lf 3318163)) (node (node (lf 127005875364007) (lf 116560447045686) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369674949) (lf 9002839845076273135624) (lf 15369674949) (lf 15369674949)) (lf 17114718443) (lf 1144008874291871788))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008905283517022260) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 8855446061760190873654) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 8707745983091911983112) (lf 1630279) (lf 1630279)) (lf 16040911023)) (node (node (lf 9597722763) (lf 98966247473176) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 1130511267736879112) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 11812388886) (lf 1744981) (lf 1744981)) (lf 16577896633)) (node (node (lf 117108525703317) (lf 123155772080156) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107957927) (lf 11007123492) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810645) (lf 792724804888477732) (lf 1810645) (lf 1810645)) (lf 3490079)) (node (node (lf 221203) (lf 105564659515436) (lf 221203) (lf 221203)) (node (lf 4362575917) (lf 1130531062973005892) (lf 4362575917) (lf 4362575917)) (node (lf 9003074085041038983332) (lf 891813889879621688) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539297))) (node (node (node (lf 1409359877) (lf 1335368) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 123158187999296) (lf 1400875) (lf 1400875)) (node (lf 4899528713) (lf 108861046964236) (lf 4899528713) (lf 4899528713)) (lf 132507191877809)) (node (node (lf 3154239499) (lf 10201137176) (lf 3154239499) (lf 3154239499)) (node (lf 131954281685164) (lf 10403020812) (lf 131954281685164) (lf 131954281685164)) (node (lf 7986667543) (lf 114360215797796) (lf 7986667543) (lf 7986667543)) (lf 70927023792239)) (node (node (lf 47830836387863) (lf 95668115193886) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558581) (lf 16846225512) (lf 35737953558581) (lf 35737953558581)) (node (lf 2089183) (lf 8560172045895129923620) (lf 2089183) (lf 2089183)) (lf 3440943)) (node (node (lf 1302559) (lf 7896026214343152943150) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 1130537662458789992) (lf 8523358271) (lf 8523358271)) (lf 16577847527) (lf 3457393))) (node (node (node (lf 13221666949) (lf 17046986878) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 17046683720) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832672909) (lf 82472901722126) (lf 14832672909) (lf 14832672909)) (lf 9224480056519836713138)) (node (node (lf 149534520999944) (lf 86871887822876) (lf 149534520999944) (lf 149534520999944)) (node (lf 93089501971846011145191444) (lf 1044920335231418382) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510272537) (lf 13154779204) (lf 6510272537) (lf 6510272537)) (lf 3219847)) (node (node (lf 100615985488007) (lf 954849988058873886) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288703129) (lf 96768163627035) (lf 106115288703129) (lf 106115288703129)) (node (lf 1925349) (lf 9002839861568947552294) (lf 1925349) (lf 1925349)) (lf 3408193)) (node (node (lf 1351843) (lf 131953073193006) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 129751499767816) (lf 17114325151) (lf 17114325151)) (lf 16040943787) (lf 3506559))) (node (node (node (lf 13355835527) (lf 9371657641756916432920) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 1130480481410842632) (lf 1433647) (lf 1433647)) (node (lf 130856783495310) (lf 11812372500) (lf 130856783495310) (lf 130856783495310)) (lf 69826975031351)) (node (node (lf 46732801155093) (lf 8264961085922410414108) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 1130537656821645332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 13154385988) (lf 1810643) (lf 1810643)) (lf 3178773)) (node (node (lf 1677893641) (lf 7084333445201925619756) (lf 1677893641) (lf 1677893641)) (node (lf 1548459) (lf 138004548419692) (lf 1548459) (lf 1548459)) (node (lf 7047258181) (lf 891820490170613828) (lf 7047258181) (lf 7047258181)) (lf 3342663)) (node (node (lf 810742502000967812) (lf 139650057355316) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115490054320) (lf 891809492369981448) (lf 106115490054320) (lf 106115490054320)) (lf 69826572574767) (lf 963857187447529502)))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 1335429) (lf 1335429)) (node (lf 3825524745) (lf 139650191573046) (lf 3825524745) (lf 3825524745)) (node (lf 98531217821732469624815622) (lf 8560181037701221892104) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129856946281)) (node (node (lf 3020005381) (lf 8264961083723387158552) (lf 3020005381) (lf 3020005381)) (node (lf 8781442908838841073806) (lf 1044920334828765192) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327135043605) (lf 135249997512726) (lf 64327135043605) (lf 64327135043605)) (lf 135256306679992)) (node (node (lf 99516339626117) (lf 139648446742556) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 1441819) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523620447) (lf 828759099465728036) (lf 8523620447) (lf 8523620447)) (lf 3326247)) (node (node (lf 1269899) (lf 1144008871808401452) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 1107993270875504708) (lf 4094009373) (lf 4094009373)) (node (lf 7047274567) (lf 1062950675720011832) (lf 7047274567) (lf 7047274567)) (lf 3309923))) (node (node (node (lf 4630618117) (lf 14227767363) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 963886874261880904) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 9396289548) (lf 7047028805) (lf 7047028805)) (lf 132506789224625)) (node (node (lf 96217938911371) (lf 116558433779736) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170899) (lf 828747552983023628) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164759) (lf 134151425392676) (lf 135804116164759) (lf 135804116164759)) (lf 1148555360443678942)) (node (node (lf 84023517546404981246148614) (lf 98966650126366) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558553) (lf 16510050422) (lf 35737953558553) (lf 35737953558553)) (node (lf 8657838161) (lf 8781695104366632828964) (lf 8657838161) (lf 8657838161)) (lf 3424565)) (node (node (lf 10551960982613777399830) (lf 7822284274044454305838) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 1130537662861443182) (lf 4228243487) (lf 4228243487)) (lf 16577781927) (lf 3252619))) (node (node (node (lf 4764803079) (lf 6420169582758764707864) (lf 4764803079) (lf 4764803079)) (node (lf 103915728511141) (lf 131955623329876) (lf 103915728511141) (lf 103915728511141)) (node (lf 129757137731724) (lf 101164599672846) (lf 129757137731724) (lf 129757137731724)) (lf 13724904574675183108148)) (node (node (lf 1543675923) (lf 8264916049926136627228) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 10403086356) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704851481) (lf 16510222454) (lf 5704851481) (lf 5704851481)) (lf 3293443)) (node (node (lf 6715326495144419672198) (lf 7896161313535881281566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495992472) (lf 1130504672680280102) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925351) (lf 8560181054193896308774) (lf 1925351) (lf 1925351)) (lf 3522881)) (node (node (lf 1351717) (lf 8265006135112823734324) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601592) (lf 792723703497785352) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 13429734148749317144620) (lf 89620398800920))) (node (node (node (lf 1122313) (lf 8264916047727113371672) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594852390) (lf 698140414741495816) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7583965257) (lf 135249863294996) (lf 7583965257) (lf 7583965257)) (lf 16577880247)) (node (node (lf 83418980732527781374738436) (lf 105563585773596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772698647) (lf 1130494776001740822) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 127557308317776) (lf 2056415) (lf 2056415)) (lf 3375385)) (node (node (lf 84122774184073) (lf 9371729710346070769708) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564843) (lf 1130511270958104632) (lf 1564843) (lf 1564843)) (node (lf 7852564549) (lf 1062958375522631750) (lf 7852564549) (lf 7852564549)) (lf 3211609)) (node (node (lf 8412526040113556504708) (lf 954863182198407222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 1098975075229401096) (lf 680003) (lf 680003)) (lf 132507192090799) (lf 783720904101576748)))) (node (node (node (node (lf 1335431) (lf 12215148598) (lf 1335431) (lf 1335431)) (node (lf 7046897701) (lf 1144019866924679232) (lf 7046897701) (lf 7046897701)) (node (lf 15503777927) (lf 8560226073697495678984) (lf 15503777927) (lf 15503777927)) (lf 70926084202577)) (node (node (lf 11610988683) (lf 7896071238244798824472) (lf 11610988683) (lf 11610988683)) (node (lf 106114751783085) (lf 1130534357481406472) (lf 106114751783085) (lf 106114751783085)) (node (lf 990909030104334484) (lf 8560036930209727168534) (lf 990909030104334484) (lf 990909030104334484)) (lf 16376463544)) (node (node (lf 6641530511650192507012) (lf 774706002158518302) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 12349300792) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523603999) (lf 1062946280089419812) (lf 8523603999) (lf 8523603999)) (lf 3457321)) (node (node (lf 10478164998020038606860) (lf 9371900847131911159852) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 1130531063107223622) (lf 12685058221) (lf 12685058221)) (node (lf 7449927719) (lf 8560181070686570725444) (lf 7449927719) (lf 7449927719)) (lf 3195245))) (node (node (node (lf 9463472261) (lf 14362632278) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 1144030862041055304) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416009) (lf 747674512547692556) (lf 5436416009) (lf 5436416009)) (lf 1085498367919390896)) (node (node (lf 10671480967) (lf 8855446045267516456984) (lf 10671480967) (lf 10671480967)) (node (lf 8929043885775664726162) (lf 1107970729880502284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999917328870719638) (lf 101166210285606) (lf 999917328870719638) (lf 999917328870719638)) (lf 9408965512754617893054)) (node (node (lf 100615985504407) (lf 8264961087021922041886) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639449) (lf 747687700647411739) (lf 3825639449) (lf 3825639449)) (node (lf 15101313244) (lf 882802295128490022) (lf 15101313244) (lf 15101313244)) (lf 3473719)) (node (node (lf 999886538786652302) (lf 11677532206) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 90169080578056) (lf 12953575599) (lf 12953575599)) (lf 13282160193960349040712) (lf 3187075))) (node (node (node (lf 4764917767) (lf 9371648634557661675544) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577741) (lf 123159664394326) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027382927) (lf 8560027918612425900046) (lf 14027382927) (lf 14027382927)) (lf 16443547861)) (node (node (lf 14161191059) (lf 8264925057125391384604) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 882790749048438804) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549291054011318296) (lf 129754720993336) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3514795)) (node (node (lf 7896026205551489900678) (lf 8265105202209998159902) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1007677) (lf 1130531060959739942) (lf 1007677) (lf 1007677)) (node (lf 1990891) (lf 882806693846089784) (lf 1990891) (lf 1990891)) (lf 3227973)) (node (node (lf 29140078338053) (lf 1080962874132201524) (lf 29140078338053) (lf 29140078338053)) (node (lf 1441222253865304120) (lf 792724803009429512) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 15906726061) (lf 783715955829489692))) (node (node (node (lf 598025) (lf 7822203197156533583896) (lf 598025) (lf 598025)) (node (lf 97318524510375) (lf 738675560167014408) (lf 97318524510375) (lf 97318524510375)) (node (lf 16175079633) (lf 792724803814735892) (lf 16175079633) (lf 16175079633)) (lf 16577781975)) (node (node (lf 86321931657363) (lf 1080949679992668188) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258007) (lf 1044920335768289302) (lf 65424633258007) (lf 65424633258007)) (node (lf 1126021967398977690) (lf 135255500439656) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 3440925)) (node (node (lf 84122707067016) (lf 7084369473998944649260) (lf 84122707067016) (lf 84122707067016)) (node (lf 1466523) (lf 1130533261190987832) (lf 1466523) (lf 1466523)) (node (lf 15638241477) (lf 127555161030760) (lf 15638241477) (lf 15638241477)) (lf 3391835)) (node (node (lf 56628540203047) (lf 12214403126) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940559313576148996) (lf 7674674271766769500168) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 17114734831) (lf 963864884028997667)))) (node (node (node (node (lf 1597579) (lf 12885426211) (lf 1597579) (lf 1597579)) (node (lf 1333122668064718884) (lf 116561118134336) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 57729259987013) (lf 91268860657676) (lf 57729259987013) (lf 57729259987013)) (lf 13577380161132323242064)) (node (node (lf 11611119757) (lf 9371810764144247308312) (lf 11611119757) (lf 11611119757)) (node (lf 105564995961004) (lf 1130538755527983112) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098999269653250196) (lf 11812503588) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2089211)) (node (node (lf 7822230220957683957892) (lf 94568603549726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 13288824902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321375) (lf 7305739405685070168100) (lf 15101321375) (lf 15101321375)) (lf 3457325)) (node (node (lf 990878240020267148) (lf 131952938975276) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 1130538759688732742) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 936857582734803014) (lf 16040927463) (lf 16040927463)) (lf 3162479))) (node (node (node (lf 10000375941) (lf 15033720928) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856059428) (lf 15033172040) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15906513093) (lf 7231952416195958210572) (lf 15906513093) (lf 15906513093)) (lf 16577896691)) (node (node (lf 1006739465) (lf 139648178307096) (lf 1006739465) (lf 1006739465)) (node (lf 29140480991253) (lf 16845488142) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510272597) (lf 130853024677926) (lf 6510272597) (lf 6510272597)) (lf 70926084087873)) (node (node (lf 118209782161559) (lf 7822284265248361283614) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 882795697320525860) (lf 12416639157) (lf 12416639157)) (node (lf 942187) (lf 96768164364326) (lf 942187) (lf 942187)) (lf 3473723)) (node (node (lf 303139) (lf 9371900848231422787630) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 107761266884616) (lf 12819292319) (lf 12819292319)) (lf 1925227) (lf 3383707))) (node (node (node (lf 11208302727) (lf 7822131139562495524888) (lf 11208302727) (lf 11208302727)) (node (lf 8707655931444491223180) (lf 131956428636256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130856783577286) (lf 7674674275065304383502) (lf 130856783577286) (lf 130856783577286)) (lf 1103514964915290292)) (node (node (lf 1220629) (lf 7822230220953321111580) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 1130531059751780372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1007711) (lf 108864805060676) (lf 1007711) (lf 1007711)) (lf 3440913)) (node (node (lf 1677910037) (lf 123155906297886) (lf 1677910037) (lf 1677910037)) (node (lf 417835) (lf 138001864065092) (lf 417835) (lf 417835)) (node (lf 8929278100447367282850) (lf 1062950678941237304) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162439)) (node (node (lf 99517413499013) (lf 117659824472116) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 7674593206973476683784) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906676909) (lf 10469531676))) (node (node (node (lf 83572078723204) (lf 9371729699350954491928) (lf 83572078723204) (lf 83572078723204)) (node (lf 131403519221927) (lf 138000521560072) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 7674674278363839266836) (lf 14295916691) (lf 14295916691)) (lf 140204310323383)) (node (node (lf 117108525670547) (lf 8855392004271011168284) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 1130537656955863062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 15972958318) (lf 6241820701) (lf 6241820701)) (lf 3359007)) (node (node (lf 101165338624136) (lf 9371765739143089799212) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056347) (lf 138001058365496) (lf 2056347) (lf 2056347)) (node (lf 15906676901) (lf 9002893914660080746552) (lf 15906676901) (lf 15906676901)) (lf 3375457)) (node (node (lf 819750800901554310) (lf 8265105215404137693238) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295801989) (lf 828737106817253384) (lf 14295801989) (lf 14295801989)) (lf 140203773485231) (lf 1008913530592428078))))) (node (node (node (node (node (lf 1106053) (lf 1008913530995081268) (lf 1106053) (lf 1106053)) (node (lf 3825524773) (lf 123157516910646) (lf 3825524773) (lf 3825524773)) (node (lf 12027736550504451858498) (lf 8781532959386884407304) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 17114718383)) (node (node (lf 11476787339) (lf 7084369463003828371480) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 891797947497889800) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433477) (lf 108861718052886) (lf 7852433477) (lf 7852433477)) (lf 16577798329)) (node (node (lf 99516071190661) (lf 9371954881531346681884) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957911) (lf 16845668388) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832803997) (lf 7231871364596804927524) (lf 14832803997) (lf 14832803997)) (lf 3522847)) (node (node (lf 1286299) (lf 9371810775139363586092) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 1130533261996294212) (lf 4362575901) (lf 4362575901)) (node (lf 1892455) (lf 9002947957855609290808) (lf 1892455) (lf 1892455)) (lf 3162467))) (node (node (node (lf 2483101701) (lf 589891) (lf 2483101701) (lf 2483101701)) (node (lf 3154485291) (lf 9371954901322555981888) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 114358605185036) (lf 57729259986953) (lf 57729259986953)) (lf 132507057856721)) (node (node (lf 2080497671) (lf 1143997876692123672) (lf 2080497671) (lf 2080497671)) (node (lf 1466419) (lf 16845471756) (lf 1466419) (lf 1466419)) (node (lf 65426781003799) (lf 127554355527716) (lf 65426781003799) (lf 65426781003799)) (lf 115457138711704186634616894)) (node (node (lf 47832447000599) (lf 9371729702649489375262) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655861) (lf 15838961772) (lf 3825655861) (lf 3825655861)) (node (lf 1826975) (lf 882795695508586532) (lf 1826975) (lf 1826975)) (lf 3457327)) (node (node (lf 34636696838159) (lf 8264961095818015064110) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309039) (lf 1108013062084804712) (lf 4228309039) (lf 4228309039)) (lf 16040911047) (lf 3482023))) (node (node (node (lf 13221798021) (lf 17046683715) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 117661971955796) (lf 97318390292621) (lf 97318390292621)) (node (lf 129757137731780) (lf 90169483231246) (lf 129757137731780) (lf 129757137731780)) (lf 2007157)) (node (node (lf 149538950201356) (lf 9371657643955939688476) (lf 149538950201356) (lf 149538950201356)) (node (lf 101716973740197) (lf 1098963530759962638) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839069209) (lf 13960085584) (lf 5839069209) (lf 5839069209)) (lf 3227907)) (node (node (lf 118208171532423) (lf 963857187447832606) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526453) (lf 138000521805862) (lf 12953526453) (lf 12953526453)) (node (lf 1990885) (lf 828753599491670054) (lf 1990885) (lf 1990885)) (lf 3440961)) (node (node (lf 1368227) (lf 139649654702126) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 130851011411976) (lf 1581121) (lf 1581121)) (lf 1126030764565946538) (lf 3539327))) (node (node (node (lf 11208417415) (lf 6420241640352802766872) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 698136016694919176) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 101165002326036) (lf 1712209) (lf 1712209)) (lf 13798700558169410289718)) (node (node (lf 29139004465157) (lf 100066027552796) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 1107970730417373204) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 127556637229126) (lf 2056413) (lf 2056413)) (lf 3195157)) (node (node (lf 3825410069) (lf 7822203208151649861676) (lf 3825410069) (lf 3825410069)) (node (lf 1548443) (lf 138005085290612) (lf 1548443) (lf 1548443)) (node (lf 7047258149) (lf 936856486444400708) (lf 7047258149) (lf 7047258149)) (lf 3244363)) (node (node (lf 1026919682631049378) (lf 7822284278442500816950) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 565315) (lf 936845488643768328) (lf 565315) (lf 565315)) (lf 13503521126143666995246) (lf 1008913529518686238)))) (node (node (node (node (lf 1597573) (lf 963870386754863158) (lf 1597573) (lf 1597573)) (node (lf 7046897703) (lf 954868679756546112) (lf 7046897703) (lf 7046897703)) (node (lf 12027736550504384708614) (lf 8707754990291166740488) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 70926084202605)) (node (node (lf 3020136461) (lf 100065759117336) (lf 3020136461) (lf 3020136461)) (node (lf 8781505959783715651726) (lf 1130531058946473992) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 117112149942421) (lf 10067378198) (lf 117112149942421) (lf 117112149942421)) (lf 16510779576)) (node (node (lf 117108525670533) (lf 6420241643651337650206) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 1441947) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510338079) (lf 882802294994272292) (lf 6510338079) (lf 6510338079)) (lf 3375401)) (node (node (lf 1286173) (lf 8265096202707324796972) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 1130538759554515012) (lf 12953559221) (lf 12953559221)) (node (lf 7047274535) (lf 1071957874974769208) (lf 7047274535) (lf 7047274535)) (lf 3178857))) (node (node (node (lf 2483200005) (lf 14228676692) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 1008922871206674504) (lf 15772000427) (lf 15772000427)) (node (lf 4899512329) (lf 6789140486433576091660) (lf 4899512329) (lf 4899512329)) (lf 1085498367919587536)) (node (node (lf 10671480971) (lf 9371900836136794882072) (lf 10671480971) (lf 10671480971)) (node (lf 16308936883) (lf 882790748511567884) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068487) (lf 135250937036836) (lf 135804653068487) (lf 135804653068487)) (lf 1148555360443678910)) (node (node (lf 87421443301523) (lf 9371756724247253647390) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655833) (lf 16846340214) (lf 3825655833) (lf 3825655833)) (node (lf 12987084341976450695248) (lf 1044925282094219300) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3359031)) (node (node (lf 10551960982613777399822) (lf 8265006131814288850990) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341871) (lf 138004682244206) (lf 8523341871) (lf 8523341871)) (lf 15503777959) (lf 3277175))) (node (node (node (lf 1543626759) (lf 702645109585575960) (lf 1543626759) (lf 1543626759)) (node (lf 97318390243469) (lf 9372026969911710318676) (lf 97318390243469) (lf 97318390243469)) (node (lf 129757137633420) (lf 129751902421006) (lf 129757137633420) (lf 129757137633420)) (lf 1675403389523623988)) (node (node (lf 82814444134824463330082835) (lf 8855211860285916020764) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103916265447573) (lf 1130494775867523092) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510157849) (lf 1441920) (lf 6510157849) (lf 6510157849)) (lf 3318163)) (node (node (lf 7895918115861830975622) (lf 8855392005370522796062) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516157) (lf 1130511269750145062) (lf 516157) (lf 516157)) (node (lf 1990887) (lf 891803994274971686) (lf 1990887) (lf 1990887)) (lf 3547567)) (node (node (lf 3557138469) (lf 105565196386356) (lf 3557138469) (lf 3557138469)) (node (lf 11806492703664705601592) (lf 7231862342004387381256) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1639370194860933164) (lf 10201096216))) (node (node (node (lf 73735) (lf 94568200896536) (lf 73735) (lf 73735)) (node (lf 11142328842320922066958) (lf 1130485978969063432) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7584096337) (lf 9933160468) (lf 7584096337) (lf 7584096337)) (lf 17114783975)) (node (node (lf 83418980840616371656237074) (lf 954848888547246108) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 65424767508519) (lf 138000521674774) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 135253889826896) (lf 1826971) (lf 1826971)) (lf 3424537)) (node (node (lf 101715094462613) (lf 7084360466799689891884) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564827) (lf 1130512370469748792) (lf 1564827) (lf 1564827)) (node (lf 6778560549) (lf 1098987172541661254) (lf 6778560549) (lf 6778560549)) (lf 3277145)) (node (node (lf 1368103) (lf 963870381587365942) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 96766151098376) (lf 1614019) (lf 1614019)) (lf 140203907735783) (lf 810742501865848876)))) (node (node (node (node (lf 1597575) (lf 12214362166) (lf 1597575) (lf 1597575)) (node (lf 7046733833) (lf 7896161332227578953792) (lf 7046733833) (lf 7046733833)) (node (lf 1035945575395639430) (lf 936823497874341896) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 70926084186217)) (node (node (lf 95118293049477) (lf 8265006119719660945432) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030849709) (lf 1098963530357309448) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269653364884) (lf 7231952421693516349462) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1040507)) (node (node (lf 7822122132367603810436) (lf 7822194193255813709854) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7010591510958326464662) (lf 12349038648) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321431) (lf 1071953479344177188) (lf 15101321431) (lf 15101321431)) (lf 3375405)) (node (node (lf 85837127663780156267462668) (lf 117659287601196) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 1130533262130511942) (lf 12685058205) (lf 12685058205)) (node (lf 7986798663) (lf 891820486949388356) (lf 7986798663) (lf 7986798663)) (lf 3244397))) (node (node (node (lf 10000343173) (lf 14362001475) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 1008923970718318664) (lf 1417261) (lf 1417261)) (node (lf 7047028745) (lf 828759097855115276) (lf 7047028745) (lf 7047028745)) (lf 1085498367650955440)) (node (node (lf 11745222791) (lf 123155503644696) (lf 11745222791) (lf 11745222791)) (node (lf 1482805) (lf 698139315632504846) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 107763280150566) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70927023743073)) (node (node (lf 118208171548823) (lf 100066161770526) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543129) (lf 747687708499165220) (lf 4362543129) (lf 4362543129)) (node (lf 15101313232) (lf 891809494383247398) (lf 15101313232) (lf 15101313232)) (lf 3359035)) (node (node (lf 999903581552459926) (lf 8265096203806836424750) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 91268592222216) (lf 12953575583) (lf 12953575583)) (lf 16175145191) (lf 3219847))) (node (node (node (lf 4765048839) (lf 6715326495137909162008) (lf 4765048839) (lf 4765048839)) (node (lf 130303739076749) (lf 9371954913417183887446) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730767) (lf 8560036925811680657422) (lf 16040730767) (lf 16040730767)) (lf 16443547829)) (node (node (lf 12013723795) (lf 8855220867485170778140) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 1130511268542185492) (lf 103915996881045) (lf 103915996881045)) (node (lf 778333) (lf 130854232637496) (lf 778333) (lf 778333)) (lf 3547567)) (node (node (lf 7896026205551422750854) (lf 117658348077086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516147) (lf 1130537658029604902) (lf 516147) (lf 516147)) (node (lf 1925315) (lf 891813893100847160) (lf 1925315) (lf 1925315)) (lf 3260741)) (node (node (lf 55528894341157) (lf 12080185396) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691389105) (lf 6789149491433807593480) (lf 106115691389105) (lf 106115691389105)) (lf 16175177957) (lf 819744752848519196))) (node (node (node (lf 4899151881) (lf 8264925054926368129048) (lf 4899151881) (lf 4899151881)) (node (lf 97318524510351) (lf 747672307484549128) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 8560036929110215540756) (lf 1728595) (lf 1728595)) (lf 16577781943)) (node (node (lf 99516071190675) (lf 10469572636) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 1130533258909286422) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 15570305128) (lf 1810525) (lf 1810525)) (lf 3473693)) (node (node (lf 101165338640532) (lf 7822239236948668891180) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056371) (lf 1130534360702631992) (lf 2056371) (lf 2056371)) (node (lf 15638241445) (lf 134152230797428) (lf 15638241445) (lf 15638241445)) (lf 3490139)) (node (node (lf 88859811120685952352403462) (lf 1144014369366540342) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 8707691939896383438856) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 140203907735727) (lf 11544059948)))) (node (node (node (node (lf 1335443) (lf 12886237248) (lf 1335443) (lf 1335443)) (node (lf 1333122666856742920) (lf 9371900858127027437632) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 40136939708425) (lf 11812306956) (lf 40136939708425) (lf 40136939708425)) (lf 132507192107185)) (node (node (lf 774704907278172292) (lf 954846689523990552) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131953275027628) (lf 137997837139976) (lf 131953275027628) (lf 131953275027628)) (node (lf 1761367) (lf 101166076067876) (lf 1761367) (lf 1761367)) (lf 2056435)) (node (node (lf 7822230220957885309060) (lf 9371720695450234617886) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651826838) (lf 16845946950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 9002839860469435924516) (lf 1827031) (lf 1827031)) (lf 3506477)) (node (node (lf 990895282651873428) (lf 139649520484396) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592311) (lf 1044949473161969744) (lf 4362592311) (lf 4362592311)) (node (lf 16577798375) (lf 1098987169320435782) (lf 16577798375) (lf 16577798375)) (lf 3211631))) (node (node (node (lf 11074117765) (lf 15033172035) (lf 11074117765) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 1144037459110920264) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027366541) (lf 7674674273965792755724) (lf 14027366541) (lf 14027366541)) (lf 16443662547)) (node (node (lf 5435940877) (lf 6641539521041959993372) (lf 5435940877) (lf 5435940877)) (node (lf 31339638464533) (lf 738675560569667598) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167561) (lf 135251071254566) (lf 5839167561) (lf 5839167561)) (lf 3162371)) (node (node (lf 100615985488019) (lf 7896071241543333707806) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719513) (lf 1044925283906158628) (lf 106115288719513) (lf 106115288719513)) (node (lf 942147) (lf 7231952430489609371686) (lf 942147) (lf 942147)) (lf 3506491)) (node (node (lf 319523) (lf 117659421818926) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 108860778528776) (lf 17114325175) (lf 17114325175)) (lf 7449976939) (lf 3408255))) (node (node (node (lf 13355786375) (lf 8264852997332330070040) (lf 13355786375) (lf 13355786375)) (node (lf 8707709976289488486540) (lf 139653010145376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122059750949006) (lf 9002839848374808018958) (lf 122059750949006) (lf 122059750949006)) (lf 2023543)) (node (node (lf 29139004465171) (lf 8264952078723155656732) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 1130533258775068692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007699) (lf 127556503011396) (lf 1007699) (lf 1007699)) (lf 3457297)) (node (node (lf 1677910025) (lf 9371954882630858309662) (lf 1677910025) (lf 1677910025)) (node (lf 94905178124558540946620442) (lf 138001998282822) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876069) (lf 1071957878195994680) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 125906229502117) (lf 8855446060660679245876) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624304824) (lf 747672313524437000) (lf 106115624304824) (lf 106115624304824)) (lf 1080994218402152620) (lf 774708756708950046))) (node (node (node (lf 10201669766) (lf 7084360455804573614104) (lf 10201669766) (lf 10201669766)) (node (lf 105015240155279) (lf 828747552714588168) (lf 105015240155279) (lf 105015240155279)) (node (lf 16309215443) (lf 9002839851673342902292) (lf 16309215443) (lf 16309215443)) (lf 140204310192311)) (node (node (lf 117110136283283) (lf 116558702215196) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104703966975552176150) (lf 1107970730551590934) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101305045) (lf 135256305746036) (lf 15101305045) (lf 15101305045)) (lf 3408159)) (node (node (lf 1269787) (lf 7822284272944942678060) (lf 1269787) (lf 1269787)) (node (lf 9224227824150015983770) (lf 891820488761327684) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547845) (lf 882806690624864312) (lf 16443547845) (lf 16443547845)) (lf 3408225)) (node (node (lf 1035927981531652258) (lf 8855401025763917086774) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15369543813) (lf 7305793433487435923464) (lf 15369543813) (lf 15369543813)) (lf 16040943791) (lf 11678277678))))))
set_option maxRecDepth 524288 in
private def p26491 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37b62fc863289ab12ec6f684d49d9f18342da457f806215fa766c1151d97006404f4ec989c6117a6eac3bb1ba91be637c835f0f061cfa763c05d1d391c363a0870c860b0c141bf4e338a4238ca705c05d00f90c560e383151c153b16361875e9d87147c25b430d838e0c342d681fe8407071c1018201060a09d26e4c5091b913a760e38e9c8aff0f9c2b2857e9d831bcc1e5440d87d21032248c2550549123e248848e87ef0f9c1fb4e3d80ce071c18a8e3c9d7f16342054df5838e37d275ec0b100411036251840c9beb0c2c6fa4e9d8b5a3a7275dc6071c653ab60b98eac9d4b12bc752445988b213d275cc3f100d212c420b4eb78a0a125a71bc50d1c6d3ad633c87708f6f188c2dd47958f6e1e52759c56d091a193239bc7bd0e6e0d7a758c3b907c13abe066815d0f63122401880f088130fa4204475387ce059c3a94771838e37d23b6c679063912760b6807c89331264272849c8ea7122401884d30eda1dc43db877b0ea61ec41fb853b0ccd3ab601b807c9d3f19e425c46eb8ea61edc02b8e9e825b00c424480cd07ee04b43a887b50dd50b3e13285e685930b3c164837e9d571d4c24487b70eda1352754c5bf0b993a9e13d8e26888b111427a4ea5895213d2751c59308153a86334855c8f13013474747598f6e1e242a046cf8d9e1d6274fc75f1cc53a7618682029c4305bc7104e9b8dc21bfa74cc23306fd3a5e0cc811c9d2b00a425d4e938b4638aa748c1c704053a3e1f4859709421032129c3c50a5206da123c253048e0dfa746cdf70ebd1b0636087508aab15543044e8b9ca61e3a25dc3e70ada121c1fb440387e2100a25cc4b909d612ea744c479096d15fe24483f6863f0fbc2bf431d863a0dac18f42e78ce219cc0a842e385ce0d8c1714e8783061a5c28683b10d4e36dc0d64df580d637d2742c1370a4612da741c4751c993a0629285f50d5937fe1e18dfe9cff273c0aac383070a25ca0a8c15500260542714c6731c5139f60e2803f03c939ee06881149b9300640498dc88e3b1e9c38e4e79844e09c20f6c58303d9123e24784f49cef021404f4e75815e0082102c3bd07820812739c0d1029d39c62a185450c1139be04280ba9cdb147c27a40d98312036427a4e3d8b5a081229cc3b51c7914de29c84e30a6d39ae17e87c18f821cce3d9873283730f040dc41a1830e0682734c47b0c89399e0e4822d00411d761da83da8d831b043ae840a9ccb00542ae4e638b36102e1f4840a9cc31c243d4c7a10f51397e0e385a90ab939762d4805d0401396e02c845e9cb30fbc201c03b0805395e2ae869f0c8213d2385c1bd0e16076a72ac3a107990fd61f383f4880f0fa42034e538f6a1d72728cc9d1992082c6594e4f84920dfa726c5190a65392e06881169c9304dc29181ba9c8f14a41e286b29b870ef46e14e458d3a148433f86b09c87060c1d48123035939061dc869d0cd21ac271fc52f07a21e043c1874a836f06240db4e3d84560a541474e3b8d3a0ee435943e5944a047e52e86b914bd046608c800b023d0f8e0e280390b020b4c0f5408187ca0d841f1407f8102001c03f46c580b601fa361c0050d8a1b0a71cc69d0cd21ac427586449c6f14bc3548e358f761df26f2c2951bc91bbe3d986ee9c670f0c35a4e318aee16ea717c1c7040138ae0e38e2a9c5b071c2d782009c570c2c1014e29877e1aba713c1c70b460802712c2b306fd388e32c86908edf0fc42d084168d971b2c3b784d29c23061c7084e2181a2054a35ac69d0d6907f60e381fc9c3f0fbc2014e1d87de071402380209c3711e427a47ab8a0a13d2373c7b70dcd1e763da879c8d9f1b3c3d544ab88a212ac27a4e198c5a0a8a70bc49f09a53856244889e81130634044427584f209d41bf4e138f421dba708c4f506d2068a702c6b713391b5e383852f0dae1e1237ece050df9383e2f0828e9c1b1a7410285a90b5a1ad2705c5ad04053826068814c9c0f02e41474e058f7a1df2701c10f01fa0082700c0f9021200820cfc507033d06e62938189017206e26f8c1871be137fe34e85250c0e1aca6fec1c70b5e08126fdc39107bd37e63ab86e98f421ba23cbc7ad0f2d37de3db87529beb16bc1014df38dc21dfa38cc7b90e3137c6284839303411c2e3ac877b0e1537be2698ded8ea61edc3b64daf8a1236ba357c69d0d5d37ae3a987b70f2137a6115828a9bcf073c64f4933876224ca3d2c11307fa1272369c6d30f4937961c883da9bc702640d04de18392072c1bf4ddf8456097a6e3c39f1b8d377636986df018d1bce3a286e18f721bca36ac6d50dc1376e1c2898a81b303640db472b8f721caa6ecc3f309e9375e04d81dd04c137561558dd09ba70e1c47b4dd184560e541bf4dcf872e373608183d49b970e54151825e9b9306840ce83970235371e15482fc9b8b042c0be4dc3831204d40db457f8afe100a3a6c6d70e991e1e36087870a811c9e3d387268e431ef43904dc181a200826dfc189037136f623c84969b771d0c6dcc7bd0df936de3e287058f061c123ddc7bd0f7536d61ca825a9b670f446d8c7bb0f7a1d0a6d7c187013a0e640d04dad874236ae1c3818107a2023c3a581951b531b5437c4da78302023c0ca80c70db71bcc3dc86da833f061c082819e87ab061c0cf43d387aa0d3c1e94da5830213ec1c381929b47060c28783a3035936862e3837909e9) (q (ReplayFast.packedGroup 6 0x149471d4fa78afa079a7d2c6730d613e8e34b8a448e531c143944fa183e209aa7cfc3931ecd3e761c983de9f370ed414c83e09f33146c29a45d38bb2174c2ae4f97874a1a9a72ac3311ca93e5623a85369f270a6c0404f9186620f327c7c5e50d513e3615582e08af715ec70f4f8b8cbe048418e47c18f821a9a7c4c10b092d3e1e39987009f0b16a40ff4f838bee0f0c1458063051d3e0623e80da9eff082469c43db86960f6a7bec3b907223dee1a583de9ef3040c1704f7787223d5614a8f549eeb11e425a4f7383e20bea7b8c29b1edf0d2c0404f6d82160b827b5c5030a3214d2741c5031d053da628188f68dc70aa40f886e30e4e09b27b3c3b306820f7a7b2c3af076224827b1c08b039a09627b0c0e103253d7e1b9825a9ebb11e42494f5b86da096a7acc11107a93d5e3b387c49eab0ed41f04f53876a0a3a7a8c6650d4d3d3e15487368a2f145c29a4f4d808607927a5c1210cbe0c6a7a4c57703cd3d1e0f381e50a86001c7174f4587660cfc1ef4f438dbe1c0a6f7c167091200c46f783f69e8315dc01c81e89b8301846e040d381a60ad279fc2710e4e1b8a3c6c48d0f190a1e03182869e7b18842dd4025804a10bc7834f3b807e07a279cc58103cd3cde2c18f289e4b010c7924f358a4636fa74bc03d1d2d3c0e2c180471e053cce021858105b607aa798c545046a0dfa2e2c5c504693cbe13d829e9e5b0344168811a9e570b4c0f54f29808e387a6f5cdeb07e93c9e0238f049e4b15dc791c2d103d53c862b783f49e3f16842dd4f1d85560c6a78dc62d0549093612682030a8607ac0f482c7048a09d41bf830903f9093612682cd03c93c66122837e9c3309fc1eb8e189e2f16040f54f1585560eec18d4f1389c612da788c3951bbd3c3e09880da9e1b00e402e8f049e1715dc0f44e6d88f239b2784c505089914ce27585329e0f12241fb4f058b4615dc781ce911c5e07ac6ea81e89e03160c0f547a7809e0afc3d34eff8c5a16ea77ec58303d13bee12781e89df3057477bc40d09461b2e36587609d8b0334041802b07d23b142064ef5807207923d3c03107ce03343d38eae9de71b443b2840e9de3147c2314eef80be01ea3d7c103072e14241ea46338bb618ca143c2870f5d3bb6010813f01753bae1de831a881b01542064ee98c7612ec33387730ead3b9e38e86e29dcb08cc2ae4ee3871e0b7a770cdeb0b693b7e1db83e09d5712240ae84d299070efc1bf4a3984aa187c14f4a37860e054a16ac2d5092526ce755857e928f14a46df40ff81fe036a3c6c56d07ed1b161c983d488570edc0d942c1988e1b1421582c1194a11843c68c63128e02ac64189b3146e17e42378a389dbb0ef40d949479906251a76dc2ad01b51b163628ed980be1ede01a807a885732943db842a9daf017403d4ca38562036a3dac7b51a193286284819c885710ac6518419194110ae02f876f194210ac65346c18b1a1b0272ec27d1cb93b561a1831c9907328c2518c829d9315ec2264e0d80be371a6f1c05f0edd1ede6e3805f0f6e32926e3c03b00f5369e29481ba9b4315d43bc846098c7149c0da42c1858200d4362cca5188e02fc60d42c18582016c3628c9e8f7b1a5431e86928583016c652807d02da1ef43b784611d921edc3dc82c10ef23272160cc63064615d42b98ca1092a0b8c6568489058227423decca71b4211843de87b3193936863d08ca70f7b083c64d47b989d6117a3dbc42119451ed6689820f1a091ece13e87af8b5238ba3d6c527078a36fa3d3c6e900091e961de85271b7d1e862d784168f1b146422f412d82ba04b23c5c38d1b4d1e0e0e38e0c8f031a846d0477b806a01e23bcc59d0f6d1dde28287a4832706040c941a9830606a20d7c183035d1dd62848de283b706f40ed4195830206520cbc181032d06460c0819087f30f9c1fc474f864a371a0d8c183036106b60c181ac8357060c0d541f7837e07da355c6970d551a9e34b86a6881f0fa420746a98d2e1aa22bfc42d0afd1c1e3a787068df71d3c37d47678f061d9a3a0c7830f011b463a086d08e771dec39d46cd8ef61b323b1c77b0ec51c563d387148dbf1e9c36f472d8f661cb2389c7b30e251cfe3dc873e8d931ee436447698f7a1da2067c7bd019d1cbe3de872e8ee71e843d7473d8f5a1cf235fc7b50d7d15063c685408ed71e2c2a044e18ef213823b4c77309c11d9e3bb84e08e7f1dd427044398ed610e239ec76708711cee3b4843886bf1cfc1af47398e760d7a371c73d06bd1b2639c835e819f1b8c06740058d920012363c6c700091afe35f80048d9b1b3400246d18da20012751c0511d451e262128788840b071c10241ed838a07b272ec1c71cb939a634f8e689d031a747404e6380ae398a724c1891c9137961da8de49c57019c7154e318b4638c206dc18b01b5191634f8644846b072411a46ad8d3a1ab2358c69d0d611ace34e86b283ff071c0ff419b830e066a0cec1870339068e0c381a283d707140f541e7838a079a0f4c1c503d1171e35085c6882f0fc420b42b583960ad2241c3f3090507960e281e4836b06240da41bb831206ea0d9c18903650c5603383149d77149475d4eb98b563ae2749c0671d253a9e0318ea69c8b0efc7224e478d3a391a6fec06b1bf93b4e09780209da3016c362c17100f9098e0b886c4840301740e3827b0401097612e836504c5) (ReplayFast.packedGroup 6 0x1a1c792816f153629d42cc844305d212ec5418117029a00cc003814f093e15b63448ee9152d12ee0c58187008a0cf408a444389de13cc0c48e0902a201a425941a780a60d9c274837509e629a40d3823d166e29d434482e5152e125c16ac48b04ab0b0c4ed423d808e19020d3c05314d22a0c0a681a70d122cdc32080070d0629fc53c818b06de0dd40c483191536055c1778599093e1d4a0d3c14d00a629a401883e714f206fc3148571152e15b425d87510eae1ea40d386871536166431d8eb30f0e0b0c2de8b3b14e9069e029836706ea2cdc170817f84a23d220a6c05308363c7c543404b964e014c0c58189155a09540e6857d0c8209440218ffb000e008c0f382b70096405c59e8a8d14d22a5c2b2842d1e0e12243ab86e91c261ea47578eb314da18ec54d830f029a055c0ac8e1680972c9c12a857d04a2079c15b8aad1ff6190402380430932008c003803f039a014c277836f09e60b542218e9d0f661ad425b86bf034e012c5628ab7158e2b0c21b817f1d29069e57a8af115922bfc3728afa8097012c2528ba7171a2b9c2b2802502ff37e4757404b82fe061c0c4804b0382070c3fa87d90fca20ec1c681a70d2e08f2025c04b017a2ad2025c04b093206244158adb15c62b5455084370b163a542438ee907ce020c3ad894d02521b42415c0bd15622acc55786e5886e3a5431d8b708d7f13bc27984b700462cf45348a6314da299c54d83e71d5e12240668083009e1294372882b0d7d095612a8b488887018c566425580a62c8c5608443000e018c55f80bd04aa2ac2221c05316462b045668abf017a03045588443173d0b560c584ef09e60624033831505a92b0610b8b04955b014c5568ac1162a2d4a560ca7f16362a32556c053163a1904128803f167e18ac7978a7115822ab405e8ab0955b086405e8aac967f2c7400387b3167d2c7658e8a8d14f2083c53f4ac1958a08645604b37966e29d453c820714fd09560c3818d04a92cfe277900508c52c8e59f8b2315192dc63678eb2957f2b1410b8abe9693014c5384b3b84a2177a58ecb1d16fd2cde59d8213041a2cda59dcb4904122cea5a9cb71042e2cea58ac21916292cfe7ff8b5304122cfa7ffc211042e2cda5bfcb7104222d22591ca79041629d258ec219041a2d4a58dc215043229d258aca8d04262cfa408c62910212b360c6818904f602ea12ac255013d095e2be825703d120462d18ffe80a72b340298b090b462c3c02ac6291ffd014e0298b15040e0152407c18b031a203c4088020959b014c58a8b23042a01565829027161d014e27784f300fe05640b981712052014c0e38e9d201a12dc80387a116fe2bac58e8acd16362cb402a9002a00f168c1a18e9080a701fc0b884ef09e6014c81290071bc5014e812902900fe1a1c0b8817302b2371c5758b09163a2b3458d8b2d00a6106c801502980b2017402f9029204b2c3c8129027160940a62778b9308c9409e01c86409e3f18a42b88f1e915313bc2798121096a13a424a88a91639155e0c5818d0aae156401050259612082c59150238a9a177a454cacd11522c6a320c2510c8122a6251848902ba22a2795c5811e5540862bb8efe8fdb1de423247d58faa023c3f6440b883e102a80fc18b031a071c0358020a03b061c274818d013e0104223500584f6018c3d99004a0370b4424b50198a2a06ba809c5ab082d401627790189ffb13bc8099005161e18ac7fe827b203338b422e4ffda00a2c3c314818d0312405c5918b0914e2016405d82971ffa082c58250179646084458450159b760f3a802d0050c562c3a716c06b1c59401680290138c3e2c3a808c1f113ed401627784629727005400b859d20092e0e33884b296ff2dfc2168b9296ff2dfc2118b829727106c5c9500f806e05da806c18b031a0fbc01d8020a0170de41b7818d031202ec22d828a9ffb00e47fe50098cf20c6a803c687096d40162b8837509e6170c2ae86890d0e1912801c4890d9539ee0228e7a85ab0c2c0ab8df50965045e0c5818709d213cc08b82d5022940063138fff8ae216ea59ecb3d008e00ec53a4b3d950600e459e4ffd831606340f481c50a920082747c3a3079d1b2e25086cb1d1d3c0e2d7806b1e053fee16981e69ff317442eb855c9fef148c33c8149096d1d1e39987469feb0da40d04ff389f63d820a3c141028e00827f8c50d0d2e060427d873e9fdf01c40654fed877a148c0a481b69fd713ec7ed4fe9877a04d40d94fe78a4604dc0da4fe58a4604dc0db4fe3877a05140d94df389f63f6c6f9852e9fc301d406542438132068a11fc24306a608fa7efc7bb1b720ec47d981af0bc202842324e878cbe04847434fdd88e6118a7edc38d011e06524a1c50d0a1e250a5f0cd55085e2f827ecc673077e3f5e29286b09fab040c1714fd38a3e104c23242918ce21484358428d85220db41464fd18a3e04c425b4fb1872e3ec27e7c6711d013f363388eba9f6b17dc7e6467f8cfe3ed27e6c3c30d653f2e1e68db10d4d3f2616e86571e753f1e2d681fe9f8b03d47e1c48101b53f0601b807a9f7f0ed47dec34b1f393eee2818f989f730e3c1a283de9f6f018c0fe4fb5827a0c6a7d9c3b10a2a1aa27d8c103033519062be81e88aab153c2aa44838c82120a069c64301a5383e0508e0e847b1cdc38b823c9f5f1ca41384fad876a3eae1a383de9f53))) (q (q (ReplayFast.packedGroup 6 0x23343a18889162e17d47408cd70cbe1cbc48289c112ba0e1c81b80ab05e523361e58a9b070e2332835c1f113813e0e0508fdc9d3b02fc67840f38bf23e0c1e180f31d7530c602c806102e903ce74e8de881df1edc618400181e6000407750699b6e06b27a5caad1e9606b2831c5270bf2418a833c4e5089d3e0608582ad1f0141960e682e2a0c702e47ee5061852e08ac1e185f70ea63cbc2d68de89c1f3ecc7079018a0bf04dc54650599626416282ecb311666375282dc4e308993d663038f58a0b32c3c6ea5057877a222c09a81ef04d602840d9505589ee373a829c189077a04d418d8b1520a31a84117837ea09f0e540ef865705bd0bce0c18db90e420bcc39b504d8a3e3f7276ec5151db93b4e0998ed2a097016403d50499cea251a823c72704e5411604e819aa087077c32b82e2a08319cc6fc4ddd9bba1c0a81fc6d50e3d40f614e86349f0304bc7c04e75816a39d281dc12b0a260f2c6dd81aca04b1cbc39081f10656409281cc5250d6540de1ae826705f540d61d681ae9d7b02dc75e503383160ab46e8503184d60d741814f8981663e22121c10d0485316662c8fb71a652e3605583ad171940be6268fb7196940b60f88cb4a0571c7437b43018e0a1c9c3a18300a05302842de50259ee60d741355023872a17640ef8260a03f019c717501d8a52370a80bc12105fd403637983d0a01704d454650079b760f42802c2e3157e1262801cdbb035d3ffe1d083a312451e0e3c18063128d3fee0f88fd1865634ca458c37306ca0de4772485f916204ac42f4f8f86e60d9416f4f89815a00824fec1b701b2054a092c88d13fa049449a4f79855e19127b0c2df05c2010c0f44f5f8656330a71cc2af0ca638e27acc3c31bf208ac05c8a8d062a0a4a719c6711c6519f6156802085e709ac17981a88cf719f433d4f5181f60082797c28b1dfa0a3a790c4e9203a1132676cced194a082c65c4ee59bc23b941bf4f19807e3c2a783c03f1ced3ba61d08ee89dfb018c7484efb8de60f4a775c1f118913ba61cf89a69dc30abc1bf4edd815606ba767c37f1bc208bc2ae4e17872a385a764d0151c853ace6dd83ca9d430e541638f189d2b030c5e54e65977232cc71bc05d03f938d61508cce9c370a946674e1784b63856163837e9bf314a41e286b49b93180c2ae4da7858e098233dc67b0ab92ace2838ab2974f19cc7404b9f845e171a5c9c6731d752e3628981ae96ff0e8c0d74b718732027412f4b538546333a5a4c0ab024606a259fc5fd0b8d2cf61de837e967704840bb4b37807e3bea563c397158d2c9e0958513035904461ca8111013a068a591c10b09312c762ae8b1503f60c6258dc37304c12c5633686770ab92bfe06e82a705c12bee13887210e852bd62f585f10ab92bc61558eea95cf0e5c1ea45f3872a0a5c0ef822b04b517b62f685f30ab903c634b8e36805f00bc0784599886e166208bc42f022d26ce21689b295c700246e44ac1875e3e3a543c507150d162e2c4858a88872b04221440b809a102a33fc3bf0cfd2b6e2408fd095ab0e5c7bc4aaf87163d8251bc5751dfd00c60188f06830b035c51b40cf830a033a39ec3eb0e7910e61f584388e770fac39d4aad8a2a2aba28cc3ab155911c628c8470905714944154acd80663c82564c42f1d291e36018878c958f141c7ac4ac58aee07aa3bac1870ee92b0e1c9819e951b149c5464ac187e2407a55fc0471df91e8603587a083db011c0f64ab5876236e43dd8ab4956f0edc7f24ab58a2a2abc0d6865f024212da559c3d5034202147014ab1821e068a557c3b10d4d2ab62888f50954319b433b8ff895370e141e54a9789fa3f6a549c5151b721eec0d682f10d4d2a361e080b903752a1e0888659092d2a0e764844894f30ef41558135067629d6339831a94db17dc723453182923b72238c50108e214c2534c32b07a5299e0d78f430191298e1cb819e9407144c09281ac8a73143c34b86b70a5e38dc3be85e11b7214e405081ae92670eac49949ff9c6a1a9a4d2c529078a1ac24a6c6591f11222e09a83bd062d22262fa8e4690770e547af82de9057180433786ac902302ac37886f70dc236e439086df0e8a06a406383cb0c2a0bb4139480f8ce21a3a3adc6710d5915ee3ad8462891f0114247857a8feb17ec2ae47e58772284a3ecc47308991d6e737806508b91d4e1e185f70d5d1b963378ea08d7f0f142948e470d6217bc75045bd878a369a180c39f044e0f2c1af82eb04d50bfe180835705fd081610281b681e3122c16180f08b3315947708e948b171584767456d9bc6147c2ba84030977141470d44438aea01ac70f876f04af141473641a780b603440b6815282df0194805414d802e399208bc1651c2901562b283f48097012c5874053807e095a025cb270096014c4088055160a082458440558ae20944314902300a9014e408805306de13a41ba84f314f2045c536814d14d205740b78a7f166e0c5c0bc820705da190411e8b3d092a1224444416f94da29a40ae8a7909de0dbc1ba84f30d0e12dc1908a9b05ee12940ba888a829b014c08b8a6d14f218a41bc84ef06de0dd4279814f166e1a1c25b83211536166417b84a513fe05344078b9315261ad450185e5134a02dc149414d80a61a1c54d8023008a2a0c0a6856c822f014c53c81a7022e2cdc0a7c0430c81045e029818b0312) (ReplayFast.packedGroup 6 0x210448289c1140e0e1c1e587430e9236e439786df0e2a2d242ed89f100e2086c0e682ff14aa148c7af836d04c2022c04a809b018a051c7d742ff824e199417f4faf814206d27afc72f0e4236fc0db80a102423586135835d05f1263e07788b7066e01c403f8bba81e7263c6b080f307ca0cf46ff83e505460d4641581ff152d03ce6b080f314be2e9c4448fff1ac20c8c4e08a0712ba02ac1a84d6194be37fc7af8fd901de22dc6b0906e9ebf03bc5d38f5f1f073584195888c9ebf01fc5dd88a180e201d4450498f94be37fc4c740f381e6297a703c8b712ba280c7e68a54931f263c5a94b49916e27044ae8b49140d373619b88b690a30f4c1e8838710a135861968a0690a3214419688e4952f32cc4f8d06b140d263e0778a5f111240dc74083bf1f8e33044c7868719ee084403f8bca931f3a041738c8f206e0efc7e38cc119b60bb44f8807f00ea2f2a4a3c121035923362f28fae9023246476e89688cff17e470343539cea36fa179c5e11f050b66760819081df0bcc1d2883d10820b640c38397020620444cc8385128e0d2407782ab15aa0b7432b8653039a0d4c4e083bb163a1a842a68ee486a7089c7af8717047503be50382f305b220444cc83970206251c1a48841107a0e94351835306562a6c3a187450e9236e43dd87190dbe03bc1f28d610cae194c2f681b912ba145480c81ad014204ac6308a550196147c233846281df281c28c8a550cfe257428a8aad035a197c09082f7097205e43b8805f01dd204640882d886a7281c19583a5138241ac466895d1dba02ac3818db90e4e1d0c1358353079523361cb8dcd196a138c7db81fd026606d233fc13702ed0b6617986a30cfe0b641f28e1a85b323344c789050cfe26640478387152e41cc37b86df07760aac1a48841107a3f4416c86570ca617b458e86a104660dfc27984e909de012c2e487809fa33f441b28a3d00ea3f840628467014217e47ee84610526401628f87a09fa30d247b08b178b721a5254bc98f119a19fc4cc8349120a0e1c17983a50d2e2a5c37b86df0e3a2c5c1b283bb055624144cc808f0692210441e8d610cae194c2f68b1d0ba2171a6b0c99906920b8c0e68abf047e172434a8f0b147a00fc7f0846708952c5e1dd82ab011e210441e8d6105c20b7411286570ca607342f68b1d047e17242e34a9793320d2454b48cd8cfe0bcc5038905074a2c5c482838720e61b843a2832b11992c5e4cc834906562a6c3a286e1152f2a5c52586592009263e482867f1332023c1a4838705e60e944e08227162e0aac7af86f10e2e263c54b823b20ea292a7afcdb90e423b7482b895c962f0bcc1d289050cfe270483c8349162d3ba632c810b05c5372e54b8a4a9ac3023c0c08d610476073416e82e3054e196439b8a4b0de22a5a6b0c1810e2e1c7c39b8da9054e2a5c170865914952c5e503906b053a0cac6998fc71f0a35843528d5e8cff0bcc351867f162e372c1f2905c9b970a5c82c4b178cfe0d24482838705e60e943518a07162e0f941e887430f76146452a905f12ba2a4c66d4b178cfe0a5c1a48f5f140d19fe1ca8349120a0e1c420883d05e60e9435189c10cfe0aac827905312ba145476e80ab0dfe36e4370874320e60f4417082dd07ca19642ed8a4b09fa06540458a3d1e6e01d4225846714cd19fe48282f3074a19fc503838720f519fe5038905070e0bcc1d2907713820d24482838705e61a8c3a187450f761b8433f8a5d07ca2b0426b8b17032919fe1c387450dc21d2438a8a070692176c6e5819509fa292c32c8c610cfd372e3a487150e861c8450389c1074a022c835832b162e2c6c0e6821b017a09cc352902496370e5458d82dc98c301d451e4b17940e0cac8358b1718c202f45fe4b17940e41ac1958e371a8d19fe17181cd20d60cac10d42f394be37fc1a482f30556297c4e083bf0cfe19cc1d08a5506360c6409a81ef12ba02ac5c687030e4e09cc2f08e2885e71ebc17949478116066a408c103072e41123c1c12f1ce90bce774834914be281c48289c1070e372c4cc808f044e41e458b8a5d05420bcc085898f14961bdc40884fd0e3a257412083c5128e1864180c0a10f150bce77489051382372c4cc8227070e060450383490f06257458880ab20da0bcc18087028f07281c29483c50f0641ac7e84b1794be0cac58b50799332089c047838706920f446d6874509fa1b8438c8a4b131e08ec83ac65920c9372e4e08905070e210441e8a071dd2372c045907514ba41e407b810720e61b843a283d1102241244ae50798692410c83c895d015641b438186df018a01b40be5079908220f472389a50bf61b9283ac90520f2222483a5079870e41e2824c3c52091372e5038ee9120a0e1c6e5907ba0e61b843a290769b9727044828387108220f41a4904320f6372c4ae907920d9372e72389a50dca08bc2e18dcaa0f724141c38841107a1afc83a90799b721d0c83bc32b079541d64ae89c1171a3f3c52a46bf9c8e17a435f507381ba042c0c984fd149541b60558b3b035140e679b844e8e4b08cc2e34351938241ac836874307960d4c1a8826b0e4a1ccc81c82fa98c331847db8d4685e736e405582f309ba06ba4c7c0dd0216064c0c884fd011e263a838c3c50a521e0a837c2a3198503ce14b822b01e541b681290398cbe3a0281bc5f52071335e2928fdc962f)) (q (ReplayFast.packedGroup 6 0x3ebc04580711ac2299c4bc846705560b7c55f844a8c3f2b541b58fb8835343644fe8397217e25744fe8397217e270477690cf01e63d0c45b8f5f011602ac113908f0af23f2415583b307ba187c31581a90e061c9c13581ef0632429c31e86790cee14242e881a3029a39ca0d4c0ab1dba2e340d48a57024242447784fc9844e3ffa776c9fd1f92022c7764fffa11e2d226b0c12303e20cbc6b04fc981e627f47a189c1072e42fc86c88b71ebf423c4ae8a5f1dba02ac7af4b4992ba2d244f88ffe9f5f423c48c899b015620447afc0711ced3d0e1cb81031f623ee41b58fc89ddb14243ec4e779e8603126fec3a507a10906815824093fb27f44824dcb83de0c62625c3af0e421cbc7d749fd989603cc0c08dfd078e03bc1c389c10742266483d88b7044e39dc39089fd05422c446618737065a0a9c503906506c24394871906c93fb312c079899920f637f44e082271cee1c846dc83c701de0e841c389fd14be438c13581ef111225745a481a9077e43a24fec0f31332089c73b8db9108220f40c086971dba1cdc4ae82a70312149c832836106d236fc85081b7014202bc7af8fdb1b96064427b825701ba11cc4fe82e301b23bb470e803f08913c262398f08a1d304848534e77871a1bc438b81911cee08ea832c38d05be0b840e680dd20c94386113823aa0cb43540c84e7781ba4192020c0411ced3bae29181ba9c970cbc038816a9bfb28941c78c4b01e60f7c1b582df1ec215dc34a4c4b920a3bac07990e11c9637f415089c11986438c6258999011e307c73b803d006a31945dc8163116d37f672588891dd6438472589c101e6438c867808f21d2210445b8a25065a281c32b8653055638a433983bf1bf943a66108c4d21cf39bc0038e76a1c7028405587ad12b9392e77580f3133227048718e4b054243961f28ccea1c7297c047838d1ebe19646e54f5f875e089c37886f70e421b7c38e826b018a082411d4e4b81423bac87089c1015625742938dbf06c20dac63186591ebe07140068e4b05b93d7e05089c10156257429384731ebe0fc422f50e181de289286fc3b71b7d437628284469ebf149c7ee86570ca62bd2775ceeb076e4342775c38f20f22704775908f219e3d7c482808f116e257403880ab0189436e2938dc2a1b30ee481b50d79b521f12836d06d03de09aa86ad02b0475433e07989989a73085469c4eeb871e42fc77550918556429c848831a9dd73bac1d990d0a11f0eb41d7895e9dd70e3c77583dea0f726640478904a05f18ac22e4eeba1aa0e3c1b582dd020e3bac0508fb71382281c0f8902f2096422a775d0cf1382281c77581fd1f8e3134847907a9ebf1b646dc8f5f14bd433e86789c0a1ab03cc2c081e905b600e40be50d389e2139c24a50d1871e0f7a867c0ab12b94336113871d047542268448bbb196a084466950cb8dbe032a84ac59d2129431e2d6868c8de71bcc1e74f7f89fa431a689c36d039238e43fa4be98ee21192099c13318c52f565ea8d131efe2fa2682c0a1018d2f565ea8211042e3412864c4fd070e431e0718192a18b082c65a50c380b2017414450c18c0a3a441444f5b9eb60f725eacbcd04162f5285fc3b707bd42f62d48608a17707c481750b9802207f285bce7518c542d62db8692a167176c858c4730c693de623f866b0ca63de2857c5d30b8e1572856c0ab1dd542ae66082ef19b536de1d88db6a153116c25c50a785560c5a852c1f117a9428e29390a1836e01846df509f872a043404b819aa13b39d40d9509b89c6119284cca7d16b608645b1509796b62d1c1068a7ca12b167c35a50938a3e1172088c507022142462d680631c5d423e1788c50a11b016403d80090175282650489a69f5317847d447f58a4a20ac3fa86b2a0d3144c1d88519025641a2504ca05126a282482bc3ad20ad422e8458213041a326a845cbb7040e2ed2844d089041e08345e15089997608645db508785960dfa842c07120f941fe09a907f1115420e6a38bdf0426342a3c1c527036e1e0c6df5081842a326a83fc31b0b5a38bc03181b2a0fb07c41978bd6a0f7018c0338c44a0db0aac339831881e703cc512834701e628941ca906d07660f7a836c0f3144a0204836895d140e0ea40798a25072a0a5414d89c113e229748238a5f20f30ee41ef504781563b742f290470e0536de11582891bd202842f08db7203141d682b8a5ca0e73e147e386aea0db03cc8368a24a0df0174748506d876e0e541ef506b9f0e0c0a82bc5e51dba36de6db8fb281e70f1c07950538ce6269280bc4871afd19fe0388bfc8be70a5c115867e8bb317642f9467f878219fa079cdaf01e53ffe38180ab0e4e09aa7e8c5271fb93ebe7d7835d04d609b405086a5202e06ea7d7c2f905f6048435281bb014209ca788c67902920c6a70bc12305f937f618c85e91cbd0bfe7c282fe990b14547214a87800e07f24c7c479150d214604e850908991a8e7e38dfd03fa019c25c42ff9bfa3edc23040f381e61a8c17f83e516622ccc66788511baa0a8a428c0ef01e61a8c17f83e5074a21443a18db9131e22dc50381b912ba145409181ac931f03cc35182ff07ca2d4a17fc0ef05fe08ac14b8b13161e416445b8a07065a330c2ed80711e22385c5dc809b07823b444ae812319090bfe4c7833d05fd3d7e76e895c85ff263c19180f3074a03bc1ca88b7107a) (ReplayFast.packedGroup 6 0x18f645b88a10445186e31e81ac84471b7411f871b0e3e1c4c36a82230c363fba36ec6170c32088c36e8feea0cb0e4c14f8edf1ffe222e1d990ec843f03bc4f0821f01de24144cc8a2520f6281c0e782a9064e222c1a58c61984239f464f488b87164192140c59d0d25087e1408a5d01de289483d83411ece02041b18c611116087c4ae488b911609ec7f44c61920a22dc070833518c10a0607789e114ba0a7c34b80ef120a266451289c103020e2c11385e5075e0a04371908f0682281a888c51f1569443e04c819c92e30e0c1c28970a21b06e44ae4a8d82922a32878d0f113c1442e335847f096504ce73a81330041442624080db06ee13d272bc5ab1cad385e38087331c2d441e11383890d913b7e1c98ede96e3176c5b84e1785520ca470b51058012006408d4dcb8cf21a3a153c6ff0e061b2439382a71b9609aa1a9c527030e3784284877501b20d4a881c3251d6543ce5258a0704ae43ca862c3252189440607789e0a1ff17d46fc50fd812a09824d3c01b002a02ea35ac3bf0a4a43d42fd86b486bb0d7415389a704d51e6e386879aa1f719c474450f980da05d287bc32507950bf619482fc9e9f0e9c7a750f58a4a157433d86010d6943ce4ae8b2714a939ae1d58e990cca049c7354e0f9b721eec7074e998a223a62878c325140d18ce2398632a1df19e434950ed86820f721edc3b707b543ae1c883e0a1d319943a74ecb806a05e2140c08f03023b2a06fce4705021eb2067c0df019d3b2e15c8eca9dcf16842ae4ecd88ce172481e4ecb811e0e340c08fdb0322136415d4e978f762b0215dc2bf05763b9c11d4e69807a3b2c74b42b987120ae215ec2bd047531866108c670da300f4766428583121a741e285290f5a391c14881b72142054c06b837f010f0a1404342b98de21bdc39b871d06ba0ae411d40e781be039c368494783f20a2236cc3110511185615982738ca239a210fc0ef13c226640e7821f0db208fa10fc3b10a2a1c5c38d871f1b721eec38986d5035a048463080cb0c36185410f81ef04e51b6607789e11332073c30786190c2e43ac63083b10a2a032c87486d903de36e44a38272a1d71f0c36f8c61019543a6065821f0dbb1c4c36e4c37811e30da872c03903d5438e6dc87bb12460dcc7074273863a1db432f8a550a221aaa137c27306b209ba86bc679027a1db471684b8a1a304f428f8e88a19f176c78450c5a18a1d3a858c5f92161431e7b990c58e8e0f2a860c6550d2942461c584fd01d2064a1e7c39f079d423e4f0899920f630de0e78c371cfa3432707c3b11c1d41d601b8114964f0ea4593506d825e0ad2832c8b701c21cb40c850478b3e1a02815c6e103253c060238f008e5b1bd439682c49f0f04ac28982fd1f0e06b2446c2990eb9220e44189c9066a2232441c32f064e220a4f4d02b13920cc44f4502b864e0cac4e650298016004c03c50198caa1572804c3271a8d3ffe4e08a5f075e27044f88a5f12ba411c52e4c5d807e3c5a327d0c519a5192e01f803d05b914ee327853b0c9530fe61f8bf5017a31726e4c5fd1b913f26170804305bd381e28a83b103592a4e1d88a92829f00d476b40f387624062077c14f037203bc19e8e0681df053c7038b93029e381c1dd82ab1ffe289407788b712ba0e8c07989991f921d0c19b8a9a9f93297c28a8a25074636e450181ad1f922952703cfff144a03bc45b895d074603cc4cc8385029e281c19683cb0e8636e46428e0714bd3ffe1a3814f076a43427e4c12120113e0e7c189e9065e225a5f4cbe905253ebe2fc8fdc9f4b14a405c8a8d0c0e3aec7b0ceb908c93d7e118809301113d460508eea92ab15dc2b982e283c7049c0918954821b04340f182e29e9716dc8634f438462022279dc1c9038e0a2a788cf8705f13bb616e88cd03d13b862be85de9d3319943554e73a1ae1aa2732c2ab0cae194c58e4dd98d423a620a2c5ff0c0a157209fc145027e008256ac0b9151a2b5403382889b9b14146de42f58756145455682f50359358634f8ee095ab4304147414f829e0cf456a4b3d914221de5e18bb704162ed22e2c07110ed021e04385c495ab2cf40798ad5053a22844f88e64969301c44464b3d868e053a573c1212051090e284839704852b8e3708fda95ab0d240a74a57890213d21a9c5271bb20d4a4fec38507a1269e0f7831693372b1c1cb81870a121ebc3ba8ae31ea22b9a4bcc3bd1e2125a64668f3b05b924d64e0908f14be41d44ae49238a2a0ec46dc87bb1e9524661df8fa4919b0b742c082e0829f053c07988cd01de373414e8cc2919b053c512481185562cf230fc1a91db9053e4fe839720f2053c4fe8397217e03cc4cc89c112ba297c52e8227211e02ac4668edc829f27f41cb9079029d06a6382835e829f27f40d4861f116e053c4fe8397217e03cc1ef892306d60ecc7b089350a8607c419781ff1969053e4fe839707be20444fe8397217e423c0a782270352187c1d98b4890db022c6f8481193fa06a430f88b7138614544fe839700e20f7c1b583b305c2269c06e81231c860cbc31ec7010dde05aa0a7d0d901e627f40d4861f10da25a41cb90bf12320eb4055899b10221c0c38087270e6618f41d68d6112f20aac1d982df05c2053c1ee463d81e627f41cb90bf0352187c43680f312d224641d6899b10221c0439987030e4e145405589fd072e)))) (q (q (ReplayFast.packedGroup 6 0x105a74cc31509653a2e2c58e8b081539ae2ae822f215d38f62868e3e9c770e1c71f4e21871a064a70bc1b9053927fe4ff852e9c2b28542648a1e9a270dac1b082de99a73e147f18e2e97ab01d4452495b97aa256c5b18a7d04222d1a664c4ed08b91d761c7875c991713ec47b40ff88fa03fa408c189102132261c3819499072ee4664821119652ede2e4804a952f120454b4a178b5e3fe23e0c4f914390c0e1d587c10605225644a8893098a285a44ac4cb097a225259ecb3d115a13145234b3d899612f44594aeb917a132c52842058b5a38f410241ab8a1e1b5c0d540ff855a03fa54bc2ad1e1d193e3278c9e85b72afc24a82db0925294e0048007017528e61ca8ece940b04c40bb49e989f613e447f49df870e0e1446849b380be269e01c807a8dfb1bf40d6495f8072412a4adc2cd1c2922a634e82ab1905228608380f71ce9217e0308063214d20c61038c9c8cfb0e5c0c38de10cfa0dfa409c5db08e621423fec1f11a851f9e030805902f1144e29786fd035d0d461d38f72862701d485240138026001c08e41b18a2604ac0d842e78ca24062142c3a50746257a125cc9f1e92334a124c189049606ea0f5c22704d9078e55f8fa71cfa112a092c1cf1a31047e1a08080810f021c76f40df823e034c06f83c3077e20ac0ff83c305460efc54b41158552441a06fc0d3023e37fc29282a303d61ac2069c115023e0e4c1dc8fab01a5035e73e8f4d0335034e08f83b9022a0e4c1f0811f077237fc74c869d022a0e4c29286b11c760a7c14280d30696047c32f80d705221a1c173812501be323c64486171915034e0c38a390492066c069837e824b078c092430f8752385a142c11f022a0e4c83c401d934e00742ae424b861e0dfa0f1c1e310bd037e45a89df140a256c52982a9065233f206bc11f0d3a04542948841078a06dc3d6818701ae037c1cb81031f620d246f080851da6078601a817c81bf045408f89a5078a14a406f8edf036e414c090865f1bfe0d4450340d7823e0f14829869d022a14a406f8edf108206dc85081870ffa035c06881e1072e0a141bf819b1a26092c32b82e483c33e0c1a68cc281bf078408f83c50a5204540c3869d0626037c3d681b707321f9c6f088411cea201e04b810103350c4e08f83c50a52045434e8313214206dc3f387fd878a414c14881528fcf0e640c380d701a2091c0cd435193c2270451283a107064312189c1e101be047a187c3131cd5088e1cf90c483c3047c08a8393217e0d1c043c9a5072642fc1e28529036e0c3c85087ad1c8e061c34e8e6b06fe021c123819b0522388208ac115023e07841df83c306a107860f08115023e3f5c0f5c11f044603bc3398687069a33240ac87e70ffa32cc1088bb902e600e463281eb1366160c66247fd823e37fc18647e79992394464e8ec7042e2ee2111c0ef023e330c7ec89e883c30454111811f077243aa0a6c03900f1006600c8013017500760a6801d0175045608f8115030b37fc15141158446047c1dc8295030a3e1c3fe82451fae07141a083b905220d2c0a8832301de197c33487e70fea0e441dc907301de1a740f08583022a22844f88bb6822b40a403c82b5022a017c1bf88a915d51ff608f83b91fae047c111829507723e1c1a0907306961a1c03f8b3c8fcf1f9c40387fd102620c41d68edc830b047c1dc829104460a541c8869d03122694294905320e23e1c343834b214206dc0a9818500160dfc03c824516793e1e08f8223072241e206fc0df05413d8e1d483271dbb0aa47c34e6b81ae190a111c223054a03bc4cc907b13c2307c0e78e6a9d333f6408f42eb85d63cfa321c643056939ae73e8c9c9c970aa467ec3a91f0d088e08f8223010218f66ff829e84470d2c31e83c701de29741528ccf116e266483d822313c118f6512811f1bfe03bc14f8ccf01020c8c4f08a5d133241ec0e7863c969302847f442bb8a12040488742b98cb23db20cbc18105720aec0cb46dd873241122e2c0ab064e42ea08fc11f14bd088e0e78071066a088a08fc0ef13c2047c6d785c50dba2d2467e8b31144a0e941c183d10e861d1437089051b722ccc84890f299fb1b742e28cfd0686336c1988a249c37084469e4ab18a0e0e6404b8ab099fb1b7403f88a117952d262e286dd1413333c0dc82a2926b0edc7bd45c5823e0e4436e85c51eee3d141a590bf19b60c9c50445c5823e3ddc36e893514ba047c1c886dd076e0f7c1a085c51c362f2a2e2c5c5169217940f88cfd1f0a330270dce3713e2330236eca5d0dba0f92625c3ab1d31220e0558a668dbb047c6d786dc8e1f0ebc76e46ed87223d9a36ec11f07222414376888b140e0c9c4418a07064e0e4445b88a101c21b744ae83b70e1e08ac56a470f81c2281c1d5832705520e2c0c08697138227c42f286e31cd6089452a852318961bc438781911ec6086a376c905023e0e4414a89c11ece17947ff8a0713e20edc154832707be0d2c45b80e11cd6295429181b7189604843768e4a91070d2c661471b864e40b210fc5231d11047e10f811f078e386a389c3bb21c5047e08f821f843e440236ac1cf1961087e10f8713144a266407781cf10da1b52389c21f1332073c077907b0dab30b473e8cb0843f03bc4f0821f14ba0f9483283b51f3e1b544cc46dd87561454091861a8dab3ef407788b71142073c441886d0445) (q (ReplayFast.packedGroup 6 0x15dc2ba84a901ee009c19881a71a421ae40f941a78d061a1c2af85770ae215d425480f7034e009c19881f30d72074a0f9c9f50ce629120e9c1d30aea1a1c3418d911afe13540ac807f0cfd069e19886bd1b2235fc6c68d2117ae00cc0e783f70eaa1d5c3cb87a90c9214f42e740278b3e1a0c34385770aea12a407b83310706157c32f839f0552009c35e83cd1b2235fc690874317ae00cc161872f07ee32043a782fb0ea207cc1048e5317fa103401b8eef1b09009e2a382e9066228f40138681148a1ae45eb8f5d1465009e51e83310ce23e6451e84ff1ed228cc074802718f2121c63f4027947a13fc51981a71476146c17484c1004e04840958949078a06da07bc54b0a922fdc35c86bd148a19cc4fa89d7065619c433982e3147a28ec8578a330982229407b8107034e009c09590491291069e68f84871a35009e5fc81a70c7a082401383151a8a135469f4bf9992e121c64c4bf78abe275c5fc832b17ee27d25fccd911afe34845eb80330a761b3c1fb4bf78cbe19e433982ab14762fdc522904f0a220cdc1d28ddb1f952fde17182ab114a28ec52280dd209e3f54774851113be23dc5198f9709fa40ac3df4bf3a01a36925f2c2ab209d140634386830aee344c2a3859f0a023e6428b8be5214e1a025ebd0171b2129fe8758d228c7b2fc42438bfa89531a0c34385b90aea034c51484a9148215dc31e8a4d099212fc52e8a590a02145a31ecee913c642bc1988a5d0986296466d8671098f1aec53044a9948222e426784c7099a297452c8f5d1499034e2ba85b90aee1a1c34180d3148201d431e807f117229fc12584cf098e133452e8a590952293253fc335065e278c7718a0a8c7b16e434180d314821a1c2bb85750c7a29fc52c867914160c9c85d89e28c7b16e4341857101a629042cf86870aee15d403a854714fe296433c863d17ae1dc4748805d04952f5e6a28bd71a7e121c20d8a4d1a8212640848eee94ff130c25f8a5d215e293231eca4100ea282c0f889c5076a3ef48898bf317c22fc453f8bfb1502121c31e8a4c97e742ec4f189090f6e26740e7808f185d12a625484ff09252f9618a900f02f50b5675c824b02da2f9412a8d7d05aa31e212ac41b1b0631ec243825497cb346c20d8d1c97bb353c20d8d4a97b705ec75c8315179e081c0924bd197fa2fdc3078bf881a711c406948b5840e2f721b3cbe308362f92125cbf108362fca092cbdb08362f62069c0d30b721a1c6fd40d3849616e406985b30b3e1a0c34385470aee15c42ba812500ea2f44621836714fe2a0426484c314a2095c52d43678d0e15dc2dc85710aea16cc2cf86830a8e0494069824b0992130c5288a5b116a19e41b38369072218f40404c9381ba1262621c4c90986294452d8ee90cf227941938a0c97a3133c45e424b8b72034c2d9859f0d061a1c2af85470aee15c42ba812508da01d435b824b07bb36345fe8d891afe3484264841b006636141fc8ed908a61d546218d8f0f2e08e42df85ce84971a0c34385770aea15c42d9859f0b72151c092807501a61adc040824b17a62d0c5a08be909923ae46f1909b192619e412b8d0b05da27ea125c2070d061a1c2bb85750ae216cc2cf85b90a8e049403a80d30d6e02045e5909b198104961258f5b07ba262c4eb81cf024a343419a8327114a27d473486730b8b28f435b8a44849743144eb824b00fe229403883351775092e86289d70496262c1c88295217e3d9c4da89490b8a27d2125d0c513ae08dc0e7829f076a3ef447b808f04961edc60d424ba18a275c0e7823702f60c54845824a979f2f3c20d8bd0a1d73ae40bd4d79a1d63022691c42f084a35e41098d22914701c403a88a29dc70aac7715113852a3d6a7e0d0bf01020e4414f48b580fe15d42a386870d06167c24c810902da3bbc45a8f7508f2138c24948b587be3d9c1dc86808a6713fc29984928c7b18f412b86808027004c7e047b79f4e1eda1eec38f1a260f72455c8ab116a1324451510f84263452880cbe91a9e081c6c250f3a09611924ffc50d13fd43b62828492a1d7349c1098d7e8e171c2c1fc50e39d6a1e8226ac48709a9426e2cf805d1d2219e46f185750ae23a9c72e814f2136113a807d00f1dad39a62808f6f053e42bc85d8517076a438c7de844f1f4e39a43db817c9eb70e447ad50e39f323d9c34050c5871e344c1ef50bb9a263ee27aec4ff1eb942be27f90ae9bf702041dc8dfb0c7942be24984eb0a692fa6695841b1a4d11461b2836108aa11445f482930cf21e826d3c39506e6369a501caaf1d36280a7b6c2ab06763db2852c38b0325389e0318e269d9f3b3c2305065870e41920d8c3a90361423e1c990be967f08cc59f4ff387163fca7a1c0b11e8517fe2ff87249fbf0de402585c906ce097a29cc3b10a711b8e1d386e29d8b14547ef489380a23b12096c3e7025922464498a0f09962242449c4cf0992224a83dc3a507420e7c4d550799426133c44d4a1787e2071c50b5073871a065274fc13d1d3d41961c68984a08b411451d84bd1465411626184c9148d3ba61a48ee8952f03dc54b49598a1a143c2858958a06b0e8c5015019815640d27ffc4ed08c53f8e28f84b49faf13ac2324fa78022001c04f46fd8dfa14ba7c3c5af0ab93dce4dd84bd137d3c3e50e84bd14453b7e4ab84bd12a13b764a48a3b148a41a44fa4ecf9de2) (ReplayFast.packedGroup 6 0x74e02d8037093903de0ed82e31825034e03b859f0b76074c0078007001a034c01d80f721c638bc7488255162a189c310872481ef03dc0e980d300761a1c02381f284ab095421284351b39095660b8421182507ce841820d04a9034e0e9800d001e01dc2cf85bb03e60a240698de30cd612bc57a8e6b08c6157416a862900fe17fc5298ab705390b566b984291ad5034e0698d9d0852365a0f9c0770b3e16ec31681f321c60bea0f9c1d303e600e416a42fb9ae2106c6b542d580ee167c2dd862d01ee34f41038d1883e701dc2cf82d50b75074e03b859f0b76074c0f9828905ab18b416a842f1ad50b8e2178d9685ab01dc2cf85bb0c5a2fba144c289181210a460b4289886a10bc6cd41f38b3e074c0f98289086a0b5403b859f0b7611cc6b942d58b3e03dc51b8d9d1742110c1068d50851301dc70f85050b3e03dc54f8c1308862f7c5f78a371e3e11340e88255840e2f4a0f9c1db0842109460b8a3717dd076e20d84251811074e0e981db08363392069c4050842034a0edc1d300ee167c7778d970852034c77f8d7083a7074c0ed80771c3e167c2dd80f71dde3b5c6a782551e82081c0f942558a0a167c2ed8d71146e11320edc1d303b603da0f9cb43168215b469541db9dde3b5c6a782071a5607446b841d383a6108421f8cf083a710840e980771c3e14142cf85bb1ae618a422641d380ee167c23985ba83a3093c55f4185849e3c6207bc68719b5034e6cd841b1b3901de01384a901a615d42b885770d0e03dc0c281d105aa135475c864900ee05ec44d41d1830a03dc01380d30aea15dc343868303a6226c83c84cd03a1074e53f8bda830b03dc0c281d3004e034c2ba85770d0601fc0ed8a25215e13f450e89cf097e0c9c511867913d5076e26484c3143a288c7748679139e0c9c4f541d3804e12a42ba85710d0e074c225803508da3bbc6bd841b1b01074e069806d004e12a42ba85710b7215dc2af86870d06119c15181d3143a42bc51283dd1bfe1adc51541d3899211c45124185804e12a42ba85710d0e07cc07b802701a615d42b885770d0e1a0c0c289851076273c19389eb0cf2288c25f84c303a328748578a24830b15dc2ba802701a603dc0ed81d1030a273c0e783271a1e27ac20d86791bc634420e8c5750aee1a0c5e681d303a1076e109842f1a1d061634386830aee344c7c782e301ee009c0698575006e061403e8ee902da287426485011449061602c805f00b6017414490a7136227ac0f88d37083634d207bc027095215d42b885770d0e03dc0c281db03e60cc4195833712e625ec4378ee90cf2264c25f899683e7358c6aa8d5d03e6183c20d8d5f08a6355a0edc185004e15d42b885770d0e09740ed8be11aaa3b6420d8d5683b715c40c286830aee1a1c41d80f70952009c2ba855f06620cac19b89cb0cf219cc4ee84ff0d7234646bb8d6b0426121c20d81db09862fbc268870883e7358c6ae86191ab1061607b80270952034c2ba85b90aee157c3438683054a061412a82fb03e60b562368d7b085e2fd20f9c33106560b5429983c903e61ae427f86730ce212fc50043c993b62f944fd42fb8d7a13241e642d593c22f945034255830a009c25485750b7215dc343868305aa09544aa849913b60cc417d4255806e3bbc29b82550d7a037a17dc46d194a361c1618c7c85ab16e40138185099214dc06f41858d061a1c2bb85b90ae215d406984a9004e0a941fc81850546114416a8bd705f60cc41958207079200dc76b8bdc8793009c3438955139619e425f89dc85ab121425480270aea16e42bb86870d061ae435e80df079213f47b5807f00da004c16a817689fb01fc2bb86870d060b8c0b68500879337fc27f418588ce07cc35c818509aa0cc41958337079213fc339888f13960b8c7c783951faa037413088e7011613f40c986f700ea432a0f9cbd705f6084c0f941858d72061475c84ff0c9201dc0bd88bc89ff0cc419589e517ca28321fcc6830d0e15dc2b885750952009c07b855f07f20f3435c84ff0b9e37fc528867f00ea192233fc331066e22f477489e48c93114c5e845cf9c5a14f6845851b993e32d41048bba89ff1ae426a833709fe422c18a8fc702f619cc45e44ff80ea2f3c103812504fa13fc20d8c050c1e301a27fcc0f0c1e304226acd2304950fe634186870abe15dc2dc85710aea034c254802701ee0fe415282a308a2037c85782550d7237fc52842558aea15dc5f48255006e3b5c8808bdd0836081c6bf42558aee15d45f489550932276c19882551afd114611585710aee3b64229845104c1076e01981da89a3384c3d484d10a76127c6f18d9e87f3119c35e83cd00da0f7403f82a31bfe197c621850d1f2e1f0c3e286df0e82032c297808b09ee113a1e6cd79085e2f4c5fe8c1900660cc429d8e6103b503de254802701a615d42b885b90aee08dc07b83cd054a074601385750ae215dc2af86870d0607446b48d5d221e106c1038beb1ada34ec75a8de283a307440e7823909aa2f841098be317da0fe4367853a89ab13546aa8c39040e00d476b8d3489ab106c1fc87570f5214ec6b78ed918750f361528d191a2a343c30786190836345c65284531a210bee69384871a6107ce6bc8487183103de34185b90aea034c07b8cc5090e332a0e9cbe3090e2fb20d3c239178903de11b82a4804f034c50986830d0e))) (q (q (ReplayFast.packedGroup 6 0x1664305860d04fa2dda08dc4e7023500c62c685330006135427383230432083c84c8a7b0a0200c408dc581166e113a018ca8506462a64243874f14de0c5434840038a66135401c80310b023ccc1f181e9164a046c2b2800315a6083c5678ad10a0239741278adf15c22a8c2c5802d1bd5046e26a853300620f8c592858d16da14fc1078b4f16ba39745c4858b0f1e394c2068af3062a101c5c7400389aa14cc01883e3164a16342b2857f1bee1e442da800316fa185c3268b5a80071354299803900623c5c15b8b250afe1d4472987570dd2059c3d880031d7d00c62998b2509e2139c249803909aa163425f82f1171600c42068afd1da20bc426a858d09e2139c24984bf171600c42068afd00722de41078b5716ce0c542808e5d1756382c0b68bac806313543af87631bee1e4c0188ae502362de41078b5716ce140472e8bab0b162eb2178c4f109ce124c20284ed05e2110c2e68121094612d430c85cf16ba121c52345cf89aa12fc2c6840d0ec61e4c2da87611c261d7c6fb84a309e2139c24985010236173c30b8b871d562b7a30cc4d50b1a10343b1879309e210142768121096a1a7c1b8869d06ee0c5c34085a50c32083c5bb8b5b0b1619362808b748c332d345a784870e9d173617884f109ce124c2e68b0b041e2c622e6c03909aa173430c8aed00ae046c56586c10afd186601c8ed08b9b3b44579444385e213c4273849308861734243848b15e62b5c32681710c311736178844309da101427884b309ce124c01c853309aa1a4436c8ed11601110e278858d09ce124c26a840d0ec21dcc22184870e11110e5c78b4f0c760bdc22142f1897e163427884e7092613543aa85cd081a1d843b98709090e122c5c78ad70c76110c17482f120de2db42a1870a8e13128c276840509e212cc26a8a2c8b9b13b420284f109ce124c25f8755096600e426a85cd1da22c043848af28b9b13c42738493097e1d54299869082db12fc01c84d506d20ddc2c5860d1d4616fc3c887950ed605b417081e5046e17323b5c37106ee0c6c55c827b1c6d1d562c684d50b5a0c543aa840d15de39741008af91d462ae23aac4f1080a13b418a84b51d8e163426a87630f2616d43aa87970a7e121c3b5453f8a7e2e1a3cbc58d0c1a1e5c2438b891cba2d723cbc74f16311d5618a875515de183472e8af88ed7128c523475595de140457b474f82c23bda312c62504f91c362d6870c823700e416881732052046a392c4d50b6917962f28a988e1b08345aa464d8c9a2d3a13ec6a10d3a09f485e45cf97622e442e78ae88e17010c79146cf96ea0864548460f8a022ca22f2c21116ad102e56487511ca6102a299c5330aee101426a84ed038a158c367870b0a0218b481080270aa211941b483710d3a179405c869d06e20da42f2840509da13c403888a509661c345228a410e4a183c3528cf88e4b1a7476e470d8d421a7c1b8837706862c722f2c2a31ef6228c38685e500e2229a386c07110e51c2e2bb856309aa0dec1b8870b004e38c414589b500da1a743868071212e2d1c453834320211c365b486a516d51c2e2db857709aa1a8434f81c510521572367c5770ac62caa299c6cf0a66140453e45338d9e14cc54846cf8aee1014276856312be1192299ca850ad614cc54c8a850aee1a8434f84e709e207143678a9d0b3e15742498487105d1b3e2bb84d50d9d1c2624386d9894228b2367c69d153e29142b186a5152914ce54284d51e6629ac344868315022a742508dee89ab13542998b1f084a29ca2b1c59d1e7913fe273844900a6111a26ac533007213fc5628f010ac613545ca464d841e2db227fc9a700b213b400b85330d421a7c0e2856309fe2e542bb864d0ab913fe4d3853300ba2d4410784fe8ac7108c2b144ff8a66139c27884d509fe3cdc1f1901a8ac7158c59289a700b214cc27685770fd9158e4d3805909da14cc2b18b250c9b16742324563934e005c350869f038a15742bb8b628a67158c4d985328c8f189c5b141d189ce08f40e8844c8ac710dc31386cf170a07142c1862116aa3cdc78085630c8e2e922b1c2d30ac5191e27886471d6e0b442b1c20d16e514fe2808b5c8a671b3c3138a8f150a3c0479b85330ac6196454c45338c4e2a3c2998433151514ce36c853f0d9e2a140e285830c4229ec79b84851e020adc3138a8f0a661e643d4820f0c9a2a041698a988db307143678a850b06188453d81bf09a2169c54a84ed07e2139c350837d1cae2a742c380470c4e2a3c2198a8b087a14cc54887970b7e1dac31d8a991e56083c540453389a2169c54a8abf046e189c547837b06d210f421f825f152214cc75446cf8c9210c4333467f8e1a07da333c9b314e519265928627838a15dc2cb46218d421a7c1f88f86880f1284203461980863cb22e7c41d0f19165e350869f07e23b9a280c62b0a0115c61f88e568a031a8428045338d42182c3068a910a03094477044ff88462dba27ec67509651356211842d17011346350869f038a0fbc2c1855c897f15942b18b8a895f01744d344a98d763e5a236c347111911461c9819a888712842cb866687f30b4473e43dd90ee085c1088c9a879b0dcc36c43c987220a6c1f043378bca03c217dc3a30a1e38fa013c0270b3e16ea171c3c51f710b561dc86b0851315bc385425585a631720edc49908f2074c24984e31ee9) (ReplayFast.packedGroup 6 0x123e226848f089116ae2378e3e8b4b003c1dd822b05563754819818d1fbe192c010885f128d16661b9836505b9161e2cf858180ee16ea2a8c8951432288426088968a930cec78a44a987063e42184cdb90f76368c18484a88a7f0cf449143378d6e0cda29ac6b70a690ce61d983388a6b0ebc19b4533997e33ec1348c508a3b0edc1e44503871a3dfa19cc3391e390c6618c8cb089a31ed426882071a71140603d908a89ff060c34b83b10c3d07ce0f98cda89ab0ee4357448586f61212268cd330416356a25fceb32069128e1d189fc89430e841e8449d852a3ac2242c00304b511d681a8dbb1d1d11b627d838705f5110e1dc8fbc88430f14148441f89f61e2a20cc2091949102e1d68a02880f0eb44414405877a04d478e43f98cb22c8a1fbc3a107950fd674d909087e70f147f243f185560efc53a43ef883e2f0a1f3c3b71f550c665e5820919810c26090865f09710a2628684a884ab197434a400f801e20a20f4c3b71e6904961a2875c81ef14742818534802f138c1ea400f801e005c03d83ef07e203dc09285510a9216ec07b842f084a0fbc1f8812503d218b46b24125884a10dc2178d9481ef0c2442083f107de03dc09288230d7621242618254824b0c642a883f1002e0fbc26184cf10721f4474f834b1d2220641258125064e07c4406827d100500ce019828884ab095441c43198a9215441f883e708360c621f3c3ef07e215442a48bff084616ec60142558a420952184c309083610941f78423180615242a885bb08ea07a2184c1e908ea0fbc1f885510a920c245ff8319885a16ec606430987de0fc42a88549086e10bc2dd8d94860b143c1d486fc85e301ec5e541e983d20fc41f782f117fe108460042f18852106c60541e9885e07a2167c1c103861b2213ec38f08d909561f883f3170508f61c783e083d30fc41f78435084a364a0e8c309060905b602e8eac82d30e4c7cd402d8ad600b208dc11b190e1294674411b894612846464117822e31a42438c6a822f122c2448ce080fb10643758acc809b15d43bc403180660fda001c0311642000c780804d0cb23cda026c003009a160c38584e709e2125c794404d80063cdc0018f0106d20ddc170810b09a201fc026807d022e388c03f8219000613442d6820f14f5045e1b4837705c2042c03f807d1502388c2d68211169901360018f0106d20ddc170810b087a01fc24284d10b0e1354313859d0b3e168c0268a8116de2dd45bb8b7b169a0fa42df8789037e1d7c5bc85690c761d62026c37706e2167c2d18319009a13b427884b314f62a7454482ef094227ba026c5a30b3e0fd4106804d16b205a4365407d96e62a3c3868e228063000c26880310b56119c1674031822e00c403e85b30006388c78040318006160c72c803080fb00c432480031e02011c79b811708ce13b408d810b00f9046e1b483770cb20b8208bc0031e6e00c42c184f107c609f203ece5b00f900c608d80030062045c0b686270c8e08f45d1416d82da000a08bc0030062046c08b816d972e08f45af411788ce000c0e880031e02045c0e285830c4216cc0f441178006046c548823d14f900c61f3840508ce1a8400183ef0d3e160c018800309a205b412a840508ce045c54742558236030c5b28053155505b62d9800302da3c0208dc25507ce29f40018abf0b920dec1b483e704be119c08d89b300061344780804707de13b41bb84f1038a117c3028059010a02ec03c8e1d11423b4c06d411b9366046a167c5a51991095603685c908ce000c26882cf07ce191c178825487cf119c0e8800285e3167408d42cf80da172423385b304ab000c2c184e709e23cdc0e8844d2132095413ec70b1d6d07a6036816d86f60df41b8895b2131046e2338cc88007000c27f81e9023609f40b68b9484fb15dc3138a890ac60bc45cc411b83d213fc08d800309aa1a8434f84e709e207141678b81172a0f9c2b5857707f23c9413e8ad909362e6c3c6848d0ea2101c417855c880f161c2ce859f0b462e645ce8b510b7e18ec0df878687f3000c1fa902116bd0fd65b785a3041a2d42167c627164a07a60f482cf09fd0c5602d849c859f000c58f8453165507a627f81e9059e199c10c8b18859f07a418a8589023618342df856109aa0fd43c8878f1bee1e74589827d059e101c5428a99005a1e3453283f914d50b3e1678e2c880f09f46fb811b0ac213541088b4f16ae00b43c68aa9159e0fe612783f884fb1a7c13e43f582361584392431593660bc601c85e109da43ca0f4c003163d05b64d98a8e8237183c5894003800613fa08bc59d199100c672f8cc8805b00b41fa40038a66135434f800300622e14547804d0236160479990d315ba197408b816509120b4c0bc86cb16e62ea4106831516a9046e2998031170a135427384f1092607a45d240318b1a000c26a8031150a08445a78b5d0c4a14045c48b870b161e3c7298789081a2e3c18a8af2806300c42c6853300061a7c08d816d04fb160479982d321a619720b6c4d509ce13c4249816d0a0209f20b6c4f109ce124c26a816d04fb07a45b3416d8b1a000c0b68bab08162a420b6c4f109ce124c001816d0bca13540f4416d89e2139c24984d50c4a05b454c81e9890e28ca0b6c58d09aa05b47458bac82db16342cc860b0c2e183413e8bae82374264540850104221b3c5a6811b16f2)) (q (ReplayFast.packedGroup 6 0x31b45968b2f05a22f242b6803b0ef233a467d83e900a2164c417843f1dae30ac65f807b0056020c0df805b191a046c0668ef2905f2cbc596856d1b410b4602c8c5100da030421f82d0900b168c51b80c08cdb31440c282d1817a30aa02cc66d000e01640318bc9197e0b444028cae8cdb2cb43368caf105e32fc023815d179220166668f0b158a06146158b2d041a336406188051c3233ba441c6590d1d19b61688cbf07c73a9c66642d182ba08245e4415d80b2371a016c58d0416083c6578cd90072409c1f18ed119f233fc6468487081a3bdc3af815d1bee31b401682d11856093c77a431b8cda0acc18d447b88f61eaa43bc0772181034e34780d30d29217e14b8dde90931aec44d425d84ba3c0422548458cf24342420ce29068619cc2f485ef05ce1a3a41dc3870e861d146dc86e11b4605740c946e5867a1b9241cc3a7204911d61c184749063000c78145cf8006173a1f3c38f07cd0f361b583cc8b530a1c2d4482f80063c9a1f8c33d07e1192e1b6864a9053000c78648238aee4392242c36909090d762ea8b9e832f0e340cb435786ae0d7240cc3a720611b961dd86e48b5316a466947258d961c92111c38304451bf61df86fc90130f0456a480580063a82126c00304990ae61a482b890070d0c877464b86f6192a3fdc0a10feb147c7d747f3820a1b723f8c3b905211fbe0c387d79666095a3e8c22b16e11f367748abf07f11f2e1d19103164d1f261c383a30a1e11b41e880bf20051f0e1c38bf28f371f5c04787f08ef70e9435d8e3c8cfb393409b8fe708aa12e2315c3d718990cde23783368c471e540558ddc8b970d0c86b45bf8ce204dc72490a91bf116562878e428ad31434354451b8d762112280c08f032112ae5db837e8923003400a807b0922071c0e2831689233e542a9854b0b750f762a9854b038e003400a81c500f616ec18bc3dd10ee32ec1048ca6862b154c2a581c7038a32c4660820b19ee3bfc66741f7895611920e5cb3b1c0d07263328cfc834f199417e40798a4243ea037c07900de069c19183410fda1fd43ef88030f9601c43fd41a7838e003400a81c5003601f404f850903922c64327851b1986069c78d8dc70922111a0e4c00d0036027c0e38015038a422c0e4877b0fe61ebc19887ee834f061c0d341c987663e72037c06f00f2071c00681cb038a006c03e809f030e14240fb81c907660e4c36283171bc20c548458b1883ef1f2466141c9801a071c00a81c5053a0eec0e48501193d0726006801b013e071c00a81c5039e14040e3800d039200540e2801b1632193c33e8f1b19a214dc66d852d100901f60e381c5183630741038c2080df01e42a9854b038e003400a81c500de306c60e87ed041608246148bb31dde371c77f8c25184601f4613406f868218ac00a81c505d21fb415287c300de1f345da406f838a071c64d860b00de084465386290c461a246548cab195a15a42ca85bf03ee1e6c2e547c3801a006c04f87c3072e073c40447cd86861dea3e1c00d0036027c1a08509030e154c2a581c7002a156c0e581c507aa1fb414e83bb0c9a2c1c585820914e605cc3bd462b8682099414e87ec8bbf311c11c8c4e80f31f4403c41a787660e4c6f040798fda1fdc2ac854b038e071403c8c9f0c9e08e466a86290bbd01e60e381c500f20cfc15287c3034e030c3e6862d0c560f746798239194d1f360e381c5083232e23e1c00d002a01ea03cc00d002a01e43e683b307b21f0c0388a7314e237823e1c08b1be21f0a3e6c00d002a01e415281a700ea01c43e641a7838e071443b8bb50c52069a406c3d91bc11fee0e381c5001a005403c8877054a188c5e58e290d0e2f1c3fd86a51791200e0e381c906760cfc3f7829d054a1fcc1dd83a307060f2c3a18db90bf20a4c05080f31bfe1fea3fac3bd06860624006801500f21f2c0388a731bc20f6470b47ed838e32cc0e28c9d001a0054104807b17711f460068015038a071c28047c9838e07144188cb28f871f2404787ca85fb0aa417e47b5864a392a3d8c33107951e7680a81ac85c30aac19d82e08f330e8c80390188f2f149c6df90a10c751e5628790188483023c1208fea8f1f08ac04880b101111e261a481768f0f125c73d84928f0704843b9cdb91b451dae29086ac8ec318042fd855c8eb714947204755810a00f400746219b7e0d840d045c38a9a0cf4155854f0a8618822b7cefb1fb500c62b784890061169e2e185a70ab903066778c5101822f2236dc0c50db60652007c00f1b811d3e0078a388e4b003c735470d801e228233ec00f0cf90b9e00782e6827f003c09f4133801e04ca384c00f1da51bf600790f48d6b003c35a46eb801e42da372c00f1cc9051600781448db3003c6e446cf801e266a365c00f15e91b2600787f48d83003c84e46bf801e1e0a357c00f1d7919ee0078e748ccf003c7c4464d801e3b92325c00f1161192600786be8c8f003c33d463b801e2aca313c00f0dc918960078aa08ba7003c2e94621801e2c722f6c00f0bd9187e0078b14828f003c0a34619801e3802307c00f1ff118360078e028c0b003c733455d801e1572010c00f0041124631484908bcb14843ad441780be105c12b84028b9f010c78243cf864a0f3a160d04b0581173688387448b67000c58340d981aa03641b083d48b5b0e8c1c384fb201a065223ac33308e9) (ReplayFast.packedGroup 6 0x139c274837f060e0acc34885b90ab900b655f8043093100a601281b9016202dc14b80470a3e00b4744866b0aba01442c18499008600a47a640519d1209ec028807704f6186403f831680ab0b241a6405180ee12642008050805b11e40168eb6806302dc058802504f606e402384790a3e442c2598f750cf200b401882e70aba126403b84010b06014603d8316806317e481785fe805b186470440258bf2011c28f8031005a11e414680510ee200947ba4051851a19e41dd8e89051e38ac1e6836506f20dec02c404788f2147c20884fc805b02dc058803100aa186428f80510cf2011c02b802d0c3205f401c803b02ee12c4268868303b5015e34286870932371c641405180aa17e423c851f1d1212cc868802508aa015c0284059846609cc32682e70b721a4202bc37106f63cba02ac03108f2147c02a86791d1212cc20880570616016435082e71b95016602b82830a3e015433c8e8906220c2c23c84b308aa10441dd8031009a02040318ded00b212aa031c2730b72018c2ae837f176e17fa031c5b90e4a220c1cd40599bda1a4471185790ca21c941cd405788f2015433c807f0a3e12cc2088031077617e4145837304660b9c322864b0b72320a02ac5f90a3e011c02a837106f60a2a02ac51f008e00c423c805508aa01fc88584fd190640042dc85ff0ab901562fc851f008e0142029c6550cb21c9479c40518a3e095c0b7845c809b061c2838e6c808f11e43b884fd1df900c62fc8f3b06de0dc412b402d8c322814010402b8a0e18346de402981fe1aba012c7711d31001e14a822b101100060158ce3000233d42168006802f005c0db40078056338c0008cf50aca00945e48029199a00b400385b50f2237dc02a4007965e2cb40008cf5199a086466c8211197e085c657800719f2185c68140078afa094432081e70012001c16682c7040609d42a6823503a207f2016c001008e33d2012c025197e000467a8031195e085466c816d18da00b4674858d0056338c2bf87511ca610341318c8c806300942578cbe805b33340128cbf0f42127c2d7900500ba071c0158ce3000233d42b2814f04021dc47168c5105d23d0c0168c6d006200e4657821519b237d4646804f025900c602e81c71c16008409e802f85623f0a016c03703a6008406a84b6804b0094657800119ea33340158ce3136600b467440258002082c67a400180022f240178c6d004a05cc03f402580a20094657402f805e32fc0288caf0062081c66c4031809a0144657802b19c600c43ab87a909121a2467f82c30a7501460178cbf00022f240288ce90b36208c15b804d0056338c029805b191a046c25c840d0ebe1b9c7578c6d1e4a336418e82ed13dd014e00089a7179101464118f410aee07146f185a10b763de4392404d80022f240158ce3083633a402689b3195d01360008bc90056338c20d8ce9085233bc76c8c2b0b42400467c8239199a3bfc7778573006e33fc08b8c6d058600ca012ccd9005e081c65f40018056338c2178ccd005e32fc0288cd900023c941048cae800300bc65f802b19c6000467c856b18da00943a88e53041232bc0c28c2b017a3144061804d19dd00060288cd9005e32fc0158ce3041232bc6668f2500a618a40bf825118da30ac15b82d30912059467f84990f1a1d5c3748001011e21ac1a282a480a300bc028404d88aa398c674402f80ae2f2405f8caf00d602fc657805900ae2f240268c6d1d26018c3448c8d0eae33fc06686e9005d02fe666805717923a9c336406b8426336202cc05717920134636816302b633647498c8c80af013463685a3165a20a48378caf029e30ac1f18c5100ae02fc6774057a00233e411c8ccd0056338c03f8eff068615cc66c8cff057e1234019404d80b22f24026849f0f42168c08d8e9300ae407a02cc04d093e378c0e9811a809b013402c802b19c63a4c64680630eae384c3448cff085e057c24384d280c700ac6718689159233fa02cc16d179101360268059018201345e48cd90b46084c65790211999015e02b8cd880b301345e48cd91c4e015e5968b2f042632bc66680431e162b1413c82cb1ba1013601b8ed6805700ac02280631792013476b8cbe809b00ac02c8cf500c62f240358ce903de015c2cd81d3191a046c666815d009a14cc03f8173081e33643b282ed0cfd01ae0318bc9165a2cbc2b6805919e9018e015805919ea01ac6578f2519b22cb41068cbf0b9e018c3368ccc80d7016467a806d0412333465f8ea710090166015805919b201ac657821704162f240b68cbe80d7160c38540598432083c5e48059197d011e2c6806b19d100ae0158cf5165a0b445e4804719d209346578831042232fa126c02b19ea0b4410b8bc880d7163c2c48cbf19f601ac3d9404785a22f240158cf5008e086466c4047805633d42c68c6d05a22f2421b8ccd165a085c65780471e5633fc2458ef90422323465f806704990b461688caf1c1a33a40158cf50b1a0fa42b38ccd042a336421f87630f2616d41058cbf1cba33ec309858b19de10f467c443f805633d42c6803b081a3b4464643e9807600ac67a84231dde33a2168c02b19ea0b4421183e885a30b441f4c9b319d10b460158cf50b1a160c6668b37185600ec636904b095e01ec6288cbf00b606fc4498c8c805700ac666405980763b5a028c20d197d00ae02c8c510aea))))) (q (q (q (ReplayFast.packedGroup 6 0xde42d5841687d70f5c169434f85860b4c287819909f606041f683eb09c21c1c248834f09262c9c40b86730caa19440b94493833206041f583ed05a613ec28784e10e0e0b0c41b84931b46048403c449386f20b0a248c19903020b4c28784fb07d60fb427086fb058603746d290a51016042c3e784c506f10d3e1698eb7104e11e426188368587211c0e5c2d307ba12441e6834b069e124c37d819905a613ec0c980dd0586072c3f542c3879a12440cc82d309f60bbc0c08ab702ee20dc09a82c3102d072e24986fb03320b4c27d819301ba0f341f683eb1fe21bfc0e5434f89220f341a5819905a60fb41f582ef0a1a3fc43df834f07161a9c405865f11050f363e783cd05a51246169850d05de066427d83ed07d63fc43bf852f09220b4c177819907da0fac7f88745070e37f2248c46b10350bbe248884705a612ac41682ef03320fb41f58ff10d6e124c42186ff0df612bc1a58feb0ff214746f287eb0f2a2002257c4930df606640c083eb07da0b4c27d86970a1a1d9c3e78ff310160e3c1a3865904fa20041d78f930ff20e34113819315fe0d7a255c2d309561adc42182ef0332124c37d9091101609f44008347071e0fb41f58ff10dfe42fc38787ea89571244423449383320b4c27d818107da0fac34b850d09c10bbe177882089230bbc1bc82ef05a6208426284bd0f9e20b421fc34b077214943ad815d10ee1ac221ec1c70d1a16e430a805685df0b4c21e83a3073e0bbc3f59053102d10f616986bd0d7610f4169843f105a12f441b443f85a61aec42382d30d761af421f8199070e210c41b87cf0466205c195848d10160aa4740865f0f6a1fac53690c7100112361a483f91dd219642c1868f019a17a41ae8abe887f10f416984c5106d10f642384179f9e210a207c6750cd6015a206c47922210e6e33c833886d304dc03c42d187f60ff410582e702b63d846fc42838a0a0b420ccc47106d220fa06ac1990736086406a8065050510063a980de8377148c03581ba86d30da43ee43e988260f8a1b4c36907b90f8e049809900410f7641684c9104d0f5e261882686d30da43e783cd899e209a1b4c187033e0da441384c304ae20da01ac08502ea30c401a80208737148c23c8507030e36fc1b884f4801f02bc0074379906e1fc44104337826e040c3c440fb8902050407d8eda862f17bc2f24315876e053a08dc3c1023606ca188c343060f0a9438942e785ce1eaa177c6bb108d0b9e23e812c84f7089c13d42d388e220fa043c3e7010d0b467368479031a062c166813b08263dd2166c06300420ff424a42cb894a2ab2164c3c5029d0b1e07a813285871a5c1f683eb0a223d5c28c42bf870e0ccc7608aae851f049c111428d8b9218ba145c2ab12f10a0e2918f7484ff0aac19e88cd00de3c7201fc22b06c60ac412d885f007e008213dc3a71f4103663798190801f149c284812d01b20dc41b481b7001e0f5206cc18701b213d213cc3a50b5509de1c2877a84eb03bc4e9427385de42ac3528cbc84c71adc126c46f1be508e611c824d109e03a444f424d81c20394477423991b6220407189d0846b167c03b8efe801b00343cb4233801a210210cc00d0ea9085e00685a6841700343b04203801a170a100c00d0b49003e006800e83b700342cb41d3801a1c920e8c00d0e19071e00682e6838b00342b8413f801a04fa099c00d02650616006870882ff003437e4173801a1ad20b7c00d0dd505b600686e4828b00340a24165801a1b620b1c00d0d9d057e00686ca82bb0034364415b801a1b020a7c00d0d7d051e00686ae825b003433d411b801a199a08bc00d0c9103fe006864681ab003431d40cd801a189a060c00d0c4902fe00685d280fb00342f6406f801a187a035c00d028d018e006861880b300343074057801a1572010c00d004101560cd819d06c2014e27181b6801b00343f6404d87061f2a021c36f09de1aca018c1cf21a900ae6588cf704163302014c2071aa5007e6c58d470416348200ec3af066d006e2fa8cd6802b1eec6dc8515005606b2006c3dd002a0a6c14c85590aa6152c0e3800d0ab6006c014801d00de00c404f801f00861e6c85687d480872a9402183d700f9007e03781c70fbe1f843e9801f0fc500c61ee80150052156c2a585590532154c00e839300621ffc05587e88063071c0e28c49188e00c4103862a805300541db8189038e00340148393211e378427685b3161606dc1048ed114e500a600a83dd05320a6c006801b013e01bc0e387ff0fee1f6c40a801f811e07c460e4015892220f4026801500520c5467840159bfe0f743ff85590aa6152c00a801f0ab622247e78fd90fd200740ab8835102a02ac0958c4480a30e54454404d88d62092021caa7101a01f2018cabb157a3782015cf8b155900a628d881e804b147c7d7802504f602dc014802b001a01ec5858a73041216ca015c00d038a01ec12b8b05161208245384029804a09fc13b80b7016209ec14b8299008e11e401486510cb20b9c02986a10bfe0134314839b062e01fc03d86191006002c01d8495056a13a41bf40298062009413f8277016e02c413d82970532011c01486a10a8a17fc314868b0d2a19e47fe802b0932105c55f83168057186402a4029816202dc015802504fe09dc14b8299008e11e428f80290cf23a240a180211b9a011408984930736) (q (ReplayFast.packedGroup 6 0x15e427bc4f7012a00822bfc513047115f6235846f148115e604d86010ce2147c88584b3041615d41ff90668a27132426788ac8643143c28942478d3a091c1e182a2850f0a1c190428b867a0a2a2bbc4e51e250c8615583208aeb17742ea805689ef13dc01042dd85ca1a1416e45718006421a12cc36d03be408c15182588ac313244da4549825a120422c8fe28a87104433a84b88a83150c32e453b88f2071c20784fd87f643b227bc605011113be34985730b7513b623f8644879f04f42a4426587060f3a04bc13b04c90246048809689d3147c7f18e870965134e2358cf0892722b420fc4c911490fb6297840d0ef90f3650e82f78992284a17ac1f120110b6623c850512990af620984b884e317dc719426582620082131c9630d6e258211fc13101ea05da114c60506fd087645e86b7117104ce7f2836b1fce04dc0578133058e3f0a0fec50f0dae1e520ebc795015639da0eac33301c20b620c2c71907060e8411382bd220d025e04b802082af07540eb84ec825f0cf478a4017825e03d400b408d88e2013e0ab854114aa013c046818521b2157452d8697132e240c7f586f11b7236a41c68181137e089c1d7879506be255c86d8a0105520f9c4ee4185809e15041c9808d0aa6013c2a0808d14aa055c4cb89bf21b2296c34b83af01a6255c0c180ab0f2a1bfc38187af0a1237c439389dd0d8a441c07a82a907c6061450040d3876e3ef2046ca5502ae023452d850d04c6013c2a0815714aa023452d81fd0f5e124a046ca5514b2013c0ab85411bfe11bc4cb89bf011a107c069408d814202ac3d68956809f29540ab89970a82288c1f6827114b61aec1d289fd0e8a1b847f58903079a295435d83a513fa1d0c6dc906312ae03cc050850d0f761aa42f0847308c23ebc0518da3009e048413287450dc23fac4818f970b221d2438a87190c160e1441981d9011a28020ecc3bb0686005418d82b1142e416a046ca930252198417a82f70452179c3cf84fd09d202340ec823f0ac208721e6c355079909c613883c3206d09c60ab8997137e089c1d0888912ae02ac3ca87031b721c9c3a1827115361784714832b14010fb60ab899714460e1452a854114b211bc35e83ed14b614341d2827706b6098c4fe84f709f226fc3a18a47037236e408289571b4604845118157132e0e944fe87490dbe1504269808b21f2032a269c157132e288c0dc8957074a27f43a181a306c20d941528e0e87db29545118a59132e14ec35e83a113fa1d0c3a28db90dc21e547f5895706aa240a119c3911269055e2388156832b0e2c0ca415782ae08cc14d8f6f0a8108ce0ab8a55144608cc2f9895707da296c35d84d30856240a1f6cdff0467295451181570a8226fc1d083ed12ae0f343ca86ff1b721b843a18daf12060e1c6d283cb01ba13bc4ee9091064a291c1198a0089df1a741b4832b14020efc48c82ab1c5238e427785ef0e9d15b61c187b087db29546d7890309f60e1c2b683ed14b515b6444815782ae0e447aa8a5514b211bc4df856d12ae143c05583ad14ce01d451d456d8a8215140abca5514b211bc51186bd02ae15b46d7890309f60e1c3bd8fa514b5055e52a8a5914461af423781570adb255c2368daf1205055e52c8a230d7a11bc4df83a11b5e240c27d853514b60f1434e87c301ba149c0c4815713ba03a4523833f08f6057632a815c82af288c4df854104fe0d24500907105463fea069c4431205016e02d8156804f1a3c06980270d2915ae08481768acf046c27580f5194515961cc8806867f1264168c69d0a521eac23e847b078a0b420c2c3b3067e04e41ab40db81221394099818501b5157614c8f6e8ab70e4c2a945598722154e1a5888c8a371a7475d8525090613d2092c295024913b6276851a8a9b07fc2a785430cba3d2a1aac527057614240078c6306aa188213fc39503120aac09a83bd1fd241440e8827e89ab07c413788190bc2197c26a454b9d363faa2a2c34b1f81150623883dc8a7737fc4df41998d3e3892073c19901cd14ce0cc86c6800b0664002451b8332150227ec1990eb113b60cc86cc89d3066436144e7845a04fa270c07314cd072e1c881ca801b0e6400644d3852e1f42268c3a1044e2bec54d43ed87da1dea257c2a906a112ae19787fc82c7428c0b1449393ba0e4c4cb80d70da908f614d823c89230cb47644485958e2cf2215c7c90b590f364ac8957144626fc52d86bb0f320f341c383851206204c4cb43dd87ba2952158c7bb155a197c6dc8e0702420c740fc892305620f8a131c90314b2296c1318996882f0ee47d543ed88d628ea1f5c0ab075a01c453343dd9166133c51d43d78726222a1e6c957137e415c52c41fd8d6e2962033cfb703fa019c215403f817e00fa029d09f1b9e3ec408184e501220614029836b01b604ca1bcc52506f10c3e1878e4286f31ac4334815c86d30d24821435b874a36cc5604355812606121a7c3a11c7d0ce674085f50cd220ac05f81d30b7218ba17ac3b10d2e060c6dc87bb05ea1cda016c1e51e7200b2177c22b077637546db8d61090a07ec05f42d3852a0d1c3ae42c38dfe1efc5568e070cbe048419c41cb8536222a0ccc1cb108e0f341618199078a0b4c41684bd0b7e20da161c19906d20b4c1eb883683331fac0cc83dd05a506661a7835b06aa0fac41b82c305a6143c177819909f6) (ReplayFast.packedGroup 6 0xe61348489137500a6122824f13663cdc01c90670112025c7f1401f803e00a410782151a15098610886930cf21a8c03f9088842300ec1a086a300760d2c14d87f100fe084409d821d00e229cc538825684730dec5264029805234ba0a0c03b076e0e441ef803b06821a8c01d87f11b5e0a6c55b834703d211e429183b7036e050434485050f0d07a603f853502322f2c637807504710506291803b076e06dc0a081e9025a2adc0c4829b0fe20e44108809b04c1084603f82110a6b12cc10e4211998233dc1088bca800f2a3400344c78d46320a222c4cb1461100e264894880bf147c1418ef108be39c42aa805f0806085c222807a8967132c220c4cf146509563de8254886f133c4da441990ea1324439437b8d6e2942130c257008e1a7c1bd80030aea098215ec561137509ce65c84191781096634786930ae60962030ce6f00c20af212cc51f0d2612cc20885ba829707e40a5876c848f0e2c476403b84b200ec139850d142611ac03a824708e600944d88437080e250221bc1891642095a218c3eb1361109e2678a1284e700ec1398a2a881f10dc2168c0080770964139803b0d7611cc4098a45121a11ac03a84fb084e418c2078f79051614ec17f85b903be33b2213c9630a1e101c6638297138d103e4f28331102624341c39063138e0e8415f83cb117a1d1421381370dc217ac2408430863f1104528409586620e8c04a42739f9e09620a2c1450d7a131a12cc03b04b2051434e829106de095c139425980761af435d8a611c8a10847e68291141625844e2836f073a1e5412c8db913c61d0c1c190f684e70a4412387e4828b05145154247899228720a2c6b7145102567598794807704ec18f8095048e36bc0dc8b33166237547e6803b1286147c7bc89e91c2a22441a48cdb0b1a14bc3be80270cae05141ae840f00ae000434984110b4609cc7628930848f091c18fc03b012a0c7c1a48890848f00ec04a8daf048e16344f48a2b145214d44d842479ef20a442f2836f048d1636237858988d628422bfc795136115e61ca8dd6828f162c0a3454189ca111a12cc51f1ef219c43b586b1048f0db41b583951056082c2ba81df04b2091c6da453b8a3e074c277c15f08220bc218fc4fd1ef213bc18f44fd8cae2c5a277c67503a50c7e34786930cae16dc0e943198cb613f2172c479096601a474440d980fe0c6201dc13b007602547bc80d90bb20a5c03e835d00ae16dc31940d9807614ec06c84ee84f30e941cf893881b310ac7e6895109f610ac1c380d90a1a09e44b040d98992252a01dc53b09de10ac1c3809516a6036401d84a1124e0e9418f403b96a61d1437085db012a13bc239803a81b33de41c383950ce20a443b5831706d60db41ce85e900ae077c32b9023209e0b94045832301ba036229dca090be6282404a828b084241ec18fc09509de0e1c2ed8473201a00ee27d83951912369404580dd089a112c79b8b1b1b4e0b9401d831e89ef11ac47b44ef9b5e13a647b84c911fd134e47c84c9120112de2f08e72895b11e47fb448b89f623b2240c21f08b719d429d445787fa111604d844a88632794528909112190bc6239845c812b025428f82f108f214142ed84730fb2111c5998b3108890bc604a8daf05e211cc678846b0862284a178c09508e636bc4f485f31f9e0bc421385e108ae28ac509846b01e20ebc26489ac88af36bc4f484570a1a0e9407886a908d61f1c6e9874d07a1109e23985db0a3e118c1ae862f016a16e4207842685e3046467882f118dd115e2698a4488831324522443b870e1dea218c949085623da213c5db026e2b6c2bb81ab01361f62211c46b1465097604d825c883b36e43dd82f381e60bcc7d943ef928a132c42d42f188d608e2140c8bd046b133c5224095812a04ee5998b3104ad04c6098813b012e181487e417182e208d420e83ee846b339c2188bbe82e3337466f84271779025604a857902b2147c6d7854302e2442c25c84b50aea12046478ceb046a047463781770d0a1a1c6808cf70916108c2c68ef6846b026c2c1906682e302542bc851f1b5e104c5998171046a162c14084410b250a06616828118a6115467880c305e10a0605e82f0846b047427b904b02e906ae09684f682e3150c04d81710cf219ac2ba81ab0b0630b4629844b017a333c5e58235007241bc01541ab8aea026c22a845b08960d741ff805682e3026c28f8577096e162423f83ff0aea015c226845306b902566d78579026e04c40b88097012a30b409d84f7014204f42778ceb02420a0433881aa850336bc09b8097012a30b4098813b09ee0284675813d02420a040d5c1ab20962f2a140c51f0966139488586ad08ae15fa0b8c579026e026c61684ef19d62ccc598851f02e219c425684f50076339420d8a4509d225220b8cdaf0af204dc04d8c2d09de33ac28f910b027604c409e81210b1e0a0405081ab179605c421d8541004d06ae4f48425018629140d5850d1266230471d893a8503119462980bd179605c4140843a89df04ec09884b1082213bc27b84550b2715f467844ef813630b421d8bcb017a030c629845519e110ee0b884ef004d00ee21d803b1d2a33c22c7c09b185a147c7e686ad14a6115c74e8c528b17062c52b45898aee12dc227847f0ae9160e01d804502e915fe22e8a83041515e66d781190afe31ba22bc45308ae))) (q (q (ReplayFast.packedGroup 6 0x3fac429898f0925164e28682b3070a21ba21bc6591b990efe037814b041b182c1e386bd1c6901be1df88b900de1aec44488bc80df0624442887b0742222445e820d05162cf4563865910a601bc27d8dab10dd083644784370a3208343e34437811a093c4378b33114a095c23588ad09f209da1dfc4370b3614ac14583be84d709ac0508fd0886f10dc10a445f8d7607fa21bc4370b261aec2cb83a1098a117a2c7c46b1489117e35d83c7011a093c7bc85230842106c5068385065a0f2c3a286e11fd6243407d8243042f11cc096858f1fba117c2eb82168b37133c4eb4597911227922c9c4c50312023429184cf099628cc23c8b330f550d4e1cb83528b1f1424291812d0fb20fa422f44bf874612fa12ad05304a90b3628282cc8b1b34647a48ef51e8e35d470d8bee8b03022c8704579855207c4593812b1e2115ce1a1817889630eec491440f8ae6103c2584573885210cc21a8c028ae3028409f85bc8a671cf42994563868641fa2b0c12b20d62c9a2afc0a11e7d06163709073032213640c245558e5239e20f5c72103d50d4615486970dc61ce4352873306a114ee1de907e89e70e1c27941c38662330a0d8c6ff036107060e081c30e6d07de29181f682e719cc0b944458a2a060c34b844515690bbe1ca82ee8a6b20e43a183a120ed0cae195888e83930aa40e444f3a1220cc476044ed8cca1ed2273c3a1064a0aa42e68488898f1a8c81644b19b3210bc60a417f82fe22f2117c863117a22cc0bfd069111d03fe2dc805680a30cf4155818901fe0144117904f0ca605fa24ac33307060f2a244c38507ed121e109823a84d3131452c423d898a288a037c39503120ef419e82ab1f1a3f2416f9051209e09a4037823c877f13141ee428792c23d644e240ff8312014419e80ff1f1d08b62fb8e2920c10776593897481ff1a741ca8811045a0efc155818920a2077c0ee80ff027e37e414385bc88f70e144cf423d89ce2bc2101c01d145100361de800c829713141274143876e08f2097c4c50119043633c83bb030e0e5c19e820305563de4097814b1bb2015c0a1816d119a043401082df046308c4134447787460e1424844659be6119c370822888a7108412a441b8836267a222c4770ed110b6424889c88371aec4c2441994161adc50644179c0a267a13cc4cf004a28ca01fc003007d059e4a086bb12c505861c3816704f23a3c37881610ee5059e6d2838704f2059c7474409921a1adc48441eb874e07c40f543e58b1600821efc9c70d6e27121bfc1810df23f6a1bdc4cf11ed04561d7869702290dc60e7823a86bb13f40af435b886e21ea186c07320f90c2e286896286132194267894a805f0524017815a85db084420c42d78a5622ac267844485a3147c76242c783164422159c6b906b50a0e08082c684f313ec41d414182821a8a134c2d70ae109860c482d084b31a7c23d41278756049a12ac14507c9091e1c1824684a30e8c13c424f803e0232125c38f082d080e1dd8202848b0e8c3ce41a78a1a0c22093c127034d09061c6824084030e5410042298f7e1bfc7d980f30bc202847784215899e2902108c4cb1375083e2978785041b1d34534420990c6133c4a440058dd200120ffc889138d038e07187c283f30e844fe41f780d606da0f4c39f074226a2044cdbf06da02220ddcf790cae015a01fc22b007d02067db80808107020c641414d8b961a8a0a0ce2d061a0c2c25c40818a6242e404041318c8608a2061c50507f6125205ec1ff1f0a168c318403f83f200fc587837e807f0acc0fd803e8107053472840818a622a1c0dd404989f6236201dc51f050500be0a1802e803f00ec7bb803b003e020401d80490722007c04185b90b6e1a1c34481d309da0dac1f0408380760d2c03f8391003e222c26340498076007c024808080c3359c2178be6809300ec1a583470722007c6d787f107c20dbc1b8825703d1009e652802717ea08246a14027842622d200fc03b0536007c024802708f2030c12c40338c7a00cc2438c5f017a3102019cc3d017a316a013c0270282007c024851f00760a6c3f8823701861a3c12c80830ae6139427884f308fe158c2dd865d0a8610442d182b703ee294c84680611c3e419c12881bd00ea04c42648bcf040e00cc5ec41bd8a561714520413180ea092a061c6750b01020e34785730b7610442ce909280bf08346a880c31869009e0a0801f009200ec14d80270ae61a0c2dd8259082216742d184e51fae018484681f304a240e2024c51f00760a6c6d787f1068e0d2c024821d03d201fc03884790a0a29cc53884f4809300ec14d8daf0fe204ec0f440398c9e00a6014820f210100a665382071975007e10886930cea1a5428f8261003e071c3508282803f098401d82110d2619e435186750f7a050414d87f10aea42248468029003e00e402f8ef10d42182201cc03b0f7a1a4c33a8575005219e4351851f05361fc41c8849f0a56091401c84651ce2182412a822f0af2387c03d81310092020c64d820f1a523244692841b05da17144f94083842a081c6a68d49083610247468acc807319e43518675093e104c2298ed9096201ec6e3835d006e015c2af8083007231c46848d07085a37ba01cc20f18e6315469680391a49020e0de8215040e30cc62b8d49192a31dc04187a6848b1ef434986750aea00a433c86a30c9d) (ReplayFast.packedGroup 6 0x2840e686db00da14f2041c00301a6010402989ce800701040298003110a14ac26283dd0fe2273a015c9e30d6e2792001c04100a6273c0018027110a133c64589d9003a2752013c52707261dd400790de8007014c02089cf0a3a014c02089cf004e0d04001806708e6078c03f852d04e5000e0298041139e009c1a083b70312019c04180030055020e7a480d8804f010423981e3001201fc013805188d6275a004c5271c5a16a41784003839a07940f3858d0012002c2a383d9056a000c79881e68083020c02082c900a1020e020805105c60144020805301060a8453c907114f232cc0f889ea81072224020406f88de1e2a02fc65704150146020824b008214a41e282532142017c00f839500a2054c15680d1134a0de40ef82dc80bf0f1429490a111120a844d28379040a01dc04140418082067c020805300be28ac037801f011a03ec27d801d020f130c508406f828a03ec28684fb003a260c2c48df280bf014c515804100a603ec0f981d300de0234832841b044e3fac04786f70e3a08ec0e68ee900bd01be1a48a97026e3de42a19065083613f402b82271fd6023c0af86f700de1c742e4823b0b8e07341b68599020e056a0f9c053008203ec0f981d3803e02340e9805e83e7014c4c283af0a1a3fac25b82271be63b3412040fb81f6067e1db8fb881f723b419b808d072e067c02fc4bd143901061f380530082017c21680530082017c47680fb158e02342608a1c81f7090c07d814480bf017c44d805f11da090c0f980fb025d07ce02f81f311da14ac26283dd131e1f0400e84cb143507ce02f8a2a81f73de407d81638a46085a02fc05f03e6214a02fc3b702c60a34097828b03120c343eb847300be132c471430d89961f5c4f4801d11f90a361db8163121907ce1db8162828711bc484404180a607cc186828d028608dc03785c907ce226c293818f031214ac26283dd0082224219ec46b1425050e19e814310910cf6239852b098a093c1ee841b05160edc1a3897b131611ac04084aa851b0874202824f082e0cf41464405898a087219ec46b03790c3645e852b098a093c1ee830d1fd6023c37b86df067a2854039846b01950cf614583b7068e020403f8fef08d642144fb404188e6095c1758f0921ba01047ff430d88360a2c1db834712fa263403f808106190a367f586f70dbe023c0658073037907ce0f9828d067a023426288bc867b023426284fb05ff007445c428d83121f5c57584fb003a0b5a0f9c05303e60a3404684c51136050e0a1886e851b2cf40c4852708e60bac7ee82f1016a1dbc146806e83e7014c0f981890fae2baa0f9c01f08e60cf4202405f9ef20a2c00f8891068e13f403f82ff02be3bc40f881f317be351c783805e880b21bc4c5807308d601fc60b433d83122ccc12b850d08e60a2c448834705fe0cf44fa836988d637ca19ec07f1ef2007c0c784fd03e207cc047815f1de23c1c61a42af872a0aba175c5f104b2057c02c83fb21b909fe35d89c6841b1af445c41eb86460cf42448a0d03d61d0a08bc4fb0d760e946d5406f844e0902029c06f022e014c106824f1346142c1d0833f041f36bc470420d822e01bc02989a3078e39fc35e84a10e8a1b844b98feb06aa2382029c20d049e007c1ca827f00a60bac13f850b041e23644d48255873e0cfa107c189041e27a40858254841f142c1d0833f04fe239c23786bd041d0cfe35e84fb070e16aa175c50b20f60abc4f486bd08de16ac29783870efa243474b88d882230fcc08842558cb20cfa0ffc90d1fd6267a08bc06f04aa268c0ff805305d6045c4e242eb91b2271c1c384fb0ef611ac4da41ff938a117c4b581ff074a27f43a286e11fd61ebc46c425584aa093c175836887f31aec4f243698986275a157c3490cb20ae47b686950d1e0abc82342eb80de095417586bb06d22984164c3c505920de21b4c6bb072a093c00f811709a60d4e1a4865905723db43478695055e16dc34042eb80de0954029824f05d6045c25e83531499045e08b82c986d2041c16442eb85d60efe2618a4085d70bac195c4c314890bae1a481d3097a23fc1c384a10e861eec14485190cbe10144fd41d388e6149c1a4818902163ba47c086590a0a1ddc24b82592086000c0d582e70f7210540e9425584aa278c17586bb0b2d0bae175835500dd0bae1e38e7f09421d1437088e11fd625ca12ac3a100de0f1c2958349065622241508ccf04aa391c8388a0b133a17841c282270f5a2c445868cc319660284175435384c20fe2195c06f078e0cac0a28e3486570f1c195847b06a60efc20d44d3897a29421dfc2270f5e24340478feb0dee1b7c38e823b039a3ba452883bf07a712f404643bf88e60d247bc8a4509fa11ac0af8d051de10d4e19587af06a6023448684fb1b5a130c4c6435385b227a42698dad133d0cae195808d0d760d243d789df09421d0c3dd85190512197c202897b0692101425087450dc21ebc7f588e686571aec28683a1026e0cdc4ef84a10e861eec35482890bc2197c742857709e23de409b83490312150c7e8805903a2152476587d88223142c046406f80de0efc43d888506a6093c237850b0d7a044400e852f117a1e14028874d06560f4a088c4fb09f2214c08888ac86a7164c45e83c50d3a11bc35e852b0b3a0f74285886f1be60d4c429459d90de1af40fc87450dc2)) (q (ReplayFast.packedGroup 6 0x221c0298898845f10ac429417f90c2216442b82551095038e262824f0085011e1cd822e8087010c16480e3008e010c249410d89f222b2021c0e3056e0cdc08684c50996133c13e817f158e010c208417f84fa05842fb85e5011905861f78a1c82271bfc37081fe8087196428283c30bee3ed43a980431c7213ac3378059167e03342dc83fb0936113c2c281130462027a086c2b7066e1314265817f02c22b1c11e850f0746264c5238385021a12444fd416182fe133c26584c501c608f40b088ef008e23c211ec4cf073625220bfc42701c60adc13e83368277231c7ed891e81c70adc19b813b02fe038c1cb82b71f5a0cda09dc0e3158e2cf415b83370276038c563823d04863f34134423d847a1214071423d81c60ad4563813b04860adc19b810d0a1e08f45148a0b08ee267211ecfcd04790ad615a82c305930c6404642c3856a038c09d8243056e0cdc3f8898f04d314241ba88ad117a13e413442b5825e038c09d8243056e0cdc3f8898f021a0b5c11ec23d09f2110211ec509047a28341ad8269876203c419085e10142147c7e98f5f16660f9211ec12303cf11bc182413b8736218c071839b158e117a071c2b7066e038c09d817f9bfe051209dc38f1f59038e09d80e3117104ee071817f0736218c44d885308de11b2071c13b01c605fc0f388ed120610b446841e782fe058411e413b81c60e6c23d40e381c6143c09d81e70592277c0b083a30922128c48688e70e861e0c1f841e782fe22440f38a2a8277038c287817f056e0cdc1d8813b11da23444ef84910946239c3a183bb055614fa09dc0e302fe058409d889081c70adc19b80e31f9a112a071c17f073625041d280e3027625420bfc17f117205fc134817f049629841cd817f12c20ec42878909133a0b7c37f86e10a060f3415a8a4c82ff0e6c125843707da218c45e824b1166214c0bf83d905850fb612584370736218c45e83950a1e2294264846907da22b221bc12f086e133c4c5443788a208d4259843701ba103437883cd06f511461cd845108f713144ab44518736112c48e850d08a1117e265895088a30e6c146843701ba11bc13f852f0efe23143708e2088970e6c4b1442da06a36ec25144158fae02320a3c51f028d104650986bb1489101648686bb11d90fbe35d8a5087cf212445e416d9bb205b21eed0950b610f663708feb10dd0f361c684fb03250e6e15b81b9066d0e5627d885286eb11bc45c436f94a241a44fd435d8d3a149427a435b88de282a1a3c00310c50cde0fc832f898a0c6626188a4862f3f64505420d841a226a186c4c510c509ce4b086bd128107e602f808c82a713244c5405f84e607e402f805b00060c340a9801f0a1e1ebc3f89019082e1bfc3708feb08110c36186827300be000c0a9c7af003e0d140a9430d80b607e413987af03be27a4172c1e503fa11ac520427384e607e216fc1ad1c8604841cd8a0a84e7017c02d827300b6000c02382de85b711cc28f82da85bf143c80c87030e4e1bfc37080ab075a3de428982de85c712cc45642df803e2294239851f1466262c2818e7911ee178428482db85e215ec20882ad80b21f62139c7f1075a143c139821d01560b8a139c01f071e09cc23c85050fae0dd41a3865905b60b7a139c7f104e613e4156823285c706f423584e0855b415c528427383ca0b5a0fcc05f00b6000c156801f068a1ebc0fc815389fa0b647bc851f08e6054c0af8a5321ce0bc470f841100b2112a0fcc7af05b209cc3f881f8855b017c02d800305590ae631a86370b6e016215ac0dd086d0ab61a3838f10c63d9c49b832f098d07e64b0801d12c507ae531904480bf0234156805f00b607e415a8f7905c61aec7e78047121a093c528838708360ae4050904d0bc2057c0f584fc85730eb428781af0dfe1c0c37087271efe22f42e582b914190b8e1e680478a3e3de423c8505008e0c6402c805702be1e0215cc2271f410ad64c782b50d763f3c18f42b5931e0f320fcc05f00b60ab415c82b5049e147c7e7831f083a1d0c0fc82dd931613244c942c990de058446842b980be0f3415ac4731ef21f5c023801f05690ab602f8003055a255c7e78166855b000c4ab805f1ef20ab412784730fae011c15ac0591e410ab6001829188062542146c3ef0992133c42e428b922e132448a427f89f62312139c4fb09f2230a02fc24104e629647bc81450d3a0a442f2836f04ae017c16b42738d7a288c7bc86bd028a1a7414885e506de095c50e84cb1136017e1a4805f101d0906102808c846713e45264217811e2472102c01f1c69038e43180e3118907ce27c895083cf19c434e851f1ef2196423c804704ae1ddc17283190aae015a0f2c46f03f9077e599803a83a711bc4a7419f870a1e6202dc05b1345054e23983491ef20d74778410b871e0d240818fbd08a20dac4b4405388de014a07dcfd9135103661a48317101e17942f481ba80b70d6c1a4800301b20e5400f80fb0216196415c82e1055a05dc02d8dc481f7036400f8f7281b30d6c1a482bd1dd219646e28f410d29034627d84f911a5020e13f89b080a704ac182404189f226ea001c00300820f9c4d140418006014c4d840038106000c02080530466273a037c4fb00dd020e001808300a601044e783b7069642fc4b988e106c60e041138feb011e13ec83f86f700ce149c38e8dbf0476) (ReplayFast.packedGroup 6 0x3cc37f86e102ba273a109c13d1452064c09e8053014201bc4c241bb811e25fa0c9c8ed027b04f42158085123a04f427d819315c61d120c9c13d00a602841c384fb011e3f6c4fe856f0db61bdc1ac871d090d04f602980a100ba067428783a3035e36e43a184a309522322029c053130a021402981930036250c239813d09f625047ed8df30de21b842358db90f7608c404681ef1455064e09e84fb00a6021402e8213122625bc4c1850f071611bc0f2852f12ca1df43bf8db90dc2064c84880dd12fe2ccc01d81bb1726021448981bb130e381c1a18b3a842704f402982130a1e0934514421380a6084a09ec8ed00a7014c215808500ba04f400d823d123e10ac1c384fb0ef611ac48a423d885613ec2b78117066224ba09ec42b010a04f448d80ad123e1a7411e850b011a00ec145423d8856246c056891f08de0e1c27d833f069e0e7c4878b93122104f621584fb011e3f6c6d5856f0dee0e7c19186df12c20934237850b01960234036817b027a24da029c05d033a091400d823d119e2324237838300a60bea11ec50f070a128c3cc87431b72094427c869d11fe236401d823c84a3143c1c287990a4a006c1d182fb0b56119c46b860708c509164688245033a128c3a18db90f76368c486841d0512147c128424591a2067413484f909461d0c6dc8da30f76243447f8245051109a61c283a30a1e0bec2d5846b11e90946252808c848b1294206808c83530aa40d48b26848701744eb422f8986284a116c0851239086649484c31255084e042894083df0b2c7034047864a011a0f0c3a1124906ce02e88e0833b0214462415da1222872042c08500f601560c4852904b20f140ae83c500aa053a0bac13520d901ee03d808503121052099c5050312148c09b8479096a3a2424086a11d4901ee1aa807a822311ac4c5407b80f6130c4c5407b8a16044403d8df3011e119c02e834b185a336c3db81e31796084c658407b822201ec1db834b1ede0a6485f800306c6158c03388e705ea2362088c111026613dc08b833c8267163c088411ba0c6000a088c50b1be602ce26188f6815b11bc27d843a80f706e42a28e34801706dc0d984eb016602b403182cd02ea002c03d40f9823603e40bb405582120ff424c40359fce04dc099800b020200d402a409f9b8604d41a1809f09c60404765819c810b0d54042409f9b8604d42b3408583de04440f7822d037202144b3901d20e225dc0f88cc0810b07bc116822f078a14a4121808f049a09141a581b71b7e30b4042809f04320782122c8891435090e11688fe845f07bc1f981b900060e0c11681ef011a142c11788cb12ce13ec1d085ab11122642117c50b045e13ec1268dad111226e2117c0030706234c1d0888911fa27a42d5422d87a60fcc0f7c22d03de13ec1228ab7037208bc286824312fe37cc2358a0e8487143427d8242845f08bc50f424583de08b4122808d21b6264c2868feb1be61bc423587bb0a3227b2122ca49132a142c6f9846b1469090e1d281171c7611ac4c4422f932a36b44de41ef845a232c48081ef156e23a4477846b13d209da0f7c22d1202143402e88dd11f607bc47483b70372234c29390db036e238c09082a90cca07c418141ef845a23ec480850d1196017446e83a503d627f44718743026a0d0c3dd8721051215a432f85e1063a07bc80588d31582089c13588fc845b08b425e84c9011a2adc509422d845e06e400180e9045a0e943e1422d800642443708745070e12844e341eb8a3236c413241d3837215120c5c1b9000505e60c5847d06b905b6515906913d5017615b805d03f2010c24f87cd2089042e2a58b8c80fb288c09589ea80bb010c3e681b900fa3b7c085804300ba08b2085c10b037201f4021822d03e605b448e8245011a142c0bc84bd03a614ba0bcc7850e9a27f40b2c39f126d042e0dc807d008608b4085894080fb08b4021816d00fa02346ff825080bb3de41a48a970206017203ec043045a040c0b28a9706923de402ec3970486142477681a306d60dcc04983e3012e1f9c0bc805d052613f403e4165845a05940f5804284a312f41b7416d82060e5c0c382ab077605b4170416582ca0f1c021822d02062a5c1a4839704a10596021822d020609a422181651e1d09a6021822d20aa0d242878245011a042c15282690efa36e45938a2b0e2627aa134c4bd04ab14bc2378a1a848b010c54b822d0692040c1cb824504a30a9412185091dda068c1b5837301260f8c04b90c302f10916021810b0459077627c8992837707744c0416586923de43388e330c0617f40b281bb12aa1a4211ec08d164e2e4c473422d85ba08b4274422f899223da116c22d045e09f4287857d1be508be4f48fdb0de21b842878df3085608f41e1903708de08bc50d423d88d6119c2158043069208f4118808c847b36e459384bd13ce287c15584b0846308a450a422d845a06e4462823d04fa06e44b0846f1be608c4185423d93d206e411e88c500863f6c12286e1097a1d140468255128209444fe42558cf20f3a122c93d022e254a11ec1b904632544117c4bd02fd08b60dc891c82ff3f34046405389f62342023c12b0489010e02380e300860adc19b8f77041a08b41f3404780860adc19b905d01c6010c02982b7066e08b400f804680a70adc19b804305a6093c28580e3073636bc1ca817f045e)))) (q (q (ReplayFast.packedGroup 6 0x1fc421f8053097a26ec0858992819f089c1bf40a9830606a2052c3a705520e2c0c08feb011e089c37886f71e9e1c8438e84df0d321a6c73c826d0476028405280a9037e07d42de81570242033a0e6c38b056e07347808c9303bd08fe86c80fe847b0aa41d485608463063c4bd422d91360c3c4f54219852e37a207fcdff1d0220ac239866906720a7407f4213864e12ba106c38306620fda103c9cb0b2a24b2100c52d1949008604b8fc5004107e64f186bd139d077e39690a483bb132420841d9898a21ea0cec19d098a063c431419d911e239c0ce8936838b23140e0c8e7031f0c9c0c741bb930a1af44ce41b394161af44f541a791da1af4484419d89f6102a0cbc88f10c6221419381c9031e21f207fc05901fd063e1d6857881ff18d431c85e901fd05f61fc89ce82f3130c208417391a2073c4704169945626c408a89ea82bb010c4424155870600b445c41538372218a074ca4d01d2278a09ec33b040104ee1c18e54825300b446c410588e60baa00cc527003103b610688b68013418c004402f877a00ba071c50502f1017e24f805e810b016c4d0407982b2038a01dc2b703f100b635e834e8033062417340158d7a16aa002c015000a262a00acb33020a00ec03c4005810a00640168005020a143c1268feb14821bc486c81df002a2912042c0190a1e0da4016c005020a2b0c47b810500ba00b404281cf160a1f5c03c4085800a041456181b2803303b40028f6f00ba041401680051586021413f813d069604a414c801911823e8c4a58921011e073c7b28227032e348200cc05d010a00140828ac3025204f414c838902761c7c462821700324384492413b800a0414561808504fe36a43a0813b08d614ba094c8bf125e04a4494413d810a25840828085027a0934286850b12c6023434e803a827b00140828ac3033904ee26b850d027504a6235850d1be503b6002808500ba0d2c3f880ed0daa0862082c1051326054c082c105000a0174094839301ae32c40e789da8253041404289510a1e23fc2118df2820b001402e834b097a04141c9808d02523ef40b483b319b6035c3518cb1040e3302094c0850992041425e808d000a0d2c11f844309f2252418f850f148211bc297877d05a20fa46f84105810a132425e800506960174082808d0fe229144a48243025236e43dd8e07155a048432f868f0d2616e432e863f1d8504a6378909111ed041626484bd020a02344a487f10a1e2914094824d11ed04a628788f508ca4242082c8db13aa24a4287824c81db3d3477a817c81d73bd47a4908880a723fc25e890280470d2c0bd401b8a16143c49f4019839e24b2002c01900a614240c38085000a03ac00d400580a6061c00d87d7010a001401181050a1e0bdc0764105927a132449d40ed8f820952075c35d0bea11fc6ff82da80471df46dc8019000a02140118fcd0afe2502011c77d1b7200640028085011a142c4a09019164e26c45c989ea8033006400289848033014c0c3801b0fae021402980051286006401187c1067a14ba00dc0050035008e30589430efa1dfc6dc87bb14561a5c4a08183203203cc7038aad1f66028405185e10b2203ac01187ef0f763ecc2f08db91c0e048407980a1076226c403e8473083a076423040238f821cfc253802281d717042f3873b0f45008e826808c803300145148019010a00144a18053030e11bc29787c10fae006e117808c8033006c042800512861df43bf872b145628a43dd8fb3155a16440028db901e6029c0518e072032014c0c3805d139e178c1c4881d13620c444f5807d055204a454986610fae147c0ab82c50f82287422280eb0a6500566dc87bb03de0232002c05d0032055400283a300a6008c3a18db900290016002822c8033001402e8155045a0e8c4b980190e863e4200cc053000a00641168187027a105203cc4c3011900660028053010a03b41458509030e006403c40ed810a001414583a300ba0554803850f00ba05543cc83a3035e02841e887430f7601e44cf896b03de1fd404640798746143c02e815503ba16ac4ce402380ba05541e8400580360e1402984a30e8636e400280158a1e368c0908799030e00540828079011a2c9c29282591bfe26a40b983fb0caa126200ac50f0f3200540468fcd0579005659384bd13f62e4c4dd400582ba023402981870fae0574046801b0a1e0e8c25187431b7206bc05087bb070a1e64002851f0fea0bcc4e34005800a29342648a40800b057404680530a12006c28783a309461d0c6dc81af01422ccc28f858b014e028c6d181210e8a1cac3dd83850f32060c0c7815900ba16ac18f84d909f201041448569034e070400a89db1ebe198c33085e308260aa4192812902ae00841628023000a03b20aec01b09461d0c09ecdb90f76130c0f78a44802b14244dd89fb14a20eec1a1801505620c6c18381fb0559006e0ae8053030e021400d87d712a1006e09e808c80330d747e78dff003600642418e80832711ac4a4415d810a100a09ec085023b130c4a440538426064c09e8053010a11cc4a0811d0a0a077c0ae85250bea0bc403281bb21ce02ec7848a83031a17440e28e80837717d429282f100ca404c75d415d810a014c09e8193128213ec050898515c61bfc0798a2a823b0174050815d145637fc529801921ce273c08e8c2d18de03a40dd415d80ba) (q (ReplayFast.packedGroup 6 0x5a4239903d01820002029c023002e28aa018c023002e106c0118017080a089c1c484fb00623f6a014d0cd0ded008e03b802312d601dc01182b700a60e4c28480a50052030c43d402980ee073c15b805307261424052834b15863dbc15d8f45193e1534014908b0b7218b43bc8eef2096118203bcdaf00a5008e0298027056e014c1c98509014a005c03b808d0046020443780970a1a247408883ea812f247c28783eb08d62632040c0530046020406183af0d2e089c1c480530a12218c0c18795015606fc27f85e105520b6c447866b07660d04153408180a6008c0e780bd01d5008e1a582bb0b9605346f8808b0126025c011806d03ae1c6c49b4077856e014c1c98509014a020403b81570186089c1c483af0d2e014c2848017056e218c0cb8183171a02ac0e783b306820a9c37f80c10e3216043ec4077856e0e4c28480a506962b0c7b782bb1ece153403b8231123901de24f80768103014c00b8081098a03aa061c1cf017b01c403f8bb4814b39f47a681a281030e4c15b834b15863d9c2a680a480ef14f401c81cf0c5a0b02029c0cb11b2014c05e808d0196093c00b8ab710a60edc15b8173066a01c403b808111ce07c410d811301861c42089ca771dea2cd2065c053017a023455b824f0196044c37b86df12d621ec067c08f0a5a3fba065cab702261bdc38e83b70196038406740eb802e22f2067c6f50dde1bdc36f833500e205ac29681211ea20322065c38b01d621ba05ec0530196033c02980cb03b2014c06581390536072c2ed80bd032a1314447419580fe131418988a48273044c37b871d0272055e262886e82730e2c075c227011e0dc2065c2b70696147485f8363070214ec03380cb02e6239c19380eb193d032e15b80cb12d626a404783270263073c63040cb81961c6c4bd40cb9fd6089c018c08f0061029638d8a0c80a7014c052824f01960adc4b581cf08e6078c10040cb8196214c462850f0a5a0faa065c1130de21bdc6dc86df0f2a218c038852d042e032a089c4fb1fb63fcc43740a5814a249446c801709f6044c1d88a0310f5044e262887c814b0294067c4c510a5029600b82b709f60c3420580a50396065a052c4fb0216102c4374053802e014c046824f014a249446c850f019e0ec44b58feb0de236e43dd8e0701e60484050904d0a3e17844da86ab0992197c74489ba819f143c2e5896d13563fac1d486f11b7206b40d781210142147c82689b50bd613244dd845b1d1102962e58017014a231447381830f2a1bfc061c90d022a2342052c5cb030213ec1c580c3019e1a5c08986f11b721e5449b80a51239044e7ed90911325033e27d8017019e1bc46dc879512c5033e7ed90911329030e1c584fb0b96044c34b83af018624dc48e82a9019d030e23c850509f61e5437f86e1214a03746de80c30ca2057c16d4113802e258c00b81130f2903b625e89ba80a7014c26189b480a7014c05989e901da127c76f810b171a0fd44c9405380a6231409881cb038104c600b8053118a2e3438187270dfe02ac1d681830a0a0d2c486869711a20e2411381bf022a441c2f088e708e60ecc02682a706ae113433b813921ce3b3a029c4fb00a603b61c8829b0792176c1b6825f011606543788db90f2a0472029c38b01da1a5c1d78131123a2e3438287c500a625ec62580a90cca099c11e405380a62472098c10b023903b600b80ed133d014e27d850b00a503b608584c3129502961138f4e80ef05241a080090ed9014e282834b08e60ecc0e5804d0fb2111c04590e71f4e0fec0ca86f11b7206b4090831b02be118431785a11d9d01362e880c1216a10f200bc053047e14ac00b80ed009a114c09740179bfe08fc02982b70d3a02940268529134a0f148298017034e13ec723801f20e2055c35e89eb055201dc787401783120e648508565002e04c203bc66f0bf60de40e3807710ee0c8c15181cd1ca1055e11f8053034e091c0269053141628a41cf832507961d14370909100aa2932026cdff00a608fc13980a5049e013435e89b11fb2063c0d9404d80a608fc13980a5049e28a40268316814b37fc02981570d7a029482989eb055208fc0dd8e470bc20e2415089b1074e089c3d68b110339055e6ff823f014a414c0298a0b1c8e17844d2865f02ae06ea0cecb0d0abd055e51489c5064a088c57384d0814b08fc02981bb071202947ec81b3055237fc13981b3075206ec35e8183054226c42928795044e06fc382835f0bc21844356858716c10296029823f04e63f640d98dff047e014c0dd80a5011a17942f081bf13890296029823f009a28a2029c0531c8e17844d290530772055c0528391049e3ddc294869d098a197c15b888f10f60e9c0f882130e6a1c9c136822504de028412440a59bfe055c0298e470bc2414c04387f1011a1314447887b10a60294437415780a608fc0e9405382ae067423787f100a6023428584430a4a37fc16a865f061a06a419a8f63111d06fe3ca80ab075a15520d4ce4b111e0fac4d4419d82ae1fc4029808d088608fc505850b0a4a0b5432f8961061e22e20abcf9f00a7014c1c88eb1052a093c0ab86ed033a07620abc05307223ac47ec8295049e055c21f829082af12f421f89fb031e26ea029cdff00a61fc40468fd902ae071446c4157861a131443d810b10dd014e6ff87f1011a014c21f8ede80a7) (ReplayFast.packedGroup 6 0xe0c0168f72810f24240a181288107003402a89e88103006c00b8001000a007c02a8f0e8037006c03ec01701fd011e285824e8037006c00680170002017c002824f07060034000850b00fa2e4c0438069008e10ac473407d8a160034041808100d1017e02f885280d3231419f89608037006c7e780c10119006e00d80170002093c04a401b893e003400b800100363aec339848b128228a44f5807d03cd006e006801709160244514400d80d222240c38001001a00ac259400d830e000404e841500d200e4285809700d200e4006801b11720274000886f08de0e0c250802d0e92136426d86df0da609842738089111d027603480390925025e7d2887a801b025c0068068812f01a400f80391679020628580010706011c3cc80fa80d301a46d78001000a0824287801b0706061c34e800104ae023423a8047111e1e645c9887a80d301a47e7800100d2007c002801b07063f34040850f051902060008083010238fc23782d680d300046d780051679006e0348421003501a600d808d0072005c262889a801b09847d28529030e09640718507078a02740068ab1089e41c40d5815b0bba17542ba8069019a082c1ee40898a1211bc00090410bc218742e4844f0132022201cc0010022001200dc1870d3a025c00d85210975006e00d8dff002e36bc01c8a28818700043f98004818340dc26187e48037005c00d80c101863aec5c9865f045a2502061c01b08de2504218889a8183005c000800500de37fc04840bd800202a66d78004812f005c00080971f9e3f341024097802e14ac2a88509030e005c00080050dba204c07a851b14521f04048c00101210256002889a812325040f289b08113022c0498571018d021e1d1816481070e8c0f0408189f200044dd879903e501be3e087f30915017e000889b0856218a028c89b10de36b443d40179bfe005a025c001000a01744424031849e001200bc0170fe204ba015c4c50829005e00b801f011a0c647be8017802e021c0008005002e000c86c88b910de21ec4298181044e0e24000806f049a3fac05084dd0a161bc42de88b31e9e052444740179fb21fc40158001000a017400b888480570004002887a802f00040028863000200140a883ad10de22cc4478227071204ac58180a8800300ac00b8145002e00c4015800100a209ca00bc017006200ac000818b02cd005e0188001002e24b402180d9091a3b7a01cc473007100c60158031028a012c018857c8097000402f80430102022402f8043069200ac0188001034e020c0dd824f00961af402180310a1e101c25e806d1b8a2932044c05f008600040448081872e142408181a301160202044c02b0062069c04181bb049e00ac11740838002023c040c6230095017e018802b000207e2018c031005600040be804300be023416c81dd02c1017e018802b02f100e62fa8e81105640f43348058806300c402180d9091a4112018c0010062023412782710bca016c2f081bf12e500c6261800113ad00ae015805f006200e4021801f055e093c25e823880bf00ac018803900861f3404182388073092c015c03900620004015892d00a3391c3038002807300c4000802b00720e4424e8031000200ac01c805b01561fc404687950e061c9c380873301021bb400089ca807300c4000802b009600c4000802b00723ea40df404b9bfe016a01cc00112e500c601c8001071e010c1a2888d0076017c86c8353006100e600080390236022201cc00100722214025814b12e5012e0d2800100722214028805b0532047c10386ff0dc23fac4708509098a012c04640518a1e000401c888500a20faa01cc001007202242ae8002811300044964039800200e47b8897280730694000834b046e022447083931f7a2b0c7b785530766153402d80d7015614f401c806d0c52075c84685de811343640008feb0de236e43ca805b0532154c1b285f91ea6028407989e4810304ac26a4017800229b40014001802e00040a28081002e000410e80890296105a044c2b701120e4c00b8081000208742848237014a030a044c001002e020410e84090112098c1db8ff30dea1bbc07084fb0002005c038833502d614b42628121011a093c7758301082d02260408017000208742048ff30dee1b7c3788db90f2a0f7c7bb80cf082d02060008017069602041c98fbd1ede423c7a283b504c610641ef8089082e063c1274089846e0a7a040c0810372000400b808908110206000801708120d2c7e080808113000400b834b0102379420b8feb0dee1b7c04781bd08d63f82041c4c903790206000801704c6143c1ef90190dfe1b847f58417049e130c0de4011810603d4141808100220242041c565029e0dac1cc819b01b60f52040c527020203d4141812d011101de1138389056e0a740f88327039e0d4459c8f471689008e1f181a08003005c0118411000213240b0404b8bf211cc025847f0571014e25e88ac8063127c8224001800200c400b802302f1012e3fa85f9216211cc31b85c90bae424c02581db08b100c6012808c8047000414c83b50bf211cc1f0811f05720d942a78f2e800300041278023002e05e2000c023002e020c011801708360004011801707ce133c20840018062008c00b805300020e2404a40018062008c00b800100a70d540b3400180a6008c00b81830f2a06fc37f85e10d4a))) (q (q (ReplayFast.packedGroup 6 0x2f402d8001007e00ec2868015017a223c13281eb0e961d0404681870a5e1f5c08640158082005401d83a5017a000443789fd0e961d0402d80bd0076000428681870a5e043400e8414802b02f444d801500060a641eb4041800600c400a401d817a0c6200ac0bd008205746d788b9000202f4021803b074a00743a187bb1b7214340c38003002a04343eb808d03de054a020cdaf009600fe05e8daf113602f443783930a12010c00080a5039e2f5403f8bd2803b27f400e83d08077003405e88bc80730e9400089ff0cca24da018c399030e1e3c2fc829704560eec0cc821903f600fc05f825a803b0e0c4344019852e0bba00bc0010061000e00e8017031200040018159003202343eb82ec80331314001c01d003221ec00180011ee2001200cc0390032000c00b8527003a0624000803b00a2014a01cc01d002e00340008039049e01ec43d4039803a03b200cc003002e149c0c4800108e6142400c80170072007417640038006005c0c4804100aa04ba020c003003a0842001c01d10f6005c02f801d007614340238065049e01241c88003056e0102032c00d000201ec4338879049a2132024c047003a034401d850d002e0004024846f0a5e1df43dd851900ca436c4d44065803a12f443a405f8076011c00e805f11b202b44e2405f803a26c2029c00d000201ec433884d022e21c2024c01d097a26e201dc00d138e007600b801d03120004015803a8033041400c403b8966007200ccfdd1666006404c83fd0891007600e8017009200ec28681890a4e017c029806504b211cc08282b9053601ba029c01d007614340328053049e01be000886f06d22292032c01d008e214a02fc01d008e00ec1ca82fe80ab00043eb401d809200040028391002e000c15b801d008301041ed401d80920004002824f008e00ec7b889e9003a12f4526404980920154000803b0a1a011c1d7885309f638ec02dc46b1149015644d804980020014127801700760ebc286800300920e0c159813b03d61d0c3dd86a70986197c520800913ea04d476a40498002001412780170a4e00ec0c4805508e6176c25e804914390156000800500de080a028c4730bb6012608284571fa22ccc00c4047802e00e40c48001008e02343eb8492808f005c01c83188077003411a803a808314141c883b70312149c18a8259036e042404d83fd02ea113c8698e4e8077003445e802d801a0004002832b049d008e006890c802f008c00b82088047005c0008005023a093a00bc01700460104016805b001a000446c89c710f63fcc26286e1137e11cc114402d804600b4287801700020eb43ca87050f8a00ec35485e1008e02343eb8473209a424c0c680650175011e00080170046010401d9069008e1314085805f111e072c4374047804602ca01dc7950dfe1b84006803b049e07fa020c001000a093c0118017098600ec8348001000a000447b89f50856072c509403b898600ea011c187005a000420a8daf098a0004261802280770034522402d857a007c4f4800103fa11ac016800113d2108c0fe402d800212f4265824f00470014452401f817a0b8c05e84cb083d005e00f801712c1007e00b8001005a007c011808d124a00743f7827e8047000400f824f000a005c0068308803f005c186801f005a005c061827f0045007e00b801e805b005c00f81f300470074492401f801a258a00bc01f138a005c00f8001005a093c0468023007613ec020403b88de143c000852f0efe1b8401d80418fde2362011c00108de143c020852f0efe1b8401d88d90a1e016c1d88041002a26c41c9850908de000407885e10642028428f8fd31666162c011403b8002001402d8ff3049a219a016c017003e131401d887b01860124000846f07621a5c02d850f030614bc4ff832101e21df43bf80a70146178c6dc8e07094e1da421c802d11b100ee00b846f098a00041d88697003e016c2878183008214bc4ff832101e21df43bf80a70146178c6dc8e07094e1da421c802d11b202f443d402d8dc20e2c85282cf01cd005e00b801f8002007c82b802d09f608cc01d808d0fde242201dc01f0002415c1df402d80020b9200fc00d003e00b427d84f91216293c06188bb099e290a016c00d000207f42358a42803f00040f284fb09f2007c1278005005a000401d8187082900ee0068855099e23e2016c4f9001a294200fc00d098a007c45e800d0186243200fc00d000222bc0548900802f00344e3401587060052006c01701fe37fc006401b800210ac470400d801a000c00f8079125a005c006801f00f2016c00d80010a1e00b473f8798803f003402d801b0742000c000801f068e0014127850b1b5e01a200fc00d00b6006c000801f049e10ac6d780b2805b006c00680010856083a00fc50f00020174002819f10d1006e0068017003601e44e7401b801a000c00b804b003e006c4a0401f80de226a00dc01b001a016c00b800103ca041a00dc00d002e000401d824f000a21fa006c07d001a006c006801700021314120401b898a05fa006c01b111200340dc801a801b003427d8017003e00b400088b910f60144237804702a9003600f800d10a500b600f80171135007e00d8889003602040418001000a3d641c1824f0a16069400682b7010e007c14383a10f860154074401f80020014127850b1eb2020c00f805508de) (ReplayFast.packedGroup 6 0x960128076806b020409183a90022005c1548329190a1c04399809105f1006e0208081001a004419680170706006c01d8c851b721d0c054401b801a005c1c18fcf009e005400d8042803b06041c1801c805f0cd403880a280572ee404f8c64803b023c0c2401381c2023c63286d1183d002e1e0800a801300340028011002e003c0348333070612fc04680250011003e0088017000a003400782970686070a007c00d002200cc0448039011e00e400b8343066204c2000c1b9000100260078030800f001c02983af00a1001e1d283a1009500060028007004e148c0c4850908e6204c00084f5002611fc004903c8003001c28480050002148c278869f1c22024c04c806b058e058a009c0050be217ac23980070a12148c0c4858b09ea11fc02c80570026058a007c4cd00ed00060158001000e004400e802f0a4606d4015800706c2003a017c361220a1dd4035400f8eea003a015c031000a00ac02280370a4600bc88581710b72057c22e862d014d00be03a8007004e00ac01b8045000200bc2078011007a00d405c8055085201843148851053901560158045006e2ef201ac531069a025461f8429086a2fc2017c52308aa36fa015c0010022007488281f6803b001c291810f01fa04b428380d50c4100262eb84ef00b1001e044802b003a026c00e802b000e00440008523031201a400b80e1000a42cc23985db0012041412e8119005e024463a402b80023fb40dc80110056022c00b8069001a07a4056402b80023fb40dc801d002200142ed8069001a3c2401581e90161007600e808f0071007601c800100d20014008801720c60e3407081910dee1c74021822706e1004e1ff854080033f9c000813702f605dc05781d1016a018c01a801280032adc82f832306860d2409b8523003a3a242bb867d006a2b6c0b785831fca0e7425c8fe708aa050402a800d00f201ec000807d03e2021202ac34300aa021c02e81f100fb32e42148cb680f313cc03d80010ada01e403a874903e21c5465c843304410006000805d09e601f203dc087010613cc03d40b3895e1d1c106401d826e3f9c00e85170a6e139422a8fe2803b3f9c050865f06920d0c82f8ab7003a0032058c38707961d1437090c900ed02b61c381d481530e7c83b40a786ce10bc2128d64814b010c14c80048147319c5dd809fa05241d204ed0d90075026e14d8004812f02241c3839f207600fa000c00104e902560008f82812300044f8408980022412043c00111c9020e00089c881030004503407d800228ba03dc00113f101e600089b680ef0004525406f80022732034c001116d019600088ea80bf0004483405d800223ca02dc00111bd015600088d480a700044d740518002289a025c001138501260008a3e808f0e34280404380022702020c00114b900ce238800d00433dac001808d006a00847e780048043000406f8daf0066000c0468285057600842e5802b007e3acc02040218a121fd405b80b1028e0ddc01040418002297c38780f30ff6270201fc00112b900ee0008a5e807300044cc4033800225c2018c00114790076000801d138100b600080ab138100ae00090f0803b00044f08a07070614d2001c7af1ed600044f0801d1f7e000a00fc3931e8900760008003003a003406f801f140e13b4886401f80020e94288809f068625740188999066215b43a18db916fe02846f3800103da3d3477a8f391cfa12640198a4a803b0004001800d14be443400dc0011726281c3da865f0801000e7b580030033004400bc00113c1004600080ee8007000c07b80011382000c07b80010006005c00c8a5f002226641d083c721b6281c03b81ea8033000c4448004802f00040698a248007005c74180010006270200ac3a11d662e32001cf6b0002000c1d0895d171a36e43a1856c8007000400b80031d062702001c003002a005c74180010726257405581831ee226647a28a07022a06c200bcf6b00090056238800d80022892001c0010006110c7b58a5e8007000400140058002037a001ca251f7628aa000c0030372006c000800500ba010c0018125002e007427d800d052e005400c8941032600e200cc001000a017482c8002802b0014021801700020174001812520d2005421589ea802b0a5c00c837d0279003600d8001000a01740218003024a005400b850b003e003449b8941075601a2006c001000a01740218003024a007c00e801b002e00348348a0b015a05b200fc0030002001482e805c803b0054462801b0002001402e80430006005400b906920ba239a00dc01f00020014021805d000604940068963085628aa002c0050056166c4424005803a000c00080050ab20004002801d0056005400189cf003617cc496401d8056000c000803b09f60074016850d13c611bc12689730a7200fa00ec03b005600744f180ad139d00fe0dc892c807700ac00a88e0805b0074015c02b005a00ec2868003065e093c046803f00de132c13c403f89f6000401f8ff30dc21dfc297846f042900fe000886f049a22e201dc02b002a0dec429402d80560034140402b80020014016834b005500b601d802d002e130c0008003142607ac21589f52016252201dc0170986005447b40238686008a015cde50005008e09a856b01f1007e00a8022803b00344f24015802a061c000802b003d005605e8043110a)) (q (ReplayFast.packedGroup 5 0x1483180130072001c00680030022008c54d8745002e010c00e80210111008e00b833300d1004e0028013077a176c29387a508e606dc0578457027d000e805802300260014001808b219d000e0038013002212b4001800b011204d400b800d0ada1d143a486e10dbe064406e857300da2d2406240238046004c1a180050312149c2398105009a40f2011c02300270014004801f023d0026009806900ee00b40048fed0049004e3058001002201dc00b8013006200440198089000e13cc0064031a01600260088031007e01dc00b80890026182c01d90910de236e438780010012010a018c00d006600fc00d80688027182c009402181ee00446d78037004e01fc0108030806f009c01940319c2e2ee200cc08901c20062014c47100d1000e001808c803f006414d80390712073c0528029006e438438f8da90e2e36e43058001003e022483984d7203200c200fc60b003e000201bc08b011e37c404440298072029403480710052009c01f80ab0022005c0e7838910da031481f90e0805301a4044808f005100d63058f9f000100a61c6801901c2073c0148046801f003c021402180ea0082018d0db007d00b63058000804b1304046402188e200c200dc021078e182c00d402180320ccc1c183a3092a12fc3a1808d1b723f3c010804b005a03ca010c333070612fc046851f074612543a486df0e8636e405590190e1e135c15f805f030e012403980c50192022c2338ca10a123fd4247401b8012006a009cba70001002e005806f070e016a005c38307160192000c081000201a40208011002e0c9c009800b0ab60d2c1da829901120f2461b803880170204005803f0752004400b8327001a008404b8089009e13cc012400b8022005c536803b075615740068021070602a4044874309e61cbc03b8133009e43a4090800a80270104000806900860244009834b0102004400b8327006a00fc0338cb4806b010c0488013069602041d38011002e0c9c1548183031e02ac0278c59029a0a6c5a58039220e1c8c13d401381020e9c0088017064e0aa400680210706022427980a9016601dc3a18db90e5e0be40908013007e1c3c07f803a8027197c10f804f0cca43fc01d4001802600d4040800d007e004400b8001006e00ec4d2865f051d00de332828e802700d4020803f0102004400b80270112060428e8037007200ec0098043022a1cc409380018002013a009c51d007205640088017004e022414c8012806f147401c8011002e29b472389a50f5a094c02185e10cbe028409083a705fa1cd43938e78806b010400d809d0102004400b832902460ea428a81c9009e00d4038861b01ca) (ReplayFast.packedGroup 2 0x471000a000400f8f6f000601a400c8011000a000400f80710055000e002803500030034002860b0002004400480330016000c003808d002e00fc007833100290026174800500d2006c01f80030101001e00288450011000e7ec80030022005c1a0802721b600a400c802e8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26491 : (runProg 6 (evenMask 217) (s26491,get4 s26491 0) p26491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h24 h44 h62 h72 h80 h84 h100 h102 h103 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s26491 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4415 u62 62) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z985 u84 84),(R (R Z5696 u62 62) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1758,Z6840,Z1758,Z1758⟩,(R u103 Z2830 103)⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R Z4981 u100 100),(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1184,Z5988,Z1184,Z1184⟩,⟨(R u109 Z2122 109),(R Z7247 u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3051⟩,⟨⟨Z496,Z5177,Z496,Z496⟩,⟨Z1385,Z6288,Z1385,Z1385⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3463⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5458,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z6536,Z1500,Z1500⟩,⟨(R u113 Z2557 113),Z7697,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4547 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u20 Z1014 20) u24 24),Z5738,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨(R u44 Z1823 44),(R (R Z6935 u16 16) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2872⟩,⟨⟨Z300,(R Z5016 u100 100),Z300,Z300⟩,⟨(R Z1251 u72 72),Z6034,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2197 44),(R (R Z7401 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z512,(R Z5225 u100 100),Z512,Z512⟩,⟨Z1412,(R (R Z6320 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u109 Z2420 109),(R Z7521 u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3536⟩,⟨⟨(R Z721 u80 80),Z5516,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1555 29),(R Z6628 u128 128),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2604 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4704 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1119 u24 24),(R (R (R Z5784 u62 62) u100 100) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u102 Z1965 102),Z6989,(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u8 Z360 8),(R Z5063 u100 100),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1323,Z6126,Z1323,Z1323⟩,⟨(R u44 Z2246 44),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3318⟩,⟨⟨Z551,(R (R Z5266 u62 62) u126 126),Z551,Z551⟩,⟨(R u124 Z1446 124),(R Z6398 u128 128),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u49 Z2505 49),Z7579,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5579 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2693 49),Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4933,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1146,(R (R Z5871 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u103 (R Z2026 u101 101) 103),(R Z7127 u128 128),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,Z3012⟩,⟨⟨Z471,(R (R Z5125 u62 62) u126 126),Z471,Z471⟩,⟨Z1356,Z6220,Z1356,Z1356⟩,⟨(R u45 Z2312 45),(R (R Z7450 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3397⟩,⟨⟨(R u44 Z575 44),(R (R Z5308 u62 62) u126 126),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1484 93),(R Z6471 u24 24),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2523 49),(R Z7641 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3647⟩,⟨⟨Z928,(R (R Z5645 u62 62) u126 126),Z928,Z928⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6818 u24 24),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2787,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4462 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z992 20),Z5701,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1787 u39 39),(R Z6847 u128 128),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2835⟩,⟨⟨(R Z244 u101 101),Z4995,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1195,Z5996,Z1195,Z1195⟩,⟨(R u44 Z2151 44),(R (R Z7301 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 Z3093 124)⟩,⟨⟨Z500,(R (R Z5188 u62 62) u126 126),Z500,Z500⟩,⟨Z1391,(R (R Z6298 u16 16) u80 80),Z1391,Z1391⟩,⟨(R u109 (R u102 Z2364 102) 109),Z7495,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3493⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5466 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z6556,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2576 49),(R Z7711 u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4584 u62 62) u100 100) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1051 29),(R (R Z5748 u62 62) u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u44 Z1829 44),(R (R Z6940 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2879⟩,⟨⟨(R u8 Z306 8),Z5036,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u29 Z1255 29),Z6052,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2229,(R (R Z7406 u16 16) u80 80),Z2229,Z2229⟩,Z3235⟩,⟨⟨Z524,(R Z5237 u100 100),Z524,Z524⟩,⟨Z1416,(R (R Z6332 u16 16) u80 80),Z1416,Z1416⟩,⟨(R u109 Z2424 109),Z7533,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3542⟩,⟨⟨(R Z745 u16 16),(R (R Z5530 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1565 29),Z6668,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2614 113),Z3847⟩⟩,⟨⟨⟨Z88,(R (R Z4732 u62 62) u126 126),Z88,Z88⟩,⟨Z1125,Z5842,Z1125,Z1125⟩,⟨(R u102 (R Z1972 u101 101) 102),(R (R Z7069 u16 16) u80 80),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z5089,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1336,Z6170,Z1336,Z1336⟩,⟨(R u44 Z2253 44),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3323⟩,⟨⟨Z557,(R (R (R Z5275 u62 62) u100 100) u126 126),Z557,Z557⟩,⟨(R u124 Z1455 124),Z6406,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2509 113),Z7591,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5593,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1619,(R (R Z6791 u16 16) u80 80),Z1619,Z1619⟩,Z2734,Z4050⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4953,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,Z5962,Z1167,Z1167⟩,⟨Z2047,(R (R Z7192 u16 16) u80 80),Z2047,Z2047⟩,(R u124 Z3026 124)⟩,⟨⟨Z478,Z5141,Z478,Z478⟩,⟨Z1360,(R Z6232 u128 128),Z1360,Z1360⟩,⟨(R u109 Z2317 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3417⟩,⟨⟨(R u44 Z585 44),Z5426,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1488 93),(R Z6488 u24 24),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2527 49),(R Z7647 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3668⟩,⟨⟨(R Z932 u84 84),Z5658,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6823 u24 24),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2815,(R (R Z4246 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4492,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z999 20),(R Z5713 u100 100),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u103 Z1808 103),Z6852,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2845⟩,⟨⟨Z281,(R Z5002 u100 100),Z281,Z281⟩,⟨Z1199,Z6012,Z1199,Z1199⟩,⟨Z2180,Z7314,Z2180,Z2180⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z504,Z5210,Z504,Z504⟩,⟨Z1400,(R (R (R Z6303 u16 16) u24 24) u80 80),Z1400,Z1400⟩,⟨(R u45 Z2394 45),(R Z7503 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3509⟩,⟨⟨(R Z692 u16 16),Z5490,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),(R Z6568 u128 128),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2586 49),(R Z7731 u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4676,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),(R Z5770 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z6960,Z1834,Z1834⟩,(R Z2888 u128 128)⟩,⟨⟨(R u103 Z342 103),Z5042,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1292 93),Z6078,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,(R (R (R Z7410 u16 16) u80 80) u128 128),Z2235,Z2235⟩,(R Z3260 u128 128)⟩,⟨⟨Z542,Z5247,Z542,Z542⟩,⟨(R u20 Z1424 20),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z7565 u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3574⟩,⟨⟨Z750,(R (R Z5540 u62 62) u126 126),Z750,Z750⟩,⟨(R u29 Z1569 29),(R Z6708 u128 128),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2626,Z3856⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4916,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1134,(R (R Z5852 u62 62) u126 126),Z1134,Z1134⟩,⟨(R u103 Z2008 103),(R (R Z7080 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z5100 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,(R Z6188 u24 24),Z1347,Z1347⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z7436 u16 16) u80 80),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,Z3327⟩,⟨⟨Z561,(R (R Z5296 u62 62) u126 126),Z561,Z561⟩,⟨(R u29 Z1469 29),Z6416,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2513 113),(R Z7611 u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3632⟩,⟨⟨(R u20 Z895 20),(R Z5610 u100 100),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R (R Z1630 u16 16) u24 24),Z6797,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u102 Z2763 102),(R (R Z4116 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z4968,(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨(R Z1172 u24 24),(R (R Z5970 u16 16) u80 80),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z7202,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,(R u124 Z3031 124)⟩,⟨⟨Z483,(R Z5151 u100 100),Z483,Z483⟩,⟨Z1370,Z6254,Z1370,Z1370⟩,⟨(R u109 Z2323 109),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3451⟩,⟨⟨Z599,Z5438,Z599,Z599⟩,⟨(R u93 Z1492 93),Z6510,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2549 113),(R (R Z7659 u24 24) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3730⟩,⟨⟨(R u20 Z941 20),(R Z5667 u100 100),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6829,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u103 Z2819 103),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4508 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1009 20),Z5733,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1819,(R Z6882 u128 128),Z1819,Z1819⟩,Z2854⟩,⟨⟨(R u102 Z291 102),Z5008,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1236,Z6020,Z1236,Z1236⟩,⟨(R Z2186 u108 108),Z7350,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z508,Z5217,Z508,Z508⟩,⟨Z1408,(R (R Z6308 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7511 u24 24) u128 128),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3528⟩,⟨⟨Z714,(R (R Z5501 u62 62) u126 126),Z714,Z714⟩,⟨(R u93 Z1534 93),Z6588,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2590 49),Z7742,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4688 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R Z5775 u100 100),Z1114,Z1114⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z6972 u24 24),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u103 Z346 103),(R (R Z5052 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1309,Z6108,Z1309,Z1309⟩,⟨(R Z2239 u108 108),(R (R Z7415 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3273⟩,⟨⟨Z546,Z5257,Z546,Z546⟩,⟨Z1440,(R Z6353 u24 24),Z1440,Z1440⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R Z7572 u24 24),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3591⟩,⟨⟨(R Z774 u80 80),Z5568,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1583 93),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u124 Z2665 124),Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4926,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1142,(R (R Z5858 u62 62) u126 126),Z1142,Z1142⟩,⟨(R u103 Z2021 103),(R Z7107 u24 24),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z5113 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1352,Z6200,Z1352,Z1352⟩,⟨(R u45 Z2300 45),(R (R Z7442 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3392⟩,⟨⟨Z565,Z5302,Z565,Z565⟩,⟨(R u29 Z1474 29),Z6444,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2517 113),(R Z7635 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3639⟩,⟨⟨Z902,(R Z5616 u100 100),Z902,Z902⟩,⟨Z1643,Z6808,Z1643,Z1643⟩,Z2773,Z4165⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4975,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1179,Z5978,Z1179,Z1179⟩,⟨(R u109 Z2110 109),Z7238,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3035 124)⟩,⟨⟨Z489,(R Z5156 u100 100),Z489,Z489⟩,⟨Z1381,Z6280,Z1381,Z1381⟩,⟨(R u45 Z2330 45),(R (R Z7481 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3456⟩,⟨⟨(R Z615 u108 108),Z5449,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1496 93),Z6524,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2553 113),Z7688,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3741⟩,⟨⟨Z979,Z5688,Z979,Z979⟩,⟨(R Z1737 u38 38),Z6835,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u103 Z2823 103),(R (R Z4363 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4416 u62 62) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z986 u84 84),Z5697,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1762 u100 100),Z6842,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2831⟩,⟨⟨(R u1 Z195 1),Z4986,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,Z5990,Z1186,Z1186⟩,⟨Z2133,(R (R Z7293 u16 16) u80 80),Z2133,Z2133⟩,(R u124 Z3080 124)⟩,⟨⟨Z497,(R (R Z5181 u62 62) u126 126),Z497,Z497⟩,⟨Z1386,(R Z6291 u128 128),Z1386,Z1386⟩,⟨(R u109 Z2359 109),(R (R (R Z7488 u16 16) u80 80) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3464⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5460,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),Z6546,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2558 113),Z7702,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3763⟩⟩,⟨⟨⟨Z35,(R (R Z4548 u62 62) u126 126),Z35,Z35⟩,⟨(R (R u20 Z1015 20) u24 24),(R (R Z5741 u62 62) u126 126),(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨(R u44 Z1826 44),(R (R Z6936 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2873⟩,⟨⟨(R u8 Z302 8),(R Z5017 u100 100),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z6036,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u44 Z2198 44),(R (R Z7402 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3211⟩,⟨⟨Z518,Z5230,Z518,Z518⟩,⟨Z1413,(R (R Z6326 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u109 Z2421 109),Z7522,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3538⟩,⟨⟨Z722,(R (R Z5519 u62 62) u126 126),Z722,Z722⟩,⟨(R u29 Z1556 29),Z6656,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2605 113),Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4715 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1121 u24 24),(R Z5785 u100 100),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u102 Z1966 102),(R Z6991 u128 128),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u8 Z366 8),Z5066,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1327,Z6130,Z1327,Z1327⟩,⟨(R u44 Z2247 44),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3319⟩,⟨⟨Z554,Z5267,Z554,Z554⟩,⟨(R u124 Z1449 124),(R Z6400 u128 128),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2506 113),Z7580,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5580,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2708 113),Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4935 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1147,Z5954,Z1147,Z1147⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z7188 u16 16) u80 80),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,Z3017⟩,⟨⟨Z472,Z5131,Z472,Z472⟩,⟨Z1357,Z6222,Z1357,Z1357⟩,⟨(R u109 Z2313 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3401⟩,⟨⟨Z579,(R (R Z5312 u62 62) u126 126),Z579,Z579⟩,⟨(R u93 Z1485 93),(R Z6472 u24 24),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2524 49),(R (R Z7642 u24 24) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3649⟩,⟨⟨Z929,(R (R Z5648 u62 62) u126 126),Z929,Z929⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6819 u24 24),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z2789,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4463 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z993 20),(R (R Z5703 u62 62) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1788 u39 39),Z6848,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2840⟩,⟨⟨Z247,Z4996,Z247,Z247⟩,⟨Z1196,Z6000,Z1196,Z1196⟩,⟨(R u44 Z2152 44),(R (R Z7302 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩,⟨⟨Z501,Z5189,Z501,Z501⟩,⟨Z1394,(R (R Z6300 u16 16) u80 80),Z1394,Z1394⟩,⟨(R u45 Z2383 45),(R Z7500 u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3495⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5471 u62 62) u100 100) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z6560,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2577 49),(R Z7722 u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),(R (R Z5752 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,(R (R Z6944 u16 16) u80 80),Z1830,Z1830⟩,Z2882⟩,⟨⟨(R u8 Z308 8),Z5038,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1281 93),(R Z6056 u24 24),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2230,(R (R Z7407 u16 16) u80 80),Z2230,Z2230⟩,Z3237⟩,⟨⟨Z531,Z5241,Z531,Z531⟩,⟨(R u20 Z1418 20),(R (R Z6336 u16 16) u80 80),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2435,(R Z7538 u128 128),Z2435,Z2435⟩,Z3564⟩,⟨⟨(R Z746 u16 16),Z5531,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1566 29),Z6680,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2615 113),Z3848⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4904,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1127,(R (R Z5845 u62 62) u126 126),Z1127,Z1127⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z5095,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1341,Z6172,Z1341,Z1341⟩,⟨(R u44 Z2255 44),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3324⟩,⟨⟨Z558,(R Z5276 u100 100),Z558,Z558⟩,⟨(R u124 Z1458 124),Z6407,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2510 113),(R Z7596 u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5596 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z6792 u16 16) u80 80) u128 128),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R (R Z2755 u38 38) u62 62),Z4062⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4959,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1169 u24 24),Z5964,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u8 Z2048 8),(R (R Z7199 u16 16) u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u124 Z3028 124)⟩,⟨⟨Z479,Z5143,Z479,Z479⟩,⟨Z1362,(R (R Z6234 u16 16) u80 80),Z1362,Z1362⟩,⟨(R u109 Z2318 109),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3422⟩,⟨⟨(R Z586 u16 16),(R (R Z5429 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z6492 u24 24) u128 128),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2528 49),(R (R Z7651 u24 24) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3670⟩,⟨⟨(R Z933 u84 84),(R (R Z5661 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6824 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u103 Z2816 103),(R (R Z4247 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4496,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1003 20),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u103 Z1809 103),(R Z6855 u128 128),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2846⟩,⟨⟨(R u102 Z282 102),Z5005,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1200,Z6014,Z1200,Z1200⟩,⟨(R Z2183 u108 108),(R Z7319 u128 128),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩,⟨⟨Z505,Z5211,Z505,Z505⟩,⟨Z1402,(R (R (R Z6304 u16 16) u24 24) u80 80),Z1402,Z1402⟩,⟨(R u45 Z2395 45),(R Z7506 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3510⟩,⟨⟨(R Z694 u16 16),(R (R Z5492 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1529 93),Z6578,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2587 49),Z7733,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4685 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z5772 u62 62) u100 100) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1835 44),Z6965,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2889⟩,⟨⟨Z343,(R (R Z5045 u62 62) u126 126),Z343,Z343⟩,⟨(R u93 Z1293 93),Z6090,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2236 u108 108),(R (R (R Z7411 u16 16) u24 24) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3261 u128 128)⟩,⟨⟨Z543,(R Z5248 u100 100),Z543,Z543⟩,⟨Z1425,(R (R (R Z6348 u16 16) u80 80) u128 128),Z1425,Z1425⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7567 u24 24),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3575⟩,⟨⟨(R Z771 u80 80),(R Z5545 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2628,Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4919 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1135,Z5853,Z1135,Z1135⟩,⟨(R u103 Z2009 103),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u65 Z440 65),Z5108,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,Z6192,Z1348,Z1348⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z7438 u16 16) u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3335⟩,⟨⟨Z562,Z5297,Z562,Z562⟩,⟨(R u29 Z1470 29),Z6426,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2514 113),(R Z7622 u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3633⟩,⟨⟨(R u20 Z897 20),(R Z5612 u100 100),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z6805 u128 128),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,Z2764,Z4122⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4969 u100 100),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1173 u24 24),(R (R Z5972 u16 16) u80 80),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z7209,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,(R u124 Z3032 124)⟩,⟨⟨Z485,(R Z5152 u100 100),Z485,Z485⟩,⟨Z1374,Z6256,Z1374,Z1374⟩,⟨(R u109 Z2324 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3452⟩,⟨⟨Z605,(R (R Z5441 u62 62) u126 126),Z605,Z605⟩,⟨(R u93 Z1493 93),Z6512,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),(R (R Z7666 u24 24) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3733⟩,⟨⟨(R u20 Z945 20),(R Z5668 u100 100),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6830,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2820,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4515 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u20 Z1010 20) u24 24),Z5734,(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨(R u44 Z1820 44),(R (R Z6932 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2857⟩,⟨⟨(R u102 Z292 102),(R (R Z5010 u62 62) u126 126),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1242,Z6022,Z1242,Z1242⟩,⟨Z2187,(R (R Z7398 u16 16) u80 80),Z2187,Z2187⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z509,Z5218,Z509,Z509⟩,⟨Z1409,(R (R Z6310 u16 16) u80 80),Z1409,Z1409⟩,⟨(R u109 Z2411 109),Z7512,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3530⟩,⟨⟨(R Z718 u80 80),Z5502,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1552 u126 126),Z6592,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2591 49),(R Z7747 u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4689,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1116 u24 24),(R (R (R Z5777 u62 62) u100 100) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u102 Z1961 102),(R Z6979 u24 24),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z347 u72 72),Z5053,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1310,(R (R Z6110 u16 16) u80 80),Z1310,Z1310⟩,⟨(R Z2240 u108 108),(R (R Z7417 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3274⟩,⟨⟨Z547,(R Z5258 u100 100),Z547,Z547⟩,⟨Z1442,Z6358,Z1442,Z1442⟩,⟨(R u49 Z2492 49),(R Z7573 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3593⟩,⟨⟨Z776,(R (R Z5570 u62 62) u126 126),Z776,Z776⟩,⟨(R u93 Z1590 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2677 u84 84) u100 100),Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4927 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1143,(R (R Z5862 u62 62) u126 126),Z1143,Z1143⟩,⟨(R u103 Z2022 103),Z7118,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2992⟩,⟨⟨Z455,(R Z5117 u100 100),Z455,Z455⟩,⟨Z1353,Z6210,Z1353,Z1353⟩,⟨(R u45 Z2301 45),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3393⟩,⟨⟨Z567,Z5303,Z567,Z567⟩,⟨(R u29 Z1476 29),(R Z6452 u24 24),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2519 113),(R Z7637 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3641⟩,⟨⟨Z908,(R (R Z5636 u62 62) u126 126),Z908,Z908⟩,⟨(R Z1653 u80 80),Z6809,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u102 Z2776 102),(R (R Z4182 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z4977 u62 62) u126 126),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1180,Z5980,Z1180,Z1180⟩,⟨(R u109 Z2115 109),Z7239,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3038⟩,⟨⟨Z491,Z5172,Z491,Z491⟩,⟨Z1382,Z6282,Z1382,Z1382⟩,⟨(R u45 Z2333 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3458⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5452 u62 62) u126 126),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1497 93),Z6528,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2554 113),Z7689,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3756⟩,⟨⟨Z980,(R (R Z5691 u62 62) u126 126),Z980,Z980⟩,⟨(R u102 Z1755 102),Z6836,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u103 Z2827 103),Z4366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4450,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z988,Z5698,Z988,Z988⟩,⟨Z1765,Z6843,Z1765,Z1765⟩,(R u103 Z2832 103)⟩,⟨⟨(R u65 Z221 65),(R (R Z4989 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1190,Z5992,Z1190,Z1190⟩,⟨Z2136,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2136,Z2136⟩,(R u124 Z3082 124)⟩,⟨⟨Z498,(R (R Z5185 u62 62) u126 126),Z498,Z498⟩,⟨Z1388,(R (R Z6294 u16 16) u80 80),Z1388,Z1388⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7489 u24 24),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3465⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5462 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1502 29),Z6548,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2574,(R Z7704 u128 128),Z2574,Z2574⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4582 u62 62) u100 100) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,(R (R Z5745 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u44 Z1827 44),(R (R Z6937 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2876⟩,⟨⟨(R u8 Z303 8),(R (R (R Z5019 u62 62) u100 100) u126 126),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z6042 u16 16) u80 80),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u44 Z2199 44),(R (R Z7403 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3216⟩,⟨⟨Z519,(R (R Z5233 u62 62) u126 126),Z519,Z519⟩,⟨Z1414,(R (R Z6328 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7525,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3539⟩,⟨⟨Z724,Z5526,Z724,Z724⟩,⟨(R u29 Z1557 29),Z6664,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2612 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4730 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1122,(R (R (R Z5788 u62 62) u100 100) u126 126),Z1122,Z1122⟩,⟨(R u102 Z1968 102),(R (R Z7053 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2942⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z5071 u62 62) u126 126),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1328,Z6146,Z1328,Z1328⟩,⟨(R u44 Z2249 44),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3320⟩,⟨⟨Z555,(R Z5270 u100 100),Z555,Z555⟩,⟨Z1451,(R Z6401 u24 24),Z1451,Z1451⟩,⟨(R u113 Z2507 113),Z7585,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5582 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1595 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2720 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4936,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z5956,Z1148,Z1148⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,Z3018⟩,⟨⟨Z475,Z5133,Z475,Z475⟩,⟨Z1358,Z6224,Z1358,Z1358⟩,⟨(R u109 Z2314 109),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3412⟩,⟨⟨(R u44 Z580 44),Z5420,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1486 93),(R Z6476 u24 24),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2525 49),(R Z7643 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3651⟩,⟨⟨(R Z930 u84 84),(R (R Z5652 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6820 u24 24),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,Z2796,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4464 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z997 20),(R (R Z5707 u62 62) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1789,Z6850,Z1789,Z1789⟩,Z2841⟩,⟨⟨(R u8 Z259 8),Z4997,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1197,Z6006,Z1197,Z1197⟩,⟨Z2156,(R (R Z7305 u16 16) u80 80),Z2156,Z2156⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z502,(R (R Z5192 u62 62) u126 126),Z502,Z502⟩,⟨Z1395,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1395,Z1395⟩,⟨(R u45 Z2385 45),(R Z7501 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3506⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5472 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),Z6562,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2578 49),(R Z7726 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4667 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R Z5768 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1832 44),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2885⟩,⟨⟨Z340,(R (R Z5040 u62 62) u126 126),Z340,Z340⟩,⟨(R u93 Z1286 93),Z6058,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2231,(R (R Z7408 u16 16) u80 80),Z2231,Z2231⟩,(R Z3258 u128 128)⟩,⟨⟨Z536,(R (R Z5245 u62 62) u126 126),Z536,Z536⟩,⟨Z1419,(R (R Z6342 u16 16) u80 80),Z1419,Z1419⟩,⟨(R u44 Z2452 44),Z7553,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3566⟩,⟨⟨(R Z747 u16 16),Z5535,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),Z6692,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2616 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4907,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1132,(R (R Z5848 u62 62) u126 126),Z1132,Z1132⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R Z7071 u16 16) u80 80),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u1 Z408 1),Z5097,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1344,(R (R Z6174 u16 16) u80 80),Z1344,Z1344⟩,⟨(R u44 Z2257 44),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3325⟩,⟨⟨Z559,Z5292,Z559,Z559⟩,⟨(R Z1460 u84 84),Z6408,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u113 Z2511 113),Z7599,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3619⟩,⟨⟨Z883,Z5603,Z883,Z883⟩,⟨(R Z1628 u24 24),(R Z6794 u24 24),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R Z2757 u38 38),(R Z4082 u100 100)⟩⟩,⟨⟨⟨Z141,Z4961,Z141,Z141⟩,⟨(R Z1170 u24 24),Z5966,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u8 Z2049 8),(R (R Z7200 u16 16) u80 80),(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R u124 Z3029 124)⟩,⟨⟨Z481,(R (R Z5146 u62 62) u126 126),Z481,Z481⟩,⟨Z1368,Z6244,Z1368,Z1368⟩,⟨(R u109 Z2320 109),(R (R Z7462 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3432⟩,⟨⟨Z593,Z5430,Z593,Z593⟩,⟨(R u93 Z1490 93),Z6496,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2530 49),(R Z7655 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3726⟩,⟨⟨Z934,(R Z5665 u100 100),Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6826 u24 24),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2817,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4506 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1004 20),(R Z5716 u100 100),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u103 Z1810 103),Z6857,(R u103 Z1810 103),(R u103 Z1810 103)⟩,Z2848⟩,⟨⟨(R u102 Z283 102),Z5006,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1229,Z6016,Z1229,Z1229⟩,⟨(R Z2184 u108 108),Z7326,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩,⟨⟨Z506,(R Z5212 u100 100),Z506,Z506⟩,⟨Z1406,(R (R Z6306 u16 16) u80 80),Z1406,Z1406⟩,⟨(R u45 Z2398 45),(R Z7507 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3512⟩,⟨⟨(R Z695 u16 16),Z5493,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),Z6580,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2588 49),Z7735,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4686 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1091,(R Z5773 u100 100),Z1091,Z1091⟩,⟨(R u44 Z1836 44),(R Z6970 u128 128),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z2890 u128 128)⟩,⟨⟨(R u103 Z344 103),Z5047,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1304,Z6094,Z1304,Z1304⟩,⟨(R Z2237 u108 108),(R (R Z7412 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3263⟩,⟨⟨Z544,Z5253,Z544,Z544⟩,⟨(R u20 Z1427 20),Z6349,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z7568 u24 24),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3577⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5549 u62 62) u100 100) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2649 u60 60),Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4920,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1137,(R (R Z5855 u62 62) u126 126),Z1137,Z1137⟩,⟨(R u103 Z2010 103),Z7089,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u65 Z441 65),Z5110,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z6194,Z1349,Z1349⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z7439 u16 16) u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3337⟩,⟨⟨Z563,Z5298,Z563,Z563⟩,⟨(R u29 Z1472 29),Z6428,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2515 113),(R Z7633 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3635⟩,⟨⟨Z900,(R Z5613 u100 100),Z900,Z900⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z6806 u24 24),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R u102 Z2770 102),Z4134⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z4972,(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1175,Z5974,Z1175,Z1175⟩,⟨(R u103 Z2064 103),(R Z7215 u24 24),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u124 Z3033 124)⟩,⟨⟨Z486,(R Z5153 u100 100),Z486,Z486⟩,⟨Z1376,Z6270,Z1376,Z1376⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R Z7477 u16 16) u80 80),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,Z3454⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5443,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1494 93),Z6516,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2551 113),(R (R Z7677 u24 24) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3735⟩,⟨⟨Z954,(R (R (R Z5670 u62 62) u100 100) u126 126),Z954,Z954⟩,⟨(R Z1735 u38 38),Z6831,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u103 Z2821 103),Z4345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4545 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u20 Z1011 20) u24 24),(R (R Z5736 u62 62) u126 126),(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1821,(R (R Z6933 u16 16) u80 80),Z1821,Z1821⟩,(R Z2864 u24 24)⟩,⟨⟨(R u102 Z293 102),Z5011,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6024,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2188 u108 108),(R (R (R Z7399 u16 16) u24 24) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z510,(R (R Z5220 u62 62) u126 126),Z510,Z510⟩,⟨Z1410,(R (R Z6314 u16 16) u80 80),Z1410,Z1410⟩,⟨(R u109 Z2412 109),Z7513,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3531⟩,⟨⟨(R Z719 u80 80),(R (R Z5504 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1553,Z6596,Z1553,Z1553⟩,⟨(R u113 Z2602 113),(R Z7775 u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4702 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1117 u24 24),(R (R (R Z5781 u62 62) u100 100) u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u102 Z1962 102),Z6982,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u8 Z354 8),(R (R Z5056 u62 62) u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1315,(R (R Z6112 u16 16) u80 80),Z1315,Z1315⟩,⟨(R u44 Z2243 44),(R (R Z7419 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3284⟩,⟨⟨Z548,Z5261,Z548,Z548⟩,⟨(R u124 Z1443 124),Z6362,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2499 49),(R (R Z7577 u24 24) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3594⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5571,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2681,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4930,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1144,(R (R Z5864 u62 62) u126 126),Z1144,Z1144⟩,⟨(R u103 (R Z2024 u101 101) 103),Z7120,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,(R Z2997 u126 126)⟩,⟨⟨Z459,Z5120,Z459,Z459⟩,⟨Z1354,Z6212,Z1354,Z1354⟩,⟨(R u45 Z2304 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3394⟩,⟨⟨(R u44 Z569 44),(R (R Z5305 u62 62) u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1477 29),(R Z6456 u24 24),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2521 113),(R Z7638 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3642⟩,⟨⟨Z926,(R (R Z5641 u62 62) u126 126),Z926,Z926⟩,⟨(R Z1654 u128 128),Z6810,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u102 Z2779 102),(R (R Z4183 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4978,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1181,(R Z5984 u24 24),Z1181,Z1181⟩,⟨(R u109 Z2116 109),Z7240,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3043⟩,⟨⟨Z492,Z5174,Z492,Z492⟩,⟨Z1383,Z6284,Z1383,Z1383⟩,⟨(R u45 Z2336 45),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3460⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5453,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1498 93),(R Z6532 u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2555 113),Z7694,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3758⟩,⟨⟨(R Z983 u84 84),Z5693,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u102 Z1756 102),(R Z6838 u128 128),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2828,Z4404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4452,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z991 20),(R (R Z5700 u62 62) u126 126),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1786 u39 39),Z6844,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u103 Z2833 103)⟩,⟨⟨(R u65 Z232 65),Z4991,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,Z5994,Z1193,Z1193⟩,⟨(R u44 Z2150 44),(R (R Z7298 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 Z3087 124)⟩,⟨⟨Z499,Z5186,Z499,Z499⟩,⟨Z1389,(R (R Z6296 u16 16) u80 80),Z1389,Z1389⟩,⟨(R u109 Z2362 109),Z7491,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3467⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5463,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),Z6552,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2575,Z7709,Z2575,Z2575⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4583 u62 62) u100 100) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),Z5746,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,(R (R Z6938 u16 16) u80 80),Z1828,Z1828⟩,Z2878⟩,⟨⟨(R u8 Z305 8),(R Z5020 u100 100),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1254,(R (R Z6044 u16 16) u80 80),Z1254,Z1254⟩,⟨Z2205,(R (R Z7405 u16 16) u80 80),Z2205,Z2205⟩,Z3234⟩,⟨⟨Z522,Z5234,Z522,Z522⟩,⟨(R u20 Z1415 20),(R (R Z6330 u16 16) u80 80),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7530 u128 128),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3540⟩,⟨⟨Z741,Z5527,Z741,Z741⟩,⟨(R u29 Z1564 29),Z6666,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2613 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4731 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1124,(R (R Z5841 u62 62) u126 126),Z1124,Z1124⟩,⟨(R u102 (R Z1971 u101 101) 102),(R (R Z7068 u16 16) u80 80),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,Z2946⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z5072,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1335,Z6158,Z1335,Z1335⟩,⟨(R u44 Z2251 44),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3321⟩,⟨⟨Z556,(R Z5271 u100 100),Z556,Z556⟩,⟨(R u124 Z1452 124),(R Z6404 u24 24),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2508 113),(R Z7587 u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5586 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R (R Z6789 u16 16) u80 80),Z1606,Z1606⟩,(R Z2731 u101 101),Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4952,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1161,Z5958,Z1161,Z1161⟩,⟨Z2030,(R (R Z7191 u16 16) u80 80),Z2030,Z2030⟩,(R Z3023 u60 60)⟩,⟨⟨Z476,(R (R Z5136 u62 62) u126 126),Z476,Z476⟩,⟨Z1359,Z6226,Z1359,Z1359⟩,⟨(R u109 Z2316 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3413⟩,⟨⟨(R u44 Z581 44),Z5424,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1487 93),(R Z6484 u24 24),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2526 49),(R Z7644 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3665⟩,⟨⟨(R Z931 u84 84),Z5656,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6821 u24 24),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2810 u39 39),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4490,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z998 20),(R Z5710 u100 100),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1791 u39 39),Z6851,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2842⟩,⟨⟨(R u8 Z261 8),(R (R Z5000 u62 62) u126 126),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1198,Z6008,Z1198,Z1198⟩,⟨Z2171,(R (R (R Z7306 u16 16) u80 80) u128 128),Z2171,Z2171⟩,(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩,⟨⟨Z503,Z5208,Z503,Z503⟩,⟨Z1396,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1396,Z1396⟩,⟨(R u45 Z2386 45),(R Z7502 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3508⟩,⟨⟨Z671,Z5489,Z671,Z671⟩,⟨(R u93 Z1527 93),Z6564,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2579 49),(R Z7729 u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4668 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R Z5769 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1833 44),Z6948,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u103 Z341 103),Z5041,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1287 93),Z6062,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2232,(R (R Z7409 u16 16) u80 80),Z2232,Z2232⟩,(R Z3259 u128 128)⟩,⟨⟨Z539,Z5246,Z539,Z539⟩,⟨(R u20 Z1421 20),(R (R Z6344 u16 16) u80 80),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R Z2459 u16 16),(R Z7556 u128 128),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3572⟩,⟨⟨(R Z748 u16 16),Z5537,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1568 29),(R Z6700 u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2617 113),Z3855⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4911 u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1133,Z5849,Z1133,Z1133⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z7077 u16 16) u80 80),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z429,Z5098,Z429,Z429⟩,⟨Z1345,Z6184,Z1345,Z1345⟩,⟨(R u44 Z2260 44),(R (R (R (R Z7433 u16 16) u24 24) u80 80) u128 128),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3326⟩,⟨⟨Z560,Z5294,Z560,Z560⟩,⟨(R u29 Z1468 29),Z6412,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2512 113),(R Z7604 u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3620⟩,⟨⟨(R u20 Z894 20),(R (R Z5606 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1629 u16 16),Z6796,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R (R Z2759 u38 38) u62 62),(R (R Z4115 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u20 (R u8 Z147 8) 20),(R (R Z4964 u62 62) u126 126),(R u20 (R u8 Z147 8) 20),(R u20 (R u8 Z147 8) 20)⟩,⟨(R Z1171 u24 24),Z5968,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u8 Z2050 8),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R u124 Z3030 124)⟩,⟨⟨Z482,(R Z5150 u100 100),Z482,Z482⟩,⟨Z1369,(R Z6248 u24 24),Z1369,Z1369⟩,⟨(R u109 Z2321 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3434⟩,⟨⟨Z594,Z5432,Z594,Z594⟩,⟨(R u93 Z1491 93),Z6500,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2532 49),(R Z7657 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3729⟩,⟨⟨Z936,(R Z5666 u100 100),Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6828 u24 24) u128 128),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2818,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4507 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1005 20),Z5732,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1815 u100 100),(R Z6862 u128 128),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2851⟩,⟨⟨Z290,Z5007,Z290,Z290⟩,⟨Z1231,Z6018,Z1231,Z1231⟩,⟨(R Z2185 u108 108),Z7343,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z507,Z5215,Z507,Z507⟩,⟨Z1407,(R (R Z6307 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u109 Z2409 109),(R Z7508 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3527⟩,⟨⟨Z696,(R (R Z5497 u62 62) u126 126),Z696,Z696⟩,⟨(R u93 Z1532 93),Z6584,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2589 49),(R Z7740 u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4687 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R Z5774 u100 100),Z1095,Z1095⟩,⟨(R u44 Z1838 44),(R Z6971 u24 24),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z2891 u128 128)⟩,⟨⟨(R u103 Z345 103),(R (R Z5049 u62 62) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1307,Z6102,Z1307,Z1307⟩,⟨(R Z2238 u108 108),(R (R Z7413 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3272⟩,⟨⟨Z545,(R (R Z5256 u62 62) u126 126),Z545,Z545⟩,⟨(R u20 Z1430 20),Z6350,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R Z7569 u24 24),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3589⟩,⟨⟨(R Z773 u80 80),Z5567,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u124 Z2659 124),Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4925,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1140,Z5856,Z1140,Z1140⟩,⟨(R u103 Z2013 103),Z7101,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u65 Z446 65),Z5111,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,Z6196,Z1350,Z1350⟩,⟨(R u45 Z2297 45),(R (R Z7440 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3339⟩,⟨⟨Z564,(R (R Z5301 u62 62) u126 126),Z564,Z564⟩,⟨(R u29 Z1473 29),Z6440,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2516 113),(R Z7634 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3637⟩,⟨⟨Z901,(R (R (R Z5615 u62 62) u100 100) u126 126),Z901,Z901⟩,⟨Z1637,Z6807,Z1637,Z1637⟩,(R u102 Z2772 102),Z4142⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4974,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1177,Z5977,Z1177,Z1177⟩,⟨Z2083,Z7221,Z2083,Z2083⟩,(R u124 Z3034 124)⟩,⟨⟨Z488,(R (R (R Z5155 u62 62) u100 100) u126 126),Z488,Z488⟩,⟨Z1380,Z6276,Z1380,Z1380⟩,⟨Z2329,(R (R (R Z7478 u16 16) u80 80) u128 128),Z2329,Z2329⟩,Z3455⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5447,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),Z6520,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2552 113),(R (R Z7686 u24 24) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3739⟩,⟨⟨Z962,(R Z5671 u100 100),Z962,Z962⟩,⟨Z1736,Z6834,Z1736,Z1736⟩,Z2822,(R (R Z4362 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4546 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u20 Z1012 20) u24 24),Z5737,(R (R u20 Z1012 20) u24 24),(R (R u20 Z1012 20) u24 24)⟩,⟨Z1822,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1822,Z1822⟩,Z2870⟩,⟨⟨(R Z294 u72 72),(R Z5014 u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z6028 u128 128),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2189,(R (R Z7400 u16 16) u80 80),Z2189,Z2189⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z511,Z5221,Z511,Z511⟩,⟨Z1411,(R (R Z6316 u16 16) u80 80),Z1411,Z1411⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7519,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3533⟩,⟨⟨(R Z720 u80 80),(R (R Z5508 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1554 29),Z6606,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2603 113),(R Z7795 u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4703 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1118 u24 24),(R Z5782 u100 100),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u102 Z1963 102),Z6984,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u8 Z357 8),Z5060,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1321,Z6114,Z1321,Z1321⟩,⟨(R u44 Z2244 44),(R (R Z7421 u16 16) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3317⟩,⟨⟨Z550,Z5262,Z550,Z550⟩,⟨Z1445,Z6378,Z1445,Z1445⟩,⟨(R u49 Z2502 49),Z7578,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5575 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2682 49),Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4932,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1145,(R (R Z5868 u62 62) u126 126),Z1145,Z1145⟩,⟨(R u103 (R Z2025 u101 101) 103),Z7125,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,Z2999⟩,⟨⟨Z465,Z5122,Z465,Z465⟩,⟨Z1355,Z6216,Z1355,Z1355⟩,⟨(R u45 Z2307 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3395⟩,⟨⟨(R u44 Z574 44),Z5306,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1483 29),(R Z6460 u24 24),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2522,(R Z7639 u24 24),Z2522,Z2522⟩,Z3644⟩,⟨⟨Z927,Z5643,Z927,Z927⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6817 u128 128),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R Z2782 u126 126),Z4194⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z4980,(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1182,Z5986,Z1182,Z1182⟩,⟨(R u109 Z2121 109),Z7245,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3044⟩,⟨⟨Z495,(R (R Z5176 u62 62) u126 126),Z495,Z495⟩,⟨Z1384,Z6286,Z1384,Z1384⟩,⟨(R u109 Z2356 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3462⟩,⟨⟨Z618,Z5457,Z618,Z618⟩,⟨(R u93 Z1499 93),Z6534,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2556 113),(R Z7696 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3759⟩,⟨⟨(R Z984 u84 84),Z5694,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u102 Z1757 102),Z6839,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u103 Z2829 103),(R (R Z4414 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26491 ok26491)
