import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s33147 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 8781442902787499622436) (lf 57349)) (node (lf 15772000427) (lf 963856091828633628) (lf 15772000427) (lf 15772000427)) (node (lf 680003) (lf 9371954890327439704108) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 140754334285892) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740205152082650513412) (lf 10939924520) (lf 828759093828583472) (lf 9740205152082650513412)) (node (lf 62125695688745) (lf 1008911879311720512) (lf 62125695688745) (lf 62125695688745)) (node (lf 1679563) (lf 7379562420672666271798) (lf 1679563) (lf 1679563)) (node (lf 62129856716849) (lf 8707601867903835865096) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 79724190736521) (lf 94568939094056) (lf 1153030369411907652) (lf 79724190736521)) (node (lf 65424767508519) (lf 7379508363183486566428) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038389123694614) (lf 1080973870054113352) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986913369) (lf 6789149493632830849036) (lf 7986913369) (lf 7986913369))) (node (node (lf 103364630315148) (lf 963870381587324982) (lf 103364630315148) (lf 103364630315148)) (node (lf 1548467) (lf 98964368425000) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 138004279754772) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 9076680871163843870740) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3375457) (lf 1071946878650286116) (lf 1335435)) (node (lf 130303739125901) (lf 9664692264) (lf 130303739125901) (lf 130303739125901)) (node (lf 125907840311429) (lf 8855301942174068244526) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449976939) (lf 138004280311896) (lf 7449976939) (lf 7449976939))) (node (node (lf 909820592747806859) (lf 109964250185800) (lf 8707836077074692112432) (lf 909820592747806859)) (node (lf 132504104607917) (lf 117657408553044) (lf 132504104607917) (lf 132504104607917)) (node (lf 112713566560397) (lf 9371864823832450269238) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419314353) (lf 1044931879700398088) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14161207443) (lf 10939760680) (lf 127556637032518) (lf 14161207443)) (node (lf 135802102669463) (lf 7896071240443822080028) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 1008923970718318676) (lf 48934106603593) (lf 48934106603593)) (node (lf 14020088513050138345532) (lf 1153029266142167052) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 303139) (lf 1144019869408149568) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 1144024264971190312) (lf 4094074909) (lf 4094074909)) (node (lf 17181712604) (lf 137999715794980) (lf 17181712604) (lf 17181712604)) (node (lf 3522857) (lf 1062977065341255700) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 1044931881713664038) (lf 11074084997)) (node (lf 26941189316623) (lf 864786795630952494) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430036103) (lf 8855446057362144362542) (lf 14430036103) (lf 14430036103)) (node (lf 132507057873069) (lf 1130538762238869612) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112710479126669) (lf 13087408252) (lf 1044942878038065208) (lf 112710479126669)) (node (lf 16308953267) (lf 810733698323644444) (lf 16308953267) (lf 16308953267)) (node (lf 130855441318030) (lf 7896125303430559924288) (lf 130855441318030) (lf 130855441318030)) (node (lf 68727329415253) (lf 8707745983091911983112) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14429642899) (lf 1008900880973979692) (lf 129757942218832) (lf 14429642899)) (node (lf 35737953558569) (lf 963856087936303132) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159866687688) (lf 1130500272620437512) (lf 123159866687688) (lf 123159866687688)) (node (lf 141303419248833) (lf 1153018271159943182) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1026919682631049378) (lf 112161125793868) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8523341879) (lf 7895990184446622285868) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 1130533259983028262) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 9076626829067826954262) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 972868784883367974) (lf 4764852231)) (node (lf 131403519221903) (lf 1080962876280012852) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147973) (lf 8265042163909842763828) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194347) (lf 7231790284410349322248) (lf 16175194347) (lf 16175194347))) (node (node (lf 148437156880394) (lf 918820090991370268) (lf 1062977067757174840) (lf 148437156880394)) (node (lf 99517816152213) (lf 774704903452196892) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 9371954901322555981888) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 9002983960264349253640) (lf 8523800631) (lf 8523800631))) (node (node (lf 466965) (lf 1144021519413788718) (lf 1071986469256413292) (lf 466965)) (node (lf 106115288719541) (lf 918828887084204072) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 1130511268005314572) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 7969741118750436147220) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174565) (lf 123153624596547) (lf 31338833174565) (lf 31338833174565)) (node (lf 11806208975238779568176) (lf 864785694777147436) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 1130512370469748792) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 6494001601647080685604) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286731) (lf 3391829) (lf 828752496758816804) (lf 286731)) (node (lf 26941055082509) (lf 1144000076923781148) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 8855247898978539700270) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 1130533262130511942) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 95668451541038) (lf 8781478938181588418608) (lf 900799099506311300)) (node (lf 62126769446957) (lf 918844284810657864) (lf 62126769446957) (lf 62126769446957)) (node (lf 1679437) (lf 8855301946572114755638) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510795824) (lf 1153011673687425032) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 792713258540826760) (lf 105564055535656) (lf 1098986069003206724) (lf 792713258540826760)) (node (lf 93694038668630720082395158) (lf 7084369465202851627036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 1008918473160163404) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716105818200) (lf 7969786150348663422988) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 990895282651824268) (lf 918839882200670272) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1564843) (lf 963870381587218472) (lf 1564843) (lf 1564843)) (node (lf 123160135041180) (lf 1130538756333289492) (lf 123160135041180) (lf 123160135041180)) (node (lf 3178789) (lf 9076689878363098628116) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 1044953871812329508) (lf 7158066364012550996100)) (node (lf 103915728511117) (lf 819749699845537836) (lf 103915728511117) (lf 103915728511117)) (node (lf 1026930679425286276) (lf 900815588623450158) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943787) (lf 1130534362850115672) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797121271134789642) (lf 10939924564) (lf 1062977067220303920) (lf 9887797121271134789642)) (node (lf 1080969475564880044) (lf 139647641436244) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1062970472097464516) (lf 8855446061760190873654) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1153054011731804336) (lf 7305739390291907379208) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 5704491029) (lf 810742501865848876) (lf 140750776565830) (lf 5704491029)) (node (lf 105015642742935) (lf 9371810766343270563868) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 1144046255204073556) (lf 6510288983) (lf 6510288983)) (node (lf 14093884496544902529086) (lf 1071933684510752780) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1368227) (lf 109956800512067) (lf 1368227) (lf 1368227)) (node (lf 8389107741) (lf 1080976068271767592) (lf 8389107741) (lf 8389107741)) (node (lf 876647) (lf 1130534359360454692) (lf 876647) (lf 876647)) (node (lf 3506477) (lf 9003074038853966594068) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 7231952430489609371686) (lf 13221601413)) (node (lf 61026049777679) (lf 963865987433283630) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166964805) (lf 7084369478396991160372) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080994218402152652) (lf 1130538762775740532) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 112711552835717) (lf 89620666974236) (lf 1153029269094957112) (lf 112711552835717)) (node (lf 31339638579237) (lf 918820090991149084) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192777) (lf 9371864829330008408128) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852433461) (lf 7969885227341442498568) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145159) (lf 94566322036780) (lf 17181769808) (lf 118209782145159)) (node (lf 3825655849) (lf 8265105201110486532124) (lf 3825655849) (lf 3825655849)) (node (lf 123159866687688) (lf 1130512367248523272) (lf 123159866687688) (lf 123159866687688)) (node (lf 1157564758318907584) (lf 1108013061212389390) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1368103) (lf 117653516222531) (lf 1368103) (lf 1368103)) (node (lf 1581247) (lf 810742496564248620) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 140754334040102) (lf 1990819) (lf 1990819)) (node (lf 3391803) (lf 1044943975268007958) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9002983976757023670310) (lf 9597689991)) (node (lf 131403384938639) (lf 900819990696493110) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147913) (lf 8265060178308352278580) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114734831) (lf 1044916486537379848) (lf 17114734831) (lf 17114734831))) (node (node (lf 9731956871) (lf 963859940924637212) (lf 9076861034940148318264) (lf 9731956871)) (node (lf 134702591025317) (lf 774704906136551452) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762089264516544363790356) (lf 918844280784126024) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 65427854778423) (lf 1108013060809736200) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 466953) (lf 98961684193332) (lf 1108019664321953908) (lf 466953)) (node (lf 12416630964) (lf 819750793317302312) (lf 12416630964) (lf 12416630964)) (node (lf 2056395) (lf 138004279689228) (lf 2056395) (lf 2056395)) (node (lf 3227913) (lf 9002803822876323872788) (lf 3227913) (lf 3227913))) (node (node (lf 31338833174537) (lf 131954482577520) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115557171377) (lf 8265042159511796252716) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547845) (lf 1130533261190987832) (lf 16443547845) (lf 16443547845)) (node (lf 3227975) (lf 1044926384021225508) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1153022670682914852) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 100065222246440) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 46734412128261) (lf 7896026214343152943150) (lf 46734412128261) (lf 46734412128261)) (node (lf 132506789404873) (lf 140754334302278) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 109960827576452) (lf 98965710725172) (lf 7969876242132420296752) (lf 109960827576452)) (node (lf 11216124835161333661736) (lf 109960827469896) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 44535388872717) (lf 7896107283534492270646) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419363565) (lf 747672310303211528) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 96766755192968) (lf 112161125400616) (lf 8781623064364780814404) (lf 96766755192968)) (node (lf 93696104730989123407757334) (lf 7896026204447548293148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 8265105227498765598796) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 1153018271025725452) (lf 1024123) (lf 1024123))) (node (node (lf 1556630) (lf 1008911876090232867) (lf 1556630) (lf 1556630)) (node (lf 2056363) (lf 1008911876090232872) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 138004279771158) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 1062930883168305172) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3228003) (lf 1108013062688784420) (lf 2483101701)) (node (lf 130303739076749) (lf 94567664353324) (lf 130303739076749) (lf 130303739076749)) (node (lf 12027664485213765386246) (lf 918829987132964910) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129722712141) (lf 129757942218779) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 112709673787531) (lf 123156242235488) (lf 140753059053616) (lf 112709673787531)) (node (lf 1080969475564863632) (lf 1144031962760986710) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1062970472097415308) (lf 7527172407557188288576) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577896691) (lf 8707691939896383438856) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733704834072708) (lf 878307491996762156) (lf 1108013064970485830) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 900805695703154716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 1080987064193646688) (lf 6510288981) (lf 6510288981)) (node (lf 141304358953199) (lf 1062977064804384780) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 55528357437477) (lf 109959484866627) (lf 55528357437477) (lf 55528357437477)) (node (lf 12685058221) (lf 131948912214056) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1130500274633703462) (lf 1925349) (lf 1925349)) (node (lf 3440943) (lf 1153056754470141972) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 9076626837863919976486) (lf 7231862348606289805445)) (node (lf 91277957943850287122169870) (lf 1144009972528431150) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933166964745) (lf 7379562419573154644020) (lf 48933166964745) (lf 48933166964745)) (node (lf 1067481769849749676) (lf 630578719991365640) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7527046280383705464964) (lf 783712101566103580) (lf 1098979471933440056) (lf 7527046280383705464964)) (node (lf 64325255864357) (lf 85770228793372) (lf 64325255864357) (lf 64325255864357)) (node (lf 1513271053890756680) (lf 105561438453824) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 134706416615604) (lf 1153030365385375752) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3825393685) (lf 819750800632234030) (lf 140753326932048) (lf 3825393685)) (node (lf 4362543157) (lf 1008892086760243228) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 138004279656456) (lf 761931) (lf 761931)) (node (lf 3187075) (lf 6493992585651732906004) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120682653817520134) (lf 8322187331) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325175) (lf 7379517379178834346028) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 138000521101360) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 140747555340310) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134610055) (lf 3441023) (lf 1071984265803972646) (lf 10134610055)) (node (lf 8781505959783715651726) (lf 1008906381753581622) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107668906121) (lf 1080962874132299828) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943791) (lf 7305586267904576503816) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745239183) (lf 1080953531236483100) (lf 1153055657374416952) (lf 11745239183)) (node (lf 6936804533563976614036) (lf 7379481341585722294300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 963880277192114248) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310323383) (lf 1153052355618258952) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 237595) (lf 1008905279020490804) (lf 1153052362329145452) (lf 237595)) (node (lf 499763) (lf 1008901980485435432) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 140754333827084) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 1044936278552281108) (lf 3195149) (lf 3195149))) (node (node (lf 31339370061833) (lf 774704907478728732) (lf 31339370061833) (lf 31339370061833)) (node (lf 869299194305118384) (lf 8265060173910305767468) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7986864231) (lf 891820483057057819) (lf 7986864231) (lf 7986864231)) (node (lf 3490121) (lf 1153012775078117412) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1044943976207532068) (lf 1204359)) (node (lf 97318390292621) (lf 9664364584) (lf 97318390292621) (lf 97318390292621)) (node (lf 97926681115943859833552900) (lf 7527136368864564609070) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1080992019110461640) (lf 138004682096720) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624254603) (lf 105562780491840) (lf 972874282441506864) (lf 13624254603)) (node (lf 106114751783057) (lf 1008918476381487180) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344237589254090412032012) (lf 9371846809433940754486) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 141303419363505) (lf 9002758780282980319240) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10134659219) (lf 117658683621416) (lf 140753059217476) (lf 10134659219)) (node (lf 105015777091751) (lf 9371765730346996776988) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108004270018969750) (lf 1008918475039309900) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2056427) (lf 9076626823570268815372) (lf 2056427) (lf 2056427))) (node (node (lf 794653) (lf 1080969471201927232) (lf 794653) (lf 794653)) (node (lf 4362575917) (lf 109956800512040) (lf 4362575917) (lf 4362575917)) (node (lf 141302345474265) (lf 1130494776941264932) (lf 141302345474265) (lf 141302345474265)) (node (lf 3309863) (lf 1044953870738587668) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 1153052357497307172) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 94567664681004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430052551) (lf 918829989817319470) (lf 14430052551) (lf 14430052551)) (node (lf 62129722466349) (lf 138005219967094) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 86321394720901) (lf 131951059927107) (lf 1153055656837546032) (lf 86321394720901)) (node (lf 12282405043) (lf 131951060025456) (lf 12282405043) (lf 12282405043)) (node (lf 15973564614) (lf 8855337980866691924032) (lf 15973564614) (lf 15973564614)) (node (lf 16577880243) (lf 7305793433487435923464) (lf 16577880243) (lf 16577880243))) (node (node (lf 98966516703364) (lf 94563637682220) (lf 127557845057616) (lf 98966516703364)) (node (lf 35737953558581) (lf 8265060165114212745244) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288969) (lf 1130480481410842632) (lf 6510288969) (lf 6510288969)) (node (lf 1148555360443678910) (lf 1153051256375050252) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88255274414894044026257412) (lf 963882476215304259) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 123153624596520) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 1130512369261789222) (lf 1925351) (lf 1925351)) (node (lf 3244337) (lf 1153011674626949142) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 7969876236634862157862) (lf 2617319431)) (node (lf 105015240155303) (lf 918833289694380084) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933703852041) (lf 8855301945472603127860) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324271) (lf 1152999579059339272) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1171471) (lf 864776894657355804) (lf 8707836081472738623544) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 6715389547731715719196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 963875881695756352) (lf 14430134419) (lf 14430134419)) (node (lf 16443539636) (lf 1098953083654373384) (lf 16443539636) (lf 16443539636))) (node (node (lf 729111) (lf 1008901984982138926) (lf 1108013066178445400) (lf 729111)) (node (lf 4362543145) (lf 810742494416699432) (lf 4362543145) (lf 4362543145)) (node (lf 778267) (lf 1130484879725854732) (lf 778267) (lf 778267)) (node (lf 3350935) (lf 1153011674492731412) (lf 3350935) (lf 3350935))) (node (node (lf 1035923583015338118) (lf 117656066375747) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1581121) (lf 7527136367765052981292) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1130534360165761072) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 140753058840598) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 89620667826204) (lf 1153051258119880742) (lf 13355901063)) (node (lf 26941189365801) (lf 900825488254632000) (lf 26941189365801) (lf 26941189365801)) (node (lf 1044953874296258696) (lf 1008905280899776564) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9372026984762366017710) (lf 6789140484234552836104) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11745222791) (lf 107212853706780) (lf 1044943978355015748) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 8264925057125391384604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103366625961301253300994070) (lf 8265105225299742343240) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144050111280234678) (lf 6493992581253686394892) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1946329101) (lf 98964368547892) (lf 1153056760912593012) (lf 1946329101)) (node (lf 516123) (lf 900818886352863272) (lf 516123) (lf 516123)) (node (lf 8389369941) (lf 1130494775867523092) (lf 8389369941) (lf 8389369941)) (node (lf 3244303) (lf 7305793440084505690132) (lf 3244303) (lf 3244303))) (node (node (lf 1400875) (lf 864776900026302492) (lf 1400875) (lf 1400875)) (node (lf 1153027620096901296) (lf 1008900880974118956) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7986798631) (lf 138004280148036) (lf 7986798631) (lf 7986798631)) (node (lf 3440973) (lf 792723699739787300) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 9002803831672416895012) (lf 90117)) (node (lf 8633859947400709554314) (lf 1008892088102420508) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1614019) (lf 7084360467899201519662) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 138001997496390) (lf 15638257831) (lf 15638257831))) (node (node (lf 110510650499207) (lf 94568939913260) (lf 7969822198936891752496) (lf 110510650499207)) (node (lf 62126769446959) (lf 1080969473349779520) (lf 62126769446959) (lf 62126769446959)) (node (lf 1925323) (lf 7527136373262611120182) (lf 1925323) (lf 1925323)) (node (lf 62129722499121) (lf 8781388844198808289288) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 97316511015053) (lf 95668450738216) (lf 972885277557784644) (lf 97316511015053)) (node (lf 65424767508503) (lf 7527082315773431414812) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 9372026963314640552008) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913337) (lf 1153012773467504652) (lf 7986913337) (lf 7986913337))) (node (node (lf 120956816359564) (lf 1008906378532118582) (lf 120956816359564) (lf 120956816359564)) (node (lf 1548459) (lf 864791188308672552) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 1130533258775068692) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 1153029266679037972) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1098968476817162276) (lf 1597579)) (node (lf 103915728511141) (lf 139647641436200) (lf 103915728511141) (lf 103915728511141)) (node (lf 1026932878649893058) (lf 864786794288775214) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040960235) (lf 1062968266563715099) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 112161125957708) (lf 9002983982254581809200) (lf 1155085)) (node (lf 132503030833297) (lf 123154966773844) (lf 132503030833297) (lf 132503030833297)) (node (lf 130306960629957) (lf 1008906378532257846) (lf 130306960629957) (lf 130306960629957)) (node (lf 1153054011731837160) (lf 9002803816279254106120) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 945853788350218387) (lf 13087244328) (lf 1062958370958999622) (lf 945853788350218387)) (node (lf 100617327796375) (lf 8265006121918684200988) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401685) (lf 1080987063388209236) (lf 5973401685) (lf 5973401685)) (node (lf 114852565098911132447113276) (lf 972854491232206860) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 319523) (lf 1144019866924638272) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 112155823800360) (lf 8389107765) (lf 8389107765)) (node (lf 17181712600) (lf 1130522264732368932) (lf 17181712600) (lf 17181712600)) (node (lf 3375405) (lf 1099005862360285204) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 8707655927592038826022) (lf 13221568645)) (node (lf 61026184060967) (lf 900815592649981998) (lf 61026184060967) (lf 61026184060967)) (node (lf 8486466154191170060422) (lf 1008901982364893230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057823949) (lf 140754334613612) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552868493) (lf 139648916652158) (lf 8707746009480191049784) (lf 112711552868493)) (node (lf 16308920467) (lf 819740897712603164) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 8265060184905422045248) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329415221) (lf 9002893888271801679880) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12282159239) (lf 1080958479508570156) (lf 130857453862992) (lf 12282159239)) (node (lf 4362543159) (lf 1008892084881096732) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687688) (lf 882780298318929928) (lf 123159866687688) (lf 123159866687688)) (node (lf 141304291786976) (lf 7969876223440722624526) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 1026915284114751620) (lf 112158508154947) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8523341871) (lf 8264925065921484406828) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 1130534359494672422) (lf 1925315) (lf 1925315)) (node (lf 3473719) (lf 1044942875756363798) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2617434119) (lf 3441021) (lf 127554489548838) (lf 2617434119)) (node (lf 96218744414351) (lf 98965711192116) (lf 96218744414351) (lf 96218744414351)) (node (lf 110514274869385) (lf 900818889842688052) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192090799) (lf 7305577260705321746440) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 148437156880390) (lf 89620667334684) (lf 1108013064030961720) (lf 148437156880390)) (node (lf 103916265447589) (lf 7895981168451274506268) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610133) (lf 1080969472007602240) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 1153040260990173192) (lf 7986667575) (lf 7986667575))) (node (node (lf 729109) (lf 864790088998453300) (lf 1108015266275442796) (lf 729109)) (node (lf 105565532897460) (lf 1008900880973791272) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056413) (lf 1130512367516958732) (lf 2056413) (lf 2056413)) (node (lf 3383707) (lf 1153012774004375572) (lf 3383707) (lf 3383707))) (node (node (lf 22542605918217) (lf 1144037459110920259) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691389105) (lf 9371810775139363586092) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443613413) (lf 138001057972280) (lf 16443613413) (lf 16443613413)) (node (lf 3342661) (lf 6789149506826970382372) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 1044936279626022948) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 94567664025640) (lf 59926672416805) (lf 59926672416805)) (node (lf 1613893) (lf 7084369475098456277038) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 1130534361642156102) (lf 16577781959) (lf 16577781959))) (node (node (lf 900799099506311300) (lf 95667175841838) (lf 9002839867066505691184) (lf 900799099506311300)) (node (lf 62126769446953) (lf 109960827142216) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535388921925) (lf 864791192335286326) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792661942320) (lf 6789149491433807593480) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 79724123619464) (lf 109962102112296) (lf 140750642348100) (lf 79724123619464)) (node (lf 93696104730989123407855654) (lf 7379517370382741323804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 1080976068271833164) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338862694456) (lf 8707655913298387664908) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12819030159) (lf 105564055699520) (lf 12819030159) (lf 12819030159)) (node (lf 2056383) (lf 1008906378532012072) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 140754333892628) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 1153030366190682132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3514795) (lf 9002983975657512042532) (lf 1089541)) (node (lf 130304812916909) (lf 864785696119324716) (lf 130304812916909) (lf 130304812916909)) (node (lf 1026932878448541828) (lf 8265042160611307880494) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772246187) (lf 1130537661385048152) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887797121271134789636) (lf 9664364611) (lf 1071984266475061296) (lf 9887797121271134789636)) (node (lf 1080961229026328720) (lf 1008923973939626070) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 990904631520952460) (lf 1008906380411404342) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1153054011597586608) (lf 828737103596027912) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 5704687637) (lf 819749701120606252) (lf 1044953874094030918) (lf 5704687637)) (node (lf 135802505322663) (lf 900805693018800156) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 8855446079352376918102) (lf 5973401673) (lf 5973401673)) (node (lf 14093884496544902398014) (lf 1044953870201716748) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1400995) (lf 963880282359513160) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 112158508154920) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 1130537657895387172) (lf 843843) (lf 843843)) (node (lf 3522861) (lf 9076861015148939018260) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 1044936279760240678) (lf 11074183301)) (node (lf 91276186993368266130636814) (lf 1008901983707070510) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 40136939708425) (lf 819754093865517108) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994218402152620) (lf 140754334679156) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 112711552966797) (lf 774708756574732316) (lf 9002902921859335503928) (lf 112711552966797)) (node (lf 64325255864371) (lf 85767544438812) (lf 64325255864371) (lf 64325255864371)) (node (lf 1513262256791060552) (lf 963875879145603136) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68727329300533) (lf 1044943974328483848) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 963870385950048390) (lf 107213927448620) (lf 1071986461069115472) (lf 963870385950048390)) (node (lf 466999) (lf 963856090486456348) (lf 466999) (lf 466999)) (node (lf 15034163400) (lf 137997836746760) (lf 15034163400) (lf 15034163400)) (node (lf 1157564758318907584) (lf 9076861011850404134926) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 30239724216359) (lf 123151745450051) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114341567) (lf 8264952087519248678956) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 1130504673351368752) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522875) (lf 1153030366324899862) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 9076770953051996094502) (lf 10134560903)) (node (lf 7010555477762724118670) (lf 918834389206007862) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668906181) (lf 918833288352202804) (lf 128107668906181) (lf 128107668906181)) (node (lf 140203907735727) (lf 8707529810309797806088) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9731956871) (lf 963856087936163868) (lf 1153051259327840312) (lf 9731956871)) (node (lf 134702591025301) (lf 9371720694350722990108) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 8265060189303468556360) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310421719) (lf 140753058725896) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 729097) (lf 963869287243235380) (lf 140753864818804) (lf 729097)) (node (lf 12886417590) (lf 900815587817930792) (lf 12886417590) (lf 12886417590)) (node (lf 137453719142602) (lf 1130533258238197772) (lf 137453719142602) (lf 137453719142602)) (node (lf 3293449) (lf 9076590799171296296980) (lf 3293449) (lf 3293449))) (node (node (lf 31339370061861) (lf 1144046255204073539) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197728441) (lf 900814491796176940) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 1130534360702631992) (lf 16443547813) (lf 16443547813)) (node (lf 3293511) (lf 8707610890496253411364) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 882795692287361060) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 105562780467240) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926681115943860034904130) (lf 8264961095818015064110) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 132506789388489) (lf 138003205521488) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1006739467) (lf 100066498052150) (lf 1044942877501194288) (lf 1006739467)) (node (lf 106114751783085) (lf 1144024266179592264) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162573) (lf 8265042165009354391606) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192107185) (lf 7969741112153366380552) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 96766755176584) (lf 112163272884264) (lf 9002983993249698086980) (lf 96766755176584)) (node (lf 101717107957927) (lf 8264961085922410414108) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108004270019068102) (lf 963882478765523020) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1040507) (lf 7231952416195958210572) (lf 1040507) (lf 1040507))) (node (node (lf 1556622) (lf 1008911880586788928) (lf 1556622) (lf 1556622)) (node (lf 1126004373065187498) (lf 105561438289960) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510338129) (lf 1130533258909286422) (lf 6510338129) (lf 6510338129)) (node (lf 3162407) (lf 1098959680724140052) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 140753058955300) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 963864887921655852) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12027736542807803314182) (lf 7896125293534955274286) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129722662989) (lf 138004548878444) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 95118293049483) (lf 123154966773827) (lf 9076861030542101807152) (lf 95118293049483)) (node (lf 1466419) (lf 1080987065535823968) (lf 1466419) (lf 1466419)) (node (lf 13624729743) (lf 900825484228100160) (lf 13624729743) (lf 13624729743)) (node (lf 16443662547) (lf 9002839845076273135624) (lf 16443662547) (lf 16443662547))) (node (node (lf 85771907383428) (lf 918828892922937388) (lf 140753059233862) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 9371846795140289593372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 9372026976508780085344) (lf 5973385289) (lf 5973385289)) (node (lf 141304358887615) (lf 140753058758668) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88253503491431971867082756) (lf 1144024264971190339) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685058205) (lf 8322187304) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 828753594659684379) (lf 1990885) (lf 1990885)) (node (lf 3457327) (lf 6493992586751244533782) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1153022670817132582) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 819754097892048948) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933703852101) (lf 7527136372163099492404) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080994217999302828) (lf 7969624018563054534664) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7527046286980976582794) (lf 878297595318222876) (lf 1107986671322398776) (lf 7527046286980976582794)) (node (lf 64325255864341) (lf 1144000075715117084) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 1144019866924777536) (lf 1728595) (lf 1728595)) (node (lf 16443654324) (lf 972852292208951304) (lf 16443654324) (lf 16443654324))) (node (node (lf 5972877333) (lf 864786796906020910) (lf 140753863868496) (lf 5972877333)) (node (lf 3825639465) (lf 9371954881531346681884) (lf 3825639465) (lf 3825639465)) (node (lf 761883) (lf 1130533257969762312) (lf 761883) (lf 761883)) (node (lf 3227907) (lf 738671708118220820) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120685952352403462) (lf 139646433132611) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564847) (lf 7527091331768779194412) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 1130522265537675312) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 1044953870872805398) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208351879) (lf 3473791) (lf 1108013062823002150) (lf 11208351879)) (node (lf 8781505959783715618958) (lf 1080963975791640630) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1044953874296258756) (lf 1144013269855010868) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 17114718439) (lf 1044917586049024008) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745222795) (lf 1080949679992627228) (lf 1153056756886061112) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 7527055294175667142684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 1008916274136907848) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310192311) (lf 1153056753664835592) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 221203) (lf 1080962877555081268) (lf 9076897092324469669996) (lf 221203)) (node (lf 499739) (lf 95665833492520) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 137998239399950) (lf 8389402717) (lf 8389402717)) (node (lf 3244301) (lf 8707691946493453205524) (lf 3244301) (lf 3244301))) (node (node (lf 89462576903014139050622984) (lf 783712106733486108) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1153027620231151800) (lf 8855355984270085161004) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 1130512371275055172) (lf 7449927751) (lf 7449927751)) (node (lf 3539273) (lf 6789194542823244169252) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 972867685371740196) (lf 1335431)) (node (lf 130304007577771) (lf 117657408553000) (lf 130304007577771) (lf 130304007577771)) (node (lf 125907840344261) (lf 864786791604420654) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108541542600) (lf 138005084799056) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476787339) (lf 107215269789760) (lf 127555160637488) (lf 11476787339)) (node (lf 132504104607919) (lf 1080976070419546188) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827939109294114947084) (lf 7896125297933001785398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303419347177) (lf 1153012773199069192) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013707411) (lf 123156241842216) (lf 9076861041537218084932) (lf 12013707411)) (node (lf 105015777091735) (lf 7379562406379015110684) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108003719927611542) (lf 9371954907919625748556) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020088513050675347548) (lf 1153022669072302092) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6510092317) (lf 105564056027200) (lf 6510092317) (lf 6510092317)) (node (lf 4362575901) (lf 963880277192015912) (lf 4362575901) (lf 4362575901)) (node (lf 140752589652184) (lf 1130500274499485732) (lf 140752589652184) (lf 140752589652184)) (node (lf 3326247) (lf 8707836061681529323540) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 1153055656032239652) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 1144008873016803372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15503794375) (lf 1008901980485746734) (lf 15503794375) (lf 15503794375)) (node (lf 68726792233005) (lf 17181925608) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95117487743109) (lf 131954482741360) (lf 1153056756349190192) (lf 95117487743109)) (node (lf 12148170899) (lf 1144046256412147824) (lf 12148170899) (lf 12148170899)) (node (lf 13557612686) (lf 900825486912454720) (lf 13557612686) (lf 13557612686)) (node (lf 9224480056519836713138) (lf 882780299124572168) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 963864889196724268) (lf 1062968266563715152) (lf 1237015)) (node (lf 31339772813353) (lf 8855355975473992138780) (lf 31339772813353) (lf 31339772813353)) (node (lf 794713) (lf 1130484879457419272) (lf 794713) (lf 794713)) (node (lf 141304358904033) (lf 6493992582353198022670) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 99517413499013) (lf 1008918473160097859) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 1144037459110920232) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 137999850012710) (lf 1990887) (lf 1990887)) (node (lf 3391797) (lf 7305658333195195957270) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 1044942876830105638) (lf 4764803079)) (node (lf 97318524477583) (lf 98965710864436) (lf 97318524477583) (lf 97318524477583)) (node (lf 12101460473106039095364) (lf 864790092823658548) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826438291503) (lf 6051198663690790535176) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1215997189164187654) (lf 864780749122306076) (lf 9002983986652628320312) (lf 1215997189164187654)) (node (lf 93091568025198314593222676) (lf 7084324429206577840156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309182611) (lf 9371909865326282195008) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 140746615816200) (lf 2023543) (lf 2023543))) (node (node (lf 3825393673) (lf 1008901980485607470) (lf 140753059381336) (lf 3825393673)) (node (lf 4362543145) (lf 819749693805658152) (lf 4362543145) (lf 4362543145)) (node (lf 680011) (lf 1130493675819008012) (lf 680011) (lf 680011)) (node (lf 3449251) (lf 6789149498030877360148) (lf 3449251) (lf 3449251))) (node (node (lf 1035927981061849222) (lf 1144031961552699459) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592313) (lf 864785692092792876) (lf 4362592313) (lf 4362592313)) (node (lf 15906709733) (lf 1130537658700693552) (lf 15906709733) (lf 15906709733)) (node (lf 3178821) (lf 9076861016248450646038) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 85771571191836) (lf 1153052357631524902) (lf 13356032135)) (node (lf 35737416622125) (lf 918839886764146752) (lf 35737416622125) (lf 35737416622125)) (node (lf 1044953874296242312) (lf 9371954894725486215220) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1974385) (lf 738665111048454152) (lf 1974385) (lf 1974385))) (node (node (lf 1171591) (lf 1144003926019784732) (lf 8707755023276515573828) (lf 1171591)) (node (lf 9002857885867424645268) (lf 783712105391308828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 8855446071655795523656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1112522164304265398) (lf 6789140486433576091660) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85837127663780156267462668) (lf 864791194952532022) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 417835) (lf 918833285130780712) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 1130500273425743892) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 882786896194338836) (lf 3326223) (lf 3326223))) (node (node (lf 3154485291) (lf 900805697045331996) (lf 3154485291) (lf 3154485291)) (node (lf 565315) (lf 1080958476085788716) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1130533261996294212) (lf 6912794663) (lf 6912794663)) (node (lf 3457357) (lf 7969786163542802956324) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 9076590807967389319204) (lf 90119)) (node (lf 1417261) (lf 1080949682140479516) (lf 1417261) (lf 1417261)) (node (lf 1630403) (lf 7896017207143898185774) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 972886377069330459) (lf 16577847527) (lf 16577847527))) (node (node (lf 110510650499205) (lf 94567664214060) (lf 1044936280431329328) (lf 110510650499205)) (node (lf 35737416605737) (lf 105562780958784) (lf 35737416605737) (lf 35737416605737)) (node (lf 1663115) (lf 7896071254737473241142) (lf 1663115) (lf 1663115)) (node (lf 1657386792662171728) (lf 9002749773083725561864) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 97316511015049) (lf 98966985670696) (lf 127556502814788) (lf 97316511015049)) (node (lf 65424633258023) (lf 8264952078723155656732) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415315) (lf 1144024264971616328) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986683961) (lf 6789194529629104635916) (lf 7986683961) (lf 7986683961))) (node (node (lf 120958896808084) (lf 100063880175670) (lf 120958896808084) (lf 120958896808084)) (node (lf 2056381) (lf 900819985864507432) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 1130534358286712852) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 891794095449096212) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3440993) (lf 1107975676206120996) (lf 1335443)) (node (lf 97318390243469) (lf 783720902826508332) (lf 97318390243469) (lf 97318390243469)) (node (lf 918844288368394372) (lf 9371810776238875213870) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906726091) (lf 1062968267570511960) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217805837) (lf 112159850332227) (lf 9076770958549554233392) (lf 42334217805837)) (node (lf 132504104607889) (lf 131951059927124) (lf 132504104607889) (lf 132504104607889)) (node (lf 121509793800333) (lf 1080963973643927606) (lf 121509793800333) (lf 121509793800333)) (node (lf 1085498367919587504) (lf 1153018270757289992) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1220629) (lf 139648916504616) (lf 1098987168514834502) (lf 1220629)) (node (lf 135801968418983) (lf 8855301932278463594524) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401685) (lf 123153624596564) (lf 5973401685) (lf 5973401685)) (node (lf 2089087) (lf 127552744718348) (lf 2089087) (lf 2089087))) (node (node (lf 417827) (lf 1144021520621748288) (lf 417827) (lf 417827)) (node (lf 4094009373) (lf 963882476215304232) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 138004279885860) (lf 843877) (lf 843877)) (node (lf 3391789) (lf 1108013061615042580) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 9002803832771928522790) (lf 10000375941)) (node (lf 61026184060943) (lf 918829991159496750) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646665) (lf 9371954891426951331886) (lf 1646665) (lf 1646665)) (node (lf 132507057823917) (lf 1130538762373087342) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95118293049477) (lf 139647641436227) (lf 9002893914660080746552) (lf 95118293049477)) (node (lf 8929043885775664726162) (lf 864776894657396764) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 8855355995265201438784) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389566549) (lf 1153029265873731592) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429642887) (lf 1080971124496269356) (lf 134155988795472) (lf 14429642887)) (node (lf 4362543159) (lf 1080949679992766492) (lf 4362543159) (lf 4362543159)) (node (lf 15034163414) (lf 1130511267736879112) (lf 15034163414) (lf 15034163414)) (node (lf 141304291786944) (lf 127552878936078) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 1026919682161262724) (lf 112163273277516) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575607) (lf 7084360466799689891884) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 1130537658029604902) (lf 1925283) (lf 1925283)) (node (lf 3522871) (lf 8707745990788493377558) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764917767) (lf 3473789) (lf 140748629082150) (lf 4764917767)) (node (lf 131403384971407) (lf 1144013271063314484) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906183) (lf 9371846808334429126708) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175194343) (lf 666607517010395144) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 85767544659996) (lf 140753059119160) (lf 9731956875)) (node (lf 103916265447573) (lf 8264916049926136627228) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 9372026958916594040896) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975260727) (lf 1062977064535949320) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3825377289) (lf 918833285130903604) (lf 140753327947884) (lf 3825377289)) (node (lf 105565532897460) (lf 1080958476085461032) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728715) (lf 137998105182220) (lf 1728715) (lf 1728715)) (node (lf 3178761) (lf 6789194534027151147028) (lf 3178761) (lf 3178761))) (node (node (lf 31339370061863) (lf 131952335093872) (lf 31339370061863) (lf 31339370061863)) (node (lf 141300197744825) (lf 7527172396562072010796) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 1130522266074546232) (lf 15906676933) (lf 15906676933)) (node (lf 3162439) (lf 747687703466000420) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 8707691955289546227748) (lf 1106053)) (node (lf 59926672416781) (lf 95667175669800) (lf 59926672416781) (lf 59926672416781)) (node (lf 46734412161093) (lf 7379517380278345973806) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 1130537660177088582) (lf 16577781927) (lf 16577781927))) (node (node (lf 109960357789828) (lf 107214061830190) (lf 9076626843361478115376) (lf 109960357789828)) (node (lf 11216124826914795126824) (lf 1008916277358231624) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 59928551710789) (lf 9371810780636921724982) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657386792527724592) (lf 7231871349203642138632) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 792713258540826760) (lf 109964249595944) (lf 1044953873959813188) (lf 792713258540826760)) (node (lf 93696104730989123407855638) (lf 7527091322972686172188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 112158508220492) (lf 135804250415255) (lf 135804250415255)) (node (lf 206716105588792) (lf 9002803818478277361676) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 12751913102) (lf 105558753960000) (lf 12751913102) (lf 12751913102)) (node (lf 1466539) (lf 900825483422728232) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 1130493676490096662) (lf 8523620447) (lf 8523620447)) (node (lf 3227941) (lf 972858889278717972) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3162467) (lf 1153040262869221412) (lf 872488965)) (node (lf 130304007577741) (lf 900814493138354220) (lf 130304007577741) (lf 130304007577741)) (node (lf 1630279) (lf 8855337970971087274030) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 140751984590875) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 13087408212) (lf 1099005864239333424) (lf 86321394720907)) (node (lf 8855301943827497320592) (lf 1080981567977685078) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1062962225558880396) (lf 9371954895824997842998) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1990771) (lf 7969822176946659196936) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626131) (lf 864785697394393132) (lf 1062977068696698950) (lf 99516339626131)) (node (lf 135801968320663) (lf 7896107269240841109532) (lf 135801968320663) (lf 135801968320663)) (node (lf 729175) (lf 1008923972597448790) (lf 729175) (lf 729175)) (node (lf 14093884496544365527102) (lf 8707836057283482812428) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1466531) (lf 963880277192015939) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 1144026463994478632) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 1130538757407031332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359023) (lf 1153051256911921172) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 8707691956389057855526) (lf 13221666949)) (node (lf 91277957943850287122169894) (lf 1080959577745129518) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933703852103) (lf 8264961099116549947444) (lf 48933703852103) (lf 48933703852103)) (node (lf 8855504637150434525356) (lf 140754334695542) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6346382602072256233604) (lf 878296495806578716) (lf 127555697508408) (lf 6346382602072256233604)) (node (lf 64324987412517) (lf 963856087935942684) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513271052884082760) (lf 1008911876090396736) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 68727329169461) (lf 8707754990291166740488) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 188437) (lf 1144008874291871788) (lf 1099008059235991632) (lf 188437)) (node (lf 35737953542185) (lf 9371909845535072895004) (lf 35737953542185) (lf 35737953542185)) (node (lf 778333) (lf 972852292208517128) (lf 778333) (lf 778333)) (node (lf 141303352131776) (lf 1153051256509267982) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 88858040197222780681601030) (lf 131948912214083) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292335) (lf 8855247897879028072492) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 1130511270421233712) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 972859988790345750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 1153040263003439142) (lf 11208302727)) (node (lf 8781505959783715651750) (lf 100065222492214) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119310502109321) (lf 9371864822732938641460) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194287) (lf 9002677715489687502856) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 1008895937198424092) (lf 9003083065844430651448) (lf 11745239183)) (node (lf 103915996881045) (lf 6715398554930970476572) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400518164) (lf 8855355999663247949896) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310421687) (lf 9076861008551869251592) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 729145) (lf 963869282075697204) (lf 140753999036534) (lf 729145)) (node (lf 12886417588) (lf 918829986595848232) (lf 12886417588) (lf 12886417588)) (node (lf 1810525) (lf 1130534357749841932) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 1153018271562596372) (lf 3326217) (lf 3326217))) (node (node (lf 26940786647049) (lf 139646433460291) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197728433) (lf 9371846803936382615596) (lf 141300197728433) (lf 141300197728433)) (node (lf 15369543845) (lf 1130537659237564472) (lf 15369543845) (lf 15369543845)) (node (lf 3342663) (lf 9002758795676143108132) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1044942876695887908) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 109960827043880) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681079912863791333380) (lf 8855256906177794457646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110461640) (lf 16846225488) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9597722763) (lf 100065222352950) (lf 1153029268558086192) (lf 9597722763)) (node (lf 97318524526737) (lf 112159850397772) (lf 97318524526737) (lf 97318524526737)) (node (lf 59928551661581) (lf 8855337975369133785142) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419363561) (lf 1044926382142177288) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1543675923) (lf 10939433000) (lf 1062977068562481220) (lf 1543675923)) (node (lf 101717107957911) (lf 8855256896282189807644) (lf 101717107957911) (lf 101717107957911)) (node (lf 972895731106496662) (lf 9371909871923351961676) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2089211) (lf 828739302619283468) (lf 2089211) (lf 2089211))) (node (node (lf 12751913102) (lf 1008911876090257472) (lf 12751913102) (lf 12751913102)) (node (lf 1548349) (lf 1144019866924613672) (lf 1548349) (lf 1548349)) (node (lf 6510288977) (lf 1130534358420930582) (lf 6510288977) (lf 6510288977)) (node (lf 3211559) (lf 1107966880113098772) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 9076861023945032040484) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 1008900884195442732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 98531217821732469624815622) (lf 8265060175009817395246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930637) (lf 138004683096174) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112710479093899) (lf 123158389719136) (lf 1153051258790969392) (lf 112710479093899)) (node (lf 3691421747) (lf 123154967003232) (lf 3691421747) (lf 3691421747)) (node (lf 16040681615) (lf 7896107289032050409536) (lf 16040681615) (lf 16040681615)) (node (lf 16443662515) (lf 9076626821371245559816) (lf 16443662515) (lf 16443662515))) (node (node (lf 98966516703378) (lf 918841537910636588) (lf 9076861042636729712710) (lf 98966516703378)) (node (lf 9076653868811560468630) (lf 918820091528314908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 1144037459111149664) (lf 5973385289) (lf 5973385289)) (node (lf 1153061709118619838) (lf 9003074034455920082956) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 88255274378863047984037892) (lf 112155823800355) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 1080981565829988392) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 1130504672680280102) (lf 1876163) (lf 1876163)) (node (lf 3178801) (lf 738672807629848598) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1006706695) (lf 3506553) (lf 7305793449980110340134) (lf 1006706695)) (node (lf 97318524510375) (lf 864790094165835828) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535120437257) (lf 864790090139303988) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 1044912088490803208) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 810737553593761820) (lf 140749837041720) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 6420241642551826022428) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 8265105220901695832128) (lf 5839167571) (lf 5839167571)) (node (lf 134706416615604) (lf 127552476282888) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 188425) (lf 878307492130979886) (lf 140753998102608) (lf 188425)) (node (lf 3825639465) (lf 1144000075715805212) (lf 3825639465) (lf 3825639465)) (node (lf 778323) (lf 1130534357481406472) (lf 778323) (lf 778323)) (node (lf 3293443) (lf 8707601874500905631764) (lf 3293443) (lf 3293443))) (node (node (lf 819750800901554310) (lf 1008923970718318659) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 17114325167) (lf 8264961094718503436332) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 138004279984176) (lf 7852564549) (lf 7852564549)) (node (lf 3473729) (lf 1062977065475473430) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 140753058971686) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 100065222819894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 972888033719779464) (lf 8855401024664405458996) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911023) (lf 1153003977105915912) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171595) (lf 89620667662364) (lf 891820483728162884) (lf 1171595)) (node (lf 9002857885867424759956) (lf 783712102706954268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 1080973869248577608) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050111280365782) (lf 9076464693983683182604) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 221195) (lf 1080962874132160564) (lf 1153055660864077932) (lf 221195)) (node (lf 516147) (lf 819754091852234792) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 138004279705614) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 9002839851673342902292) (lf 3162383) (lf 3162383))) (node (node (lf 10920724715757726105608) (lf 810733704497758236) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1153027620231151792) (lf 918828890305691692) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449927719) (lf 138001863278660) (lf 7449927719) (lf 7449927719)) (node (lf 3375437) (lf 7231916400593078714404) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 127554355331108) (lf 1597575)) (node (lf 95119232770189) (lf 123154966773800) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713432342661) (lf 7896071250339426730030) (lf 112713432342661) (lf 112713432342661)) (node (lf 131957033582792) (lf 138005219033168) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13624270987) (lf 109960827043875) (lf 1062946276331094064) (lf 13624270987)) (node (lf 132503030849681) (lf 112159850725452) (lf 132503030849681) (lf 132503030849681)) (node (lf 100344827939107644646129676) (lf 8265060179407863906358) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057856689) (lf 6789194527430081380360) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161191059) (lf 131952334995496) (lf 1153055658179723332) (lf 14161191059)) (node (lf 101717107859607) (lf 7527136358968959959068) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 9372026965513663807564) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347516) (lf 7969876222341210996748) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 794689) (lf 105561438314560) (lf 794689) (lf 794689)) (node (lf 8389140541) (lf 1080973869248479272) (lf 8389140541) (lf 8389140541)) (node (lf 15101296856) (lf 1130511269615927332) (lf 15101296856) (lf 15101296856)) (node (lf 3457321) (lf 9002983966861419020308) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3211631) (lf 6789194543922755797030) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 810743600102408238) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 127008023060679) (lf 1080959575597416494) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016382146554406048989228) (lf 1130534364192292972) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112709673787525) (lf 10939924604) (lf 882806687403638840) (lf 112709673787525)) (node (lf 16308936883) (lf 139647641436284) (lf 16308936883) (lf 16308936883)) (node (lf 15973564558) (lf 9371846814931498893376) (lf 15973564558) (lf 15973564558)) (node (lf 2007157) (lf 7969876220142187741192) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 963864884029186092) (lf 1071975465952673872) (lf 5838921751)) (node (lf 3825655861) (lf 918820094212669468) (lf 3825655861) (lf 3825655861)) (node (lf 729161) (lf 1130493675550572552) (lf 729161) (lf 729161)) (node (lf 141304358904001) (lf 738668409583337486) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 125906229502117) (lf 1080976071694614604) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523358271) (lf 131949717749800) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 1130522264866586662) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 1153012774138593302) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3375485) (lf 891803991053746214) (lf 1543626759)) (node (lf 131403519221927) (lf 963869285968166964) (lf 131403519221927) (lf 131403519221927)) (node (lf 12101460473106039095304) (lf 9371810779537410097204) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 13503521126143666995246) (lf 6493920521460625080328) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 148435076464646) (lf 864776894858919964) (lf 9076770962947600744504) (lf 148435076464646)) (node (lf 101716973740197) (lf 7379472334386467536924) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089988771729391762) (lf 8855446067257749012544) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8523800691) (lf 1044953869933281288) (lf 8523800691) (lf 8523800691))) (node (node (lf 5972877321) (lf 95665833664558) (lf 9076861052532334362712) (lf 5972877321)) (node (lf 532537) (lf 864785690750451752) (lf 532537) (lf 532537)) (node (lf 104576584825608356753915930) (lf 1130494775330652172) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3482023) (lf 7231871355800711905300) (lf 3482023) (lf 3482023))) (node (node (lf 8486322024707295297670) (lf 1080987063388209219) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362575921) (lf 8265006130714777223212) (lf 4362575921) (lf 4362575921)) (node (lf 16443580645) (lf 1130538758212337712) (lf 16443580645) (lf 16443580645)) (node (lf 3195205) (lf 1153051257046138902) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 107212853870620) (lf 1153055656166457382) (lf 1122313)) (node (lf 62125695688749) (lf 105562780631104) (lf 62125695688749) (lf 62125695688749)) (node (lf 7181279307) (lf 1080962874937835572) (lf 7181279307) (lf 7181279307)) (node (lf 62129856946257) (lf 7969732104954111623176) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745222791) (lf 1144000075715338268) (lf 9002902928456405270596) (lf 11745222791)) (node (lf 1499191) (lf 9371729701549977747484) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 1008916276016054344) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1144050110474928310) (lf 738667310071709708) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 103914386137229) (lf 864791188510081078) (lf 103914386137229) (lf 103914386137229)) (node (lf 94905178124558540946620442) (lf 98961684070440) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 1130512368053829652) (lf 8389369933) (lf 8389369933)) (node (lf 3391763) (lf 7969876226739257507860) (lf 3391763) (lf 3391763))) (node (node (lf 11745468587) (lf 918820095554846748) (lf 11745468587) (lf 11745468587)) (node (lf 581699) (lf 8855446056262632734764) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1130534361507938372) (lf 16040927463) (lf 16040927463)) (node (lf 3490125) (lf 1044931881579446308) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286727) (lf 3375445) (lf 1153018272636338212) (lf 286727)) (node (lf 24741897609229) (lf 85771571658780) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663171) (lf 8264952088618760306734) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 138004280164422) (lf 16040911047) (lf 16040911047))) (node (node (lf 79174032212100) (lf 107213927612460) (lf 8707691961886615994416) (lf 79174032212100)) (node (lf 62125695672361) (lf 1144019868133081152) (lf 62125695672361) (lf 62125695672361)) (node (lf 15772246155) (lf 8265006136212335362102) (lf 15772246155) (lf 15772246155)) (node (lf 1657386792662171696) (lf 9076536749378697986056) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 97316510998665) (lf 100066497314856) (lf 1062957271447371844) (lf 97316510998665)) (node (lf 65424633159703) (lf 8855247889082935050268) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 963882476215369804) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852466233) (lf 792710505600253964) (lf 7852466233) (lf 7852466233))) (node (node (lf 120958896808076) (lf 900825483422752832) (lf 120958896808076) (lf 120958896808076)) (node (lf 1564851) (lf 918834384642424872) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 1130537656821645332) (lf 14832738461) (lf 14832738461)) (node (lf 3211553) (lf 1044943975133790228) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3473761) (lf 140748494864420) (lf 1597587)) (node (lf 130304007577765) (lf 810742500590780460) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412634141899923931268) (lf 7527172397661583638574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726059) (lf 1130533263338471512) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797121270128132100) (lf 112163273441356) (lf 1153040263674527792) (lf 9887797121270128132100)) (node (lf 864788446912544912) (lf 9664692308) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886822541) (lf 8265105215404137693238) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153054011731837104) (lf 7231952413996934955016) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3557007381) (lf 783720904101576748) (lf 1107994367903793222) (lf 3557007381)) (node (lf 135801968418967) (lf 864776898684125212) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288983) (lf 1144037459110920276) (lf 6510288983) (lf 6510288983)) (node (lf 14093884496544902529118) (lf 1062926485121794060) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351843) (lf 918844280247222339) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 1008918473160097832) (lf 8389107757) (lf 8389107757)) (node (lf 827459) (lf 1130533259848810532) (lf 827459) (lf 827459)) (node (lf 3457325) (lf 140753058824212) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 1153018272770555942) (lf 11074117765)) (node (lf 61026049810471) (lf 95667175981102) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535120453701) (lf 1144009971320455214) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057627309) (lf 140754334629998) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112710479093893) (lf 139651064135806) (lf 9076680890955053170744) (lf 112710479093893)) (node (lf 1482805) (lf 900805692213231644) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 918839885421969472) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389566517) (lf 891787498379329544) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429905047) (lf 94568939749420) (lf 135255500439632) (lf 14429905047)) (node (lf 3825655849) (lf 1144000075715477532) (lf 3825655849) (lf 3825655849)) (node (lf 14564376776) (lf 891787497707888648) (lf 14564376776) (lf 14564376776)) (node (lf 141304291655872) (lf 1044953870335934478) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 8412526040113556504708) (lf 1144026463994478659) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 7527082324569524437036) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 1130538757541249062) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 1153029266813255702) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3506557) (lf 1044953871946547238) (lf 4765048839)) (node (lf 105015105872015) (lf 864791193677463606) (lf 105015105872015) (lf 105015105872015)) (node (lf 119310502125705) (lf 918833285667848244) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507192058031) (lf 7969660047360073564168) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731956875) (lf 107212853379100) (lf 9003074058645175894072) (lf 9731956875)) (node (lf 101716973625493) (lf 8855211860285916020764) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632900) (lf 1144019866925105216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826975031351) (lf 1099005861554978824) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5972860937) (lf 98966985932852) (lf 140753462165614) (lf 5972860937)) (node (lf 105565532897460) (lf 94566321848360) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056403) (lf 1130522263121756172) (lf 2056403) (lf 2056403)) (node (lf 3211529) (lf 7969786154746709934100) (lf 3211529) (lf 3211529))) (node (node (lf 26940786663433) (lf 131949717749827) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197744817) (lf 900814489111822380) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676901) (lf 138004280049720) (lf 15906676901) (lf 15906676901)) (node (lf 3211591) (lf 7969741127546529169444) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 9002839860469435924516) (lf 1138821)) (node (lf 59926403915789) (lf 98965710602280) (lf 59926403915789) (lf 59926403915789)) (node (lf 55531042086981) (lf 7527091332868290822190) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 1130538759688732742) (lf 15503777959) (lf 15503777959))) (node (node (lf 109960827576454) (lf 98966986424372) (lf 1153022671488221232) (lf 109960827576454)) (node (lf 11216124835161333678120) (lf 1080973871396290632) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 59928820162629) (lf 900819986669961270) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192107241) (lf 7305658325498614562824) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 96766755192972) (lf 112155286634531) (lf 8707836088069808390212) (lf 96766755192972)) (node (lf 93696104703966975552176150) (lf 819740899725983772) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164759) (lf 1144026463994544204) (lf 135804116164759) (lf 135804116164759)) (node (lf 206715971371064) (lf 9076590794773249785868) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 1228942) (lf 963875879145463872) (lf 1228942) (lf 1228942)) (node (lf 2056371) (lf 963875879145439272) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 1130500273559961622) (lf 8523604055) (lf 8523604055)) (node (lf 3309861) (lf 127553281589268) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1062977066414997540) (lf 1409359877)) (node (lf 130304812884133) (lf 918828891647868972) (lf 130304812884133) (lf 130304812884133)) (node (lf 12027736550504451858498) (lf 900815591307804718) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 68727060930667) (lf 140754334449752) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95117487743115) (lf 117657408553027) (lf 1108013063494090800) (lf 95117487743115)) (node (lf 1080969475564880016) (lf 117657408864342) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1062970472097464460) (lf 1080963974449463350) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986913395) (lf 1044936277746974728) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626117) (lf 864785690951942188) (lf 1099005865715728454) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 8265042150715703230492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 9371954913417183887446) (lf 6510288981) (lf 6510288981)) (node (lf 115457101795695841518534718) (lf 9002983962463372509196) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 29140078370853) (lf 1080973869248479299) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559197) (lf 123151745450024) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 140754334023716) (lf 1892581) (lf 1892581)) (node (lf 3408175) (lf 1153055654958497812) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 9002839861568947552294) (lf 13221798021)) (node (lf 91277957880799342247591950) (lf 95667176308782) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535120453641) (lf 8855256909476329340980) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080994218401956012) (lf 7231754255613330292744) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7526974222789667537028) (lf 783715955829489692) (lf 1062950674377605176) (lf 7526974222789667537028)) (node (lf 31339638464533) (lf 1008892084880736284) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513271053890756684) (lf 1080969471202066496) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16443654372) (lf 9002902895471056437256) (lf 16443654372) (lf 16443654372))) (node (node (lf 1543675913) (lf 1144021519279570988) (lf 1108015258624950352) (lf 1543675913)) (node (lf 4362543157) (lf 8855446047466539712540) (lf 4362543157) (lf 4362543157)) (node (lf 761939) (lf 1130522262853320712) (lf 761939) (lf 761939)) (node (lf 3162371) (lf 1153003977911222292) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 10939760724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564855) (lf 810742499248603180) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 1130512369932877872) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 127553415806998) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3408255) (lf 1062977066549215270) (lf 13355786375)) (node (lf 8781442908838841073806) (lf 963870385479794742) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595131529) (lf 1008905279020630068) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718443) (lf 6124994647185017716744) (lf 17114718443) (lf 17114718443))) (node (node (lf 1187983) (lf 1008892084880957468) (lf 9076870042139403075640) (lf 1187983)) (node (lf 134702322458773) (lf 7084333436405832597532) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 9371864833728054919240) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 1153051256106614792) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5973155849) (lf 1008905283517022260) (lf 9076870070726705397868) (lf 5973155849)) (node (lf 516157) (lf 95663149137960) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 1130537656284774412) (lf 6510321749) (lf 6510321749)) (node (lf 3178765) (lf 7969822183543728963604) (lf 3178765) (lf 3178765))) (node (node (lf 31338833158153) (lf 85771570970652) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197695665) (lf 918828887621337132) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 140754334187576) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 9076545771971115532324) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 891802891542118436) (lf 1138823)) (node (lf 97318390292645) (lf 112159850332200) (lf 97318390292645) (lf 97318390292645)) (node (lf 97926681115941660810297348) (lf 9371765740242601426990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131957033582820) (lf 138004547862608) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11476770955) (lf 105564056191040) (lf 1153030368069730352) (lf 11476770955)) (node (lf 132503030849709) (lf 963882480107700300) (lf 132503030849709) (lf 132503030849709)) (node (lf 100344827939109294114947140) (lf 900819989354315830) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192074417) (lf 8707610875103090622472) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 82814444134824463330082835) (lf 13086916648) (lf 1108013064836268100) (lf 82814444134824463330082835)) (node (lf 135802102669491) (lf 819740902410338332) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108004270019068054) (lf 8855446073854818779212) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056435) (lf 8707691942095406694412) (lf 2056435) (lf 2056435))) (node (node (lf 532509) (lf 1080969474624847936) (lf 532509) (lf 532509)) (node (lf 4362575925) (lf 918844280247222312) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 140754333909014) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227943) (lf 140747421122580) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3195245) (lf 1153051257985663012) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 1080958478233501740) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12027736550504384708614) (lf 8855355985369596788782) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930605) (lf 138005085749364) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552835723) (lf 131952335257712) (lf 1153052358302613552) (lf 112711552835723)) (node (lf 7717969971) (lf 1144037460319125600) (lf 7717969971) (lf 7717969971)) (node (lf 16040648847) (lf 8265042170506912530496) (lf 16040648847) (lf 16040648847)) (node (lf 16577880275) (lf 1153022668803866632) (lf 16577880275) (lf 16577880275))) (node (node (lf 98966046916740) (lf 94568939421740) (lf 1153056757825585222) (lf 98966046916740)) (node (lf 1515577) (lf 7896125283639350624284) (lf 1515577) (lf 1515577)) (node (lf 729173) (lf 1144046255204171888) (lf 729173) (lf 729173)) (node (lf 1153061709118554302) (lf 9076861010750892507148) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 88255274414891845003001860) (lf 112155823800387) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 1080987063388209192) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1130511269750145062) (lf 1876131) (lf 1876131)) (node (lf 3211569) (lf 1044925283570057238) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1543577607) (lf 3539321) (lf 882796791798988838) (lf 1543577607)) (node (lf 97318524510351) (lf 900818891184865332) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933166948361) (lf 8265006135112823734324) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574767) (lf 8707493781512778776584) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7527046286980976582788) (lf 819744752848519196) (lf 1044953873154506808) (lf 7527046286980976582788)) (node (lf 93091568025198314593337380) (lf 6641602571436743295004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 8855401031261475225664) (lf 16309215443) (lf 16309215443)) (node (lf 134706416615604) (lf 1062924286098538504) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 466967) (lf 95663149309998) (lf 1062977069904658520) (lf 466967)) (node (lf 466997) (lf 783720896249823272) (lf 466997) (lf 466997)) (node (lf 778315) (lf 140754333794312) (lf 778315) (lf 778315)) (node (lf 3318163) (lf 9002749779680795328532) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981531652258) (lf 1080981565829988419) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 2089151) (lf 8855256905078282829868) (lf 2089151) (lf 2089151)) (node (lf 7852564517) (lf 1130533260654116912) (lf 7852564517) (lf 7852564517)) (node (lf 3522881) (lf 1108013061749260310) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 3539327) (lf 9076861025044543668262) (lf 11208417415)) (node (lf 1450033) (lf 1144014370574942262) (lf 1450033) (lf 1450033)) (node (lf 1044945627757707400) (lf 8855446060660679245876) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17114718383) (lf 6493992579054663139336) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745222795) (lf 85770229014556) (lf 7969885260326791331908) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 7895990175650529263644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 109959484964936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144050111280365750) (lf 1153003977374351372) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1286173) (lf 98966986260532) (lf 1153056760375722092) (lf 1286173)) (node (lf 516139) (lf 864790088797028392) (lf 516139) (lf 516139)) (node (lf 6241820749) (lf 140754333843470) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 9076626827968315326484) (lf 3211535) (lf 3211535))) (node (node (lf 10920724719606218129416) (lf 819740903752515612) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1153027620231119024) (lf 9371864818334892130348) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7986798663) (lf 972885277557686299) (lf 7986798663) (lf 7986798663)) (node (lf 3391821) (lf 7305703376888051138596) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1062939679261327396) (lf 1204363)) (node (lf 130303739125925) (lf 131951059927080) (lf 130303739125925) (lf 130303739125925)) (node (lf 125907571875973) (lf 8265006131814288850990) (lf 125907571875973) (lf 125907571875973)) (node (lf 131957033566408) (lf 17181925456) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 13624500363) (lf 109960827043907) (lf 1044953872617635888) (lf 13624500363)) (node (lf 106114751766673) (lf 1144026465202847820) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886871749) (lf 918834387863830582) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303419347121) (lf 7969786148149640167432) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12013723795) (lf 131954482479144) (lf 972886377069412422) (lf 12013723795)) (node (lf 135802102669479) (lf 864776895999770652) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 1144026463994871884) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675216444) (lf 1044942875085275148) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 158336117375004) (lf 1144019866924613667) (lf 158336117375004) (lf 158336117375004)) (node (lf 4094074925) (lf 109959484866600) (lf 4094074925) (lf 4094074925)) (node (lf 140752589652184) (lf 1130512369127571492) (lf 140752589652184) (lf 140752589652184)) (node (lf 3506473) (lf 9076770943156391444500) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 7969786164642314584102) (lf 10000343173)) (node (lf 1433647) (lf 819750799357165614) (lf 1433647) (lf 1433647)) (node (lf 15503909063) (lf 9371909855430677545006) (lf 15503909063) (lf 15503909063)) (node (lf 132507057873101) (lf 1130537662727225452) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95118293082253) (lf 9664692291) (lf 7969876246530466807864) (lf 95118293082253)) (node (lf 12282388627) (lf 783712100156768284) (lf 12282388627) (lf 12282388627)) (node (lf 15973531790) (lf 918839882737614912) (lf 15973531790) (lf 15973531790)) (node (lf 8389566579) (lf 1044942874816839688) (lf 8389566579) (lf 8389566579))) (node (node (lf 12282159251) (lf 1008900885470511148) (lf 1098997064119550032) (lf 12282159251)) (node (lf 3825655861) (lf 9371864809538799108124) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509769) (lf 1130494775062216712) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304358772929) (lf 9076545759876487626766) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 810742502000967812) (lf 1080976073842098252) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228309039) (lf 1144046255204073512) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 138004279902246) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 1153018271696814102) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3391869) (lf 1044943976341749798) (lf 2617368583)) (node (lf 131404458762415) (lf 1008905282241953844) (lf 131404458762415) (lf 131404458762415)) (node (lf 119310502125765) (lf 900818887158333492) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203907735787) (lf 6789068426640514777096) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1215997189164187654) (lf 900805692213452828) (lf 1153040264211398712) (lf 1215997189164187654)) (node (lf 101716973740181) (lf 7527046286976412385308) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610181) (lf 1008911877969543232) (lf 64327403610181) (lf 64327403610181)) (node (lf 8523800663) (lf 8707836055084459556872) (lf 8523800663) (lf 8523800663))) (node (node (lf 172041) (lf 1144009973803499566) (lf 1153056759033544792) (lf 172041)) (node (lf 466985) (lf 900814488306286632) (lf 466985) (lf 466985)) (node (lf 1810643) (lf 1130500272888872972) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 747678907372978196) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663461) (lf 123156242071648) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362543153) (lf 8855301941074556616748) (lf 4362543153) (lf 4362543153)) (node (lf 15638241477) (lf 140754334122032) (lf 15638241477) (lf 15638241477)) (node (lf 3227973) (lf 1153052356557783062) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899282953) (lf 9664004131) (lf 7231952435987167510576) (lf 4899282953)) (node (lf 35737416622121) (lf 963875883037933632) (lf 35737416622121) (lf 35737416622121)) (node (lf 5167996939) (lf 9372026952319524274228) (lf 5167996939) (lf 5167996939)) (node (lf 62129856946225) (lf 1044925282630533128) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1433743) (lf 1144021518205829148) (lf 9076689904751377694788) (lf 1433743)) (node (lf 31339772698647) (lf 7084360458003596869660) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215052822) (lf 9371954905720602493000) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372058511608756486326) (lf 9002749775282748817420) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 121506572181645) (lf 100061195821110) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564861) (lf 1008905279020367912) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 137998642053140) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 1044942875622146068) (lf 3375389) (lf 3375389))) (node (node (lf 11611234443) (lf 85771571331100) (lf 11611234443) (lf 11611234443)) (node (lf 614467) (lf 1008900882853265452) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1130538759554515012) (lf 16577798375) (lf 16577798375)) (node (lf 3539277) (lf 8707655926492527198244) (lf 3539277) (lf 3539277)))))))
set_option maxRecDepth 524288 in
private def p33147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68c2fd81d0a603016c97c80810eda1f343f6930126054c163019206a6071ccc7f253018c064bfe0d481daa5fb180c0d4832d03b54bee04092f9805600cc80984030bbe4bde2358428a5eb481c0ae8fb4a5e71a5481352f18482073a977c16b20354bb63e687ed0e654bae1fe85f709e210d2974c3d703214b9e17e836aa313003400e9188845308a410c8392a597074c965879aa5cb1f343f652e385d604da970c3ef204d4b7e37c86fb0c0a0fe296ec81f0f314b6e2e086788a0f141c2b552d980ee3f9403c90170bf601c479e80030002036a96bc32120494b56114817d25394b4e12181cea5a3192c967c5c10d9d4b361fd85d509be105a965c7cd0fda10ca964c7072045490e202846324854b1e0788f3ca58b152c21c8544a58717a492252c18806462295fc5f709ea10d295ec81f0ed54aee035808ca573182c0378442a56f00f4080928ca56b177430d40db834609040e780db0f2e4ace4258778a563142c22152af8b9216ec12d807303b10bee238808e85ef0bec1c082f6a55b10e428951d180f647428efc3d523bd2f165e78c5b074e2f125e7c39d072e0e645e752ab807a021c00b80d0a553069c02381bea54f120425d46d9823204c2369c6d90b661b4a329c01f016a463a327c6530b62193a952c215254721943d3c8490f4d4a8636386c919a11eae3ec87aaa53f07ec128485f8bda071a3d7c25110be21843d7529d812a033294dc37f03254a6607a8028a52f04fc08f82f906cd4a562d792938b6219e28c3c2510e26461a948d21903214a3e08c8136a51b0254068528b8e2a1d1a37ec6b10da91be637c85bb0df946ae8d5856aa513160c2ce52878b3a4a162b084b8a507100c2c1842aa50316142ce47cb86fa1f643e5527f861a21c43e0c8530f8149f620185e9085549ee11a823d03fe033a8f0c3d323c149e61e38678a4ef02540675275835607fc01447e580b61f92939c30103a149c61e383f0a4df016c01887e4a4db006c2e547338bf610ce1fe84328847100c211425f84be1ccc33c526b87fa019c21a526985720e4a933c04d026549960d486090b95498e39983e50e891d5e3cc87570fd610da930c82d0ec9497e090850709b94976227923ea4b702340478069021d496692c8a630d8a296a92cc6c70d922a9a3c5c0810f16495e42d87668f73212c3dc525390b21ed291fd23f24a6020292ad22d10011f961fe843301021f94929c8590ec921ae435886d100d49460fe826aa49f1b146c3524d80d212ea925c6c516f94926273924790c6202e429880aa48b100c2369243808610a2920c5cb0e2e1adc2b5523f87fa068c3c987e503a21b8c21a523d88d6185291dc5fd0c2d1ad635a86cea4730d2c1ae8c80837306848e281b8a46f0eec1f0523590c62146385875b8eb62142919c39d0e3948c62b9871aa45f0fec20a442f87fa10ba916c8590fc948ae5259229833227ca913c301170906d60d081b48e3b1c4438e522580d6022238dc7110e35488e38883a30e394886367921b8e2e486a8ecd1d90f19487e0b18f7ea43b086c1c9521b8d6615aa90cc1190265035e1eb873681a7034c00780d6a42f1c543798734a42b1c4c36f8726a4270e9c31d872087f31c5439f813987961cda09ac135002204e21fbc1a7008217ac17481c481230fe41bf83f6811f0244006808ea42301ac047520f809a1092906d17f104146e614991b8a4170f5439c52098bbe108a903c1a9063a076a902c5090885480e0d4860303b148062ee8616a3ff1ac419086faa3fb0ae419851fb809a04da8fcd0cd22721c148a351f78232052a39cc7150e71128e2f284a3085547d62f6804f084d47ce40f87e0a3e3216c3c547918d621bea3acc7590f21096612c8255072547be2c191ed890212aa2bac5810aea2ffa0eec71503ba18243068738a3d718340ed51e9835207728f3c5850f05479607f8270a3c703fc0fe8270a3c303fc0c951df8e2a19dc39b51dd8352183c0ee51db875e0fd28ecc84b0ee520e64258838967b161459e51d78d621b3a8eac5830955474e42d87dca3a3183c0ed51cf9072212c3ef480f90da203a3d2c8610f494736407886d10b920564158814a3971d6c40951c98b0e471e1d78186a38b1f8440f878ea3670eb48d94f298b0e3ca28e1c6c707461c7a420c6230c951a264208688a3831ef44298862a37f07f4136461f8b5e1bda30ec61d0b5e187a8dec75f10cd211e30286f6908321ac43688408ebb1d7442351a1874a46828ddd17f10b946e61d683f0a3630e848d851b7818e061a8dac1ab035a0e4a8d9c1fd047146668cc8a8ea3171c448c547638ec61efc18651b18e221604363871ea35f46541f051ad873a0e645f551ab824206423ddc8610f7546a620384090ad5469e29184d509d5469626a84fa9087210c34651a38c6e08528d0c5810c6e1c828cfc2b9233546761ce839b1661466e0fe83b1072546661448a2ca32f1c441a886c707c21c748cad1810fa1464e269856aa323065c4fd518f830e060c1d98136a31b0eec1dc8c0ca317160438f51898bd210a243bc789105b21643c947d790ee0f843b0c7610fad1d463a8882d0b59461e396918590e61ece42487b28f5b21b43d65183823200a2421c8432303218442f517f90da21aa8bec3ab07e13ca60658783876a061a3afc75f0f053c1e7938f070cfe3ca28bdc4830971) (ReplayFast.packedGroup 6 0x1f749728efd006e4b349719022a5cb019c08381011ff23cf412092e4a6a34dac7da808d007e3d4c9a8816320354d469828fe50c3a023c9988ff9011a00f477e803f1ea6010c809802b0bf6019c1fe817926a610d43f387eb10b6207c3b88799021e4d4417e836906d603b41d58181158e4d7c57853518bf6019c0d1930326be074a998c5fb26a24cc29afc24304f240849af80aaa6d74d9c238936982b2406a9b3c08d007e05347a952d789de13c496b814aa6cb177434a923aa5cb4b941b593638792064a972c5fb03460bf419081d3204a1e6c97292eaa6c3100c214535b807a02329abd00926ae4d6a9afc49526bb1a3c80f535b811a00fc9acc1611ea54d5e238816d203548fe981927305fa48fc812535587fa1e6c3e687ed086a4d4e2778546a6a3019c08381051dfa3cf4049824908664d3e06f92b30fd14d367fc934b8e0e1c148139023204a1a842ee93498bfe185a995c70320454c761d78180970b17fc98e43818c3a4cac7f290091ff207941ef8b8507022e32996c7dd10b6019c99653478e0640929a2c1cf051e494e929879287030f14197838107e14bce9799020a687180c989c46f26254d06190814aa643180444e90130ba24c8480f52ef88060124977533f86da0dac1e7933d85ca0b7c1c95339a5d64b749395337890212f2939c1a324e54cce310863ca6631a5c810532788ca4c6e995861ca5631804202846525614c2612d9202a5f312d428352f5862a0e4a96ed2dd0fd54bbe2538426894b1294250856aa57f177c98d523f8a1a052a91ec4e52045481620285ff08ca4812356d00902b63ed2218c5f30865105680e841508621ab47f281e71ff248f499085bb25de079c7fc923d0d3a18742e6846b20261754999421b84ae086c04d8202a47b173480f85cf20464cc490ec5bb0d9d1ab62e686030c2e186c0b49009240e3ed435690130ba216ae2d5901e8d5b11ac0ae45a782d240222a0c05b25d510c621893270a810cae34e8616864b0c9419583928a83405c97785a5261110c680f85d1202622742d2901700b610c430185ff1fca409497792f9247d10c680f85d1202617342d385a525de016c201807d25f211ac91e92f7010210a49048f530eda01243e68efd0fda10d427785410b06060c2d081790d42044c4fd4415a03a10c435685db082a180497a44158d5a4cdc80b93210b72180c7f292ef03ce3fe40f4900925c21a7430e846b20264be40d190250bee016c1fe85db1b420bf499c823f079a074c3ca879b10b61f343ee87ed082a4afc2448fb50c9a0c54115921ca6734ce4813533b90b620bc2d653399b420fbc154836d0456086c15c839306364c0299bc5db0bfe185c34e8ff903e2079c8048fe5063e4bfa356c6ad25dd2276300846126251ab63568601080a407c23284430c36187495a850b0a1216dc2ef90231f6a409480986af00ae0fec44e81d91fca079c99ad32b1ff1227633d823f0cda408431085f10cba20f441f885b0f9a20bc3bd85ad00122274994c0df258d1ab680b805b02d240249948fe50d5a407c2fe90210c4217fc81285af0b7617ec0d183fd0e661f9c42d882f0b5a1abc999c6cf20451ab69948fe503ce3fe435692eea663185c995c6a1204d1ab635692e1a5c20daa356d2f926523f9402d932b0d5a16d42db85b10bbe17748099333204a408c3578fe50bf6068c1fe901f082a105c24a84e51dfa3d4c99a85ad266220ba99ad01f1b4218848108697204e011412f83ef06da0ae417283350726046404b8028a6671f74998c85b26591ab680f86170d2e408431093291fca4cac81285fb0346016c1fe932d10b620bc2d686af0d5a408c175932f82be3d4a996c7e70e654cae1909300a653180c903930182aa3ed20aec15d203510c680e843126024c9e3009320a64b176c30b5323a04212dc79e53218bb64bd298fc1a300b249ce2fc9272a63b1c14812531b88c2185298cc31f03b54c561fd8033082d4c0680e930108614bde20192f6a603405c9808fe5261e4be497753118d36185a987c5fb0fc94c2e9678648a603176c30192f58c2e16ae34d90268863407480f84312602406c97a8fe500b24c2c80485ab26211bf69878243204116ae3b3885b0fba16ac98a846120260fec0198417082a4b3427086fd092a408c7a990251dfa0bac1838045251e3ed298ac601262a4c5e8128701256a408a98ac6fd20264c4e2ef861a8dfb0fec37e5311880a02040158033202611842ef84288b5701640d187670ed6216c40f87dd0f3207440e685ab0bf217d48129021261e118480986fd8066105c96684e10dfa408c1758f52a61f12dc79e82411ff21a5c30e52f5a03e4c0480d8601261e4bd4804530fa616407a92bd2570fb94c3601992cc8dfb00cc96690230bba1bf2985d30102de406a980c601080a1194221850b0a123ed4812805725f61db43b587cd103e20fc3cc93011fca068c2fc830703a14c06300840508ca110c284930120491ab635686af20464c1e2ee86d4a60306a40ec861d047e19ec33690210c4217c432e4431a02e4bbc80e805b25f202043b5881f0f324c0417e93031fca180c3b687cd0fda0ff49838fb5257e409498585f32042409c39886950c2e16cc21884ef0de94c2e80e9309a5f21f9297bc04d25ed4c1e02d92f901021dac40f879926020bf49818fe525fa40942fb87e4a607)) (q (ReplayFast.packedGroup 6 0x11147f2807b082a06a40ed831f085a0024003833703ea1e843ec87f3262e1172214c70120490026003807f02b9001e2148e7b082a4074169860102ba111495a902300f606a40ed831f204a1abc0ec823f2686187430d9321202619ec33685db07f6408480f85f10c42197441e883f10b61f34417877b0b5a001c004870120364ca417d442985a601ec80e8601082a481c7da805702ba111495a90230352076c18f90250d5e076411f889d0c3a186c99090130cf619b42ed83fb2042407c2f886210cba20f441f885b0f9a20bc3bd85ad0012037c963887e882b105480d900908524b2220ad01d05a6169c037841488530b4c0ae8445203a180495a4415a01218040ae8445240a1052169c2d300a6405c1fe901d085239ec035806d00d23ed47f28f3d034617ec5e485fd0bfe4084812824909ea0c1c3ab4bc982ba111480e84291cf62f2430e90172626404c224901b05f64bcc7fc92bf054a4b9a979c4291cf640740ae9017088a186c2ed901f0c3a0b4c0348f3d00da3f9402992f3048217ec97e883f0f9a1dec0714bc9a02e0b4c2148e7b00da3f942fd806b1f6a014c1fe901d20120bfc95f8ff903ca4ce43cd87cd0fda4c042ff8bc8a6030b4c0299017085239ec0358fb500da3f9480482ff257e3fe40f293390f361f3441f80691e7a09042fd9300a57f405c16984291cf601b47f285fb034601a479e805302ba111480e861d0cf61a5c34e9021203e092431092bf03a54c060ae8445203a187430d85db203e4bcc97ec6210cfe19725c2c6950d364d5a214c2d302ba405c2259013203a11142ef801d001a10a241bc85b106d1d5e3ab81d28b5712042b542d3a02e057422282d30b56406c22884491cf6404c3f0c043011916ae3f085aa8eeb21643ba47e1a03a0574222931a8b570ff40ae8445203a3fe45c282fb0c3a4b84046867b1ea6010c01e90131dfa1f1c2f786030bfa17fc7f29021204a068c1218067021e05e43f081d30f2a216c41b85ab25ef08342e8849526651f8617e836906d60eac1e480ed03021ce43708afc8f8f0574222901d0c3a19ec30d85cd0bb6407c10684950f8e1f8440f883b0c7a18849794b8582ba407473d844b202648fc9974793a4a60a32169d017203a40243c9901b2696402480d901d170a0574222901d2036112480985df0c2a0b4c7f285fb00ce40247fc83df0cf6079497b824325e54bde0d193448f27405c0ae8445203a4c6c3c952e1807e023296cc1cf257f19743cd87cd107d48fe2ef92f68fbb100c02484288f8f177c80985cd247a00e420c4793a03a1e4c2ee9023257e40240ae844525b24d1a3c9c2d31fca40247fc81e50bf6019c0d187931e7a09040e787978f2e212c3bc80e28f270b4c3e38e7b257e3f948048ff903ca0574222901d25c2046401f9327247e1e4c42c87b50fba18542de85bf25f70394014523f80ce48fa970d35920114b662868546a5971cec2d052bfa012055c7da4bc9a04a13d421b47dd8cf607940808efd07be0a3c1488243041a4d7481047c79fca40247fc81e500ce0574222901d0896404c30e85df0cf6186c2fe85ff2042409412192730f2621643da83df051d1ab6078808e85a740740ae84452636402480e86ad05a6407430181a903b2076c1e6818c85a7407480482d30d5b1ab481287c70bba4caa3e3d01d0c060574222861a8ed721b43e3837c8d5b4bf480e4415a04a4ad499542d39ff2407430181a92012057422286ad0c36076495a85db04c6408c80f8415007e00f4169441582ba0b96222808c85a73bf411b8f5305ee083491e82d31791057680e841505ca01d479e806f1cf601e47da807b1fca014c0ae84650ed64c6c7fc476b88ca068c30081e704824bec3b5881f0f324bc40e685f90bea0bf481290210a121be437d86690b661852356c6ad1cf50e0630092be85cb105480e901707021f74035806d1f6a3f94172936908e20bec998861c85cb01b47f2806900d63ed402993691ff23cf47da82410bf6068c238861d029a3d4c9aa81d305fa0c1c1b4836b204a0b942ff861b0b661bdc6d0c3cb0e7a0fd23eed01d082a0e0473d87dd1fca405c2fd930125b23fe40388053001a00640af8f5325c20bf418d83151b420d8409b4da18bf6068c9658f3d1b4208fc12490210d2e0abc154822902154b660388f3d00a6079c978879310b21d9496c8080a6af4084310901ea5e3068c0f392f0a6034c0473d53538d621bd291ec5df0bba48f480947dd8fba39ea9a7d34f08611f7603b93008703405c2d3806d1fca17ec804806b1f6a0ff402987dd00da01ac2388fe520120e047da47dda03613cc21a87eb103e1e643ee93388b4f169c73d53518b4a10ca9a6c3c903194ce617f9302a64f00fc04452e38b7219223eec1e526991dce03392e32605105620a8e7b203a1dcc3ee5323835247423b9c601080a11a422187732562144498b901a8ee718042348fb5256a227430e861b2046404c33d85cd0bb60fec80f808d005600fc01e8f531dfa139424a84170fc21f7c40f884b10761dcc991820d1ff24c9c0a9901aa64718f4053862101264c8a1c0c2ff07014bb601f8086a5cb019c99c52e3a5da1e6a96bc3ad04651f7680b84151cf640749ab936b1f6a4c147f2935108e211bc80d90130fba021c01f81631ea51f762fd806707fa02140b18f5302324b5c21a87e710b6) (ReplayFast.packedGroup 6 0x21c41a8f4b007e4ddc7ed937d226a01840358107229e3cdc22680930ef241dc963916f08621fa495980df047e480c8b14779812611340308778a6fb01ac046937b88d2458a9bcc06f08d2022a9bbc83526eb04ec0c7537389c24dc699684168633075418e831903214dbe0208086a6db114c8a74835906a0414047936b88e2458a41ac10500d245749b58fab22c63d4c83b936d223600e42708835008240d42ec808f088a11a420b932d22694db6021846f01154dae082806925d94da60348086a6cf01a49afc10126bb00f404344b18202021a256c4ad0ac212c29acc5fb00ce090c3f653578c8e1a92134c26926ab18248f452fb82324bea812c26920494d461e78190a69704fc01446fd80ca1bf290ac4cd100620048e9922d2429038e15c82f081c318340ec400581c600140705347807e04ca9a2d25508654d0e21684bea673025c101533580ba038a3bbc3c907e9036e120805f012600dc24880df0eee1dd48e98771100248bc05384cd0b4a0a1c06d53318bfa176c3478616a65f176c91d52bfa57e1332995c73324aa132a994c69724754c861e88392a6370fbc34c82aea6330fbc15853178bca10aa18ac31502951ade35b8756a61348b439953058b0612a23bcc7790e654c0e2ea8416a603018439992fd81261de297bc241039d002e00580dea5e7010c2ef8426a5e301b404652ef8bfe186a973c06f01194b761d78184a5b30aec09152d5807a022a969c06d01154b462ff9352a33f467c80552c98b0e060a005d2b300154b1e0369026a57f20143ef5207808601bc90352b98d421872958c06f10c14a5e2fe84bea4bf010c92ec5df26c148f61e78194a42f12449175215a6a248ba909c06b2041483e40284d0a413181c2215207888616bc9b051f580be09043cbc797039d47ae96e901ca38701848e147ed8fda1cca8eec5e5084d40be341902ea3a302b401451c38e6617ec12087eca3731d0404851b7823240828d1c58503051fb63f6879b039d468634a861ca33f3ff40f28fe8a31720fc2ce502784ba409630481d8a0470f5c0c9502182962e161e7819290ff176c30a486d8c1e110a430c6010885216e409859c90b3046494b45f98bf24972313d1a90c4d214e03b8b84909701dc43f41dd83520772424c7190ad520f61d391a2906b01a441e48338cfe4bda418c05925e10cae2ed832a9057040c96a425f8d32097a414c7112425207e2c79214903b161c8db47238e221c8a0d9c1a1036506de0d081b682f705c40bd441387f6104a20cc3fb0831074e0d181d2839b068c0e6443587fa10d20e7c1a3039d1ca638987288e5f1c4c397472b8e261caa393c7130e4d206638891a08fb31c448e1471f8e221c7a21bc3fd086d1c8638887208e5b1c4c39647c58fb21f123c2c7d90f091df6415877c8ffb20ac41447cd90561ff23b6c7cd0ed91d5640f87548fd7207c3f547fb90921fea3cec8490f391ef642987bc8ea721843a9437d90c20df208bc861022d1fde43087f68abb21b42ae47bf90da1efa402c84b10091dc642d87708e9f21643a745ad906a16b240bc8330b591f2641885ac8abb205c2ae477d903a15723a9c8190ab90df63e4837c822f1df408b400b8ea6002a3a7c74f00151d563aa800aa03f178c968443180c210c280ec06726051506228854090bf069c42f501b8812497a399c0670e65405e201920ea0270f1c8dc41398e2a04e2251c4030945402620192089ff301dc9034b3d8b062cf235dc7170d75080e0d582028e6b1c5439a47378e2a1cda0ecc1a903b1075e0d481d6838f069c0e341c5834e07120e0c1a70381070e0d381c283ab06a40ea442588061092215c4030855110e2028442858b06b416244dd881213720dfc1a7037d3f961d4918a884f100c213432d80ee0cb2004c60b00113ed603b9304843706ac10d4f5380e64c2279ec3d1242d035e38a80d69dfb01ec8ee4e7b880647d25e4c38d07120cc25c2c1a9028e075243fc1a901da075211ec105242108de11b8383047920fe2b084bc907b0414043482f820a023a40dc467080a142495c48138ac212ea404c5e525dd0f361e6919e85a701b4169479b8f9a1e6a3bcc7e910961de406e47f3890212ba3abc6050ead1fc6021846d25751f1e311917a865b06a419691ea8f43120425c41db8352076c0ec831304b1194e2c3865285a706a4169479f8a16151a3bdc86110111bf61fe86fc8c4f486c2b5812109b9105e1fd841683a3068c0e8421b8c4e086a3abc7310de910a60d4842881ef03dc01446fd89e610d232ec1a325a5169e27b845d8aba204c429881a88530c748e8441580e2064a169c60d263107de311864882bb19dc9054007a03a0b4c300815d088a4ad48118007203607dc7da8009085107de0ae84450b4e39ec169806f26cd001e003815d088a10542d38e7b05a601bc80e92e11ea6227480983fb066e1804216851d08ba02343f8803d10563bf43cf87c703ed001e80e815d088a0b4c30085a71cf601bc95a9023000e3ed400492b1204a1c0480d4007a03a0574222861d000e018c99a865d203a057422282d30c02169c73d861b00de4b847a9923d0c3a19ec00381a316de19b48139021170a17d496c465d800e0b4c0ae84450dfa40722d3d01d05a6057444e901308ae406c0aa8fb503eb01e49584009880a01e42888442800f0b4c80e860102ba))) (q (q (ReplayFast.packedGroup 6 0x186483b8fb525f94e5600290e92732020c776805501b61d949ca8080a733020c776802b006200bc81a8fab269f17848bbc2e7038900160418eed000a00cc017911b1f5648fc9cc46198bea20c20b2c2d10c3100160d990b322de036c12280831dda01540b287650eea00120b2c0831dda02040b7815b02ca45747ed8fab03ea48fc89a844b22351de62ec922e8c33175c0db41b38ef2186481a914f088a020c77681b31e6e00b48bb80db22de02043b391d3242e4ebc88d52178bb2485a30cd3952756453c30c911b269e17840d98f3701b612442568a170546185a30cd395269e17840d98f3701b645bc0418eed275a18649d7c461226a4e9e2f993a68c3318641518a14a75b4e549d5c1b31e6e036c0418eed0bde180489a93a7805a1f929b8c6010c314d3e2f081b31e6e45bc0e1800d26e241dc9ca934ea73b0ae419953718bc2070c0258fab009e446c0e080831dda06cc79b802d273a43a49ca82e9273e45cc89a85d509ca4dc29cecfab01060594776536b888a18728bbc0831dda016402a90771ea63d2a415d0770bea073a0d9c1b306c910c62ef846b0c350d9687481db810605a477641b3a6fa06cc9d390768367020c776939503b6089481a8031040a036c8b780590bea02040418eed00b200c43b3876523e220b40d981d1058e0bf41b241db83b645dc218882b20ed45de0418eed005600c40e19034905745bc2fa80831dda016406d93af1e96040c153823f2759088e95e808083b74e5411180db22de020c7768e410b5e178481a803126d644d40ed9077275e3d2c08182b10d4245da0edc07b03b5088e0418eed2756088c81a803126d644d4415939d20ed20ae9b5913501b645bc0418eed275e3d2c41593b1a73e3eaa9d7c5f500b209249d6c08124c349840e753ab805601147d5936b273e44d29b5c0db22de020c776925b8be61f9206dd16f01063bb492d9163272a036c79b804726d54ea687493a79f6a0bec7ed40dba2c6020c77693a72166079c0f881ed20ee43a481a8fb50096036c7ed53a7a2c600340418eed269e41dc0f1903500964e960af8faaa74718049d0c4650c354e7e0418eed029e059c7ed81f522b94d3e0418eed1ea6480c7a5823f00aa024c9a79135273b020c77692972737020c7768fb503ea43a49ccc16f22b94e5e8b193958ede44d40418eed113a4dee88d8455229d496e0418eed22c6496c9b5d03503c607bc83b90e91f6a4a5e0aa8fdaa4b7020c7768e410bc207140e183b124b63f6c9b5907703d2079c87490b3042e4a5a9b5c07727154a5e92d8fdb1c820b741c983e306360daa92dc0831dda056c0a790e905ce3eaa111c22305c606fa213c461084d47d630781d88edf020c776874f889e453a218cfb51ea6063a17dc08302aa3bb206dc14f1f55020e041936b05f6036c01e843121660234037806d00d241dc0ef903522c6178494b861a85f7020c06d82fb226a01bc01e883485f7036c01e808305f617ec8b1907708e24bc217dc0db007a020c21890b322c611c417d8101011a3d2c03691f520ed036e8a784310106036c021846d24b5036e21890b31e6e4dec7ed911b07f600dc2489395272e3d2c049805d0e9e01bc036913520ee111c06d474fa6f63f6c79b843121664b840468fab0082045481a81a104121d3c3b780a6a72f4dec7ed806925c205347d55395a6d6020a9bdc08326d63cdc04187f1223610c485992bb008240d411b937b0412453c24884ad16c14e4e01e810101114e3e01a820903694e36238804125754e1603182ff03a14dce2f581c48107020c8b1451980820232041c0830a3240d49b4c5e108d2180430d525f818612b2041c519206a0104041915d02b24aec7ed44f38bc2070a041d13526d213cc0418519206a01048ae8e4108e64e2c2f09077038a4e149b4911b088a146481a915d07ee0b9c8b98fab0baa00e49b945198a324da492f9162a6d311bc8b151c38bbe490a28cc5191fb605648ae4519a23613cc8ae843121664dec28c93691e6e04047a591c3270b05b4874536d8fc61d640db51c3a23645748a7845300d6470c83b84291f6a11cc04651c3886242cc8e19163226a11a40465369886242cc9bd803b0bb208240da878f23e64da49178491229d4da69b6915c8a33457401f81631f5513ce8ae8431216613cc9b49135270a4e3c81a85190056010c01f803d22363eac79b844909c208249c6539189c2105a9c7c0410a314e1621890b326f640d4020937ea6f7077c0f5916320ee3ed48745369a6f6023a28cd37f09e713cc9ba8fda89e713cc79b803d26d113ce8ae93851e9613cc28c538d8bb206d48e284168a3301a405184312166022c0218041223640d411b820926da28b2279c4f326f644d2279d15d1fb610b4279851922c6028c237911b229e12b42488a96a717180c2f09389a5fe07640e283cd03854e1e2f681c4a70b03640c75335871208e297ed3351fb510c62188fab25fa058c8ae5383808610929c0c22503854dfe0358086a6fb0fbc8bb52fda6d64bf2980c041037d4bf68b18779a57245da218c03f0ef245742189135256701bc41ac467011910c63bc915d106a3d2c03092b3020e453c79b937d260241dc96392fd086245ba980c77922ba4acc8a7937d106a3d2c08393011e6d4df6223916326ef48fc88d52b3811e1de49b5915c8ef300fc9bb8fdb00d6) (ReplayFast.packedGroup 6 0x4ca439554198e7e1682a07c0a3281d1e8e3b587a30425505e03b81d48383179c0e054158396092aa09c5850b4146f69fe91bd02f5504624d85570b2d0b5e14381af04260dec16b540f824a0602a06c6570e51502e1d783f2a81321943ae86868f531ea43af817aa80f15bc2978596a80b03048e454038a6e1c2aa00c52f09d54ffe0fd827d04294ff631d857d0e454fee2be8828a7f3120425453f787c24fd61ba82d8a7e719b407884bca7e3135429184faa7df1b4c87853ed901613aa073c48501cd4fae32286410b954ef62c793bca7d30ef439553e781e209aa9f2c6c727914f8e87484faa7c316348b153df85423682435c4d50a461b7c275886b0e554f6e05d93daa7bb195c39653db815e00a2073c0e701414f6615c82f4a7af1574405848b09cd4f562f29360a7a746bc38f53d1856a1b349db511b8af21c2c88d871ea79f18d49e6c3e1232a1c82859d0b3092d4f2e39d85a2a7930ad49dbc3a3276d4f1e30481d6a78b16140c253bb876a4eea9e1d17f0e594f06336826ca77f078c82053bd8dbe1caa9ddc58520494ee62f381c4a76f0b643de93b590c61c7a421c8430e354af61d6829325794ece364870aa763072c18553af817e06029d6c6c919ed4eae03980288d13195c3444eed8b663bb29d4c6c50d8e317a9d2c7b30f854e7e2c2938aa737219c3fe8596a733458c362886f230248c29cbc34b0dc2458c3628537269d4e562bc87d88d131a24396538b8e8216829c4d2a3042545761e9915ca383470416c537d90de46043ec537b85f20e3411a537787961cfc1fa53738af21b1438f536b8d8a3f929a7c70b26531d6c438530385324af61e383f4a563161496e52978dce1caa8c1c13d0619458e1e086e10e5545760768192a26b180c0eb511b8eb6218a874c81510e942ce3e68866a0ef17ac0e0503590c61d6c3875025817e061a7edc2331f7708043244f4b809a4772776c5c10c913a3e1e2836122f939c602581be9cdf18ec79c4e418bc20702418c585238d20ae0e081bf0b5e00340ec47658b0a061a36cc6d90eca019c0328e6e8ecb1b6474780631ce11b6602b805900b63eea313c5d9271d16962f0804103850d9623492b085f7011409b42698abe189a0e8c071230507362fd81ce81b7046c162408380e609a2002c1cd000a12dc89a80db206a00140e681db20ee17ec9cb80831dda00c40e887e48447139498140db81063bb487480831dda036c17393a481b70bec7ed80db0446069c0e6804b02321b640e281bf0b6a00a493a809504724df41b6422381063bb40e68071252d07460e6800501063bb40ed907703c6074481a41db80e640920e8c00501063bb40f391632166178499441cd81063bb40ed9077044607340f18e41009640d20e6d16303b641dc0418eed1e9601548ae8831223600cc0408765105a07340e882fd06ca1d9c8f8822325fa40d41b485d9058e06da0e6c36522ba020c7768f4b00aa20c488d803301021d9c8f882230b4a458c97e9035036e0b1c1b480831dda20c488d803322ba3d2c02a80810ece47c40ed907722c617bc3b2882d000a0bf40e6823f048242cc34b882b0c2d43a60b490e8a2bb020c776937b1063088c418915d247e458a7d5c76b0f460852720c22303b641dc0418eed03c607a481a90e9269e458a418c08302d63bb23b7c5ed009e070a3a7c3e70725088e7d5916301063bb401781db20ee3d2c02a8223206a078c9cf91350bf61dbc85992f70f324af43a780808edf020c776939f226a076c83b8223206a078c0178f4b00aa1dbc04080050d2e4dac00286970eca48b43b391d303b641dc4188733226920c6418915d08ca1872418c0831dda00bc72085cd0bbe4dca111c0050bc2088c99490b28447178400285fd01063bb401781db20ee3d2c02a81e7273e44d42fd88310c361e642228222a6e74e4488d52fd80964d3a0edd16303b64ea2960c5ed009e4e2236cc04b05da06fc1da86d8a4df0124212517388be10928b7c5ed009e10aa8a7c20307253cde31482029c8348ec002482b800a1a5c0418eed0b9a16c42f085dd0cf240d48b983d1006206d40db82d10e6a081487483ef0551001600291628cbb00b4040450382320b9c09b42ef80960bbc9b944278bda013c9b042638a0615aa0d9c21d072500160418eed04c644d400284510896457488d923f01b73eac041815f1dd900168b78263226a06cc85980db000a4d6483b4005884e446c8b78263226a17cc0418eed000a036c72080730cba49bc81a465d809e4e2a30cc04d2581109e8b78263226a17cc0418eed01b600cc3f2426381063bb4131805700b23f6c9cd907684c74ec48a780831dda109c131802b006200cc81a911b0bc211849b0442781063bb422c845526ee4572131c1b3216645bc002914f0d0201d420280db01063bb404087670eca1da48e9882d0f72201413390770352109c79b8095008a098c01481191fb5109e213804b009a40d490b911a884f133424484912236177c2134263827645bc06d81b32166099c83b800500ea180413181d8851f12cc2b542678bea1972131c045036642cc8b78005229e1a0406d8e41047e0a34147820507b218641ef90e904c6099c415426382fa011404a8075080a46d4014811b025a0e4c131833506cd1866078929c800b06cc859916f01063bb47a58245000a43a49ca882d0eea)) (q (ReplayFast.packedGroup 6 0x10e425c556f8d9e0be2ab6c65522fe1ca2ab5c60d00e60762ab4c5ff0ded547632a951caacf13742b5556587864ef2ab1c5ff0df616cc30b42e185c20e4aab0c2bb0725557e8298e9b03de3fc2aaec3b1037604bc178555b83960d1c7455531aa620c2aaacc6351985555e035814aaaab181496d86f6aaa71f041875551807a08caaa7c1bd0c2d55361e583f2aa9700440a5554987920fc29aac06d26a9551e2c793dcaa8b0a5c0fe91e48ccf191433351e587a64792aa1c0c5046554ee9e3953aaa8300340ea553f819654f62c387f2aa773bf4a1784beaa731b843945537827a1b9c1875535828a063aa99d531029553f61eb94fcaa630aec08c82f0aa2f545c655552f871a0be2a96c39d0e3d54ae3798738aa5319a439c55278ab21caa8f2c66d23c954961c382bb2a470c2c0c9540d8dc25032123c2470e51548630286feaa3f53a428a551d8db61ce2a8dc89d09591cde3348736aa33036412555179772072c62155158cda03fc99b5513835a53b285ec4952179080638c8201072552d6a5a824ca99301a4045529981965322185c0fb2531091e1bd82470615466e15d919a81ef03e407b55118a1a151288dc6c50a6e446aa29c12f28a5543e0dd9276aa1b1b3c179550b84761a7c119550980ee0762a83d4370f9d541636782f4a39f473c31e5503825a04bc01455018bd61b3aa7fd45f032153f60ee94fb80e6064aa7cc1cb068240f2a7bc38d07060bcaa7ac1912356052aa79c2f305ea012c0e154f18c6e2fc2a77c57d0b022ce213ac1fd01fe52ec1968274a9db0aec01454038d8a500aa64c58703111bc637894c8a9d704b401454e98aca12e297fc26d25fe09c2a72c18529ca061aa73c047253953861dd94e0a5ff01cc97f54e5808a0342a71c187030a011494654e18772304aa6fc2bd072553762d985af0df552fea5f82f8a907101ca4154cf8762533aa6dc08708ed536600f814aa9af01b40ea54d586f60932a69c09b040553460dd8236a99f08d4a66c2dd0725532e1eb8738a9931bb42e554c78fa246049b98c6ea98b03640c954c3879e0e4a9c0c0472701509631a9424a9831dbc0e1804108f552fe1c6823aa95f198433285caa8430ecc0c2466787620a5c0de81fd0469198e33186670b9515461e1942084d3159413442238bae088a139c55104e550062b79400a73316349cc4653801e194a9eec3c327b952361e494aea34b162c8d2544d80b652329c8c3a328990b5e1aa82d6a42f00d490b52f780724e4218ac11f062905ce02f92f6822f05cc08b529787824a5aa5ec5830fe51de601d8778839b019c0e6530d88ae4c329fec3a727f940961da9024a32f0e748cb54a18bd25282979c46f25e521b603d886c90bf013c42f52978b1e4a5aa5dc3d301fe0652a5cc73d027152de0a3923ca96b45fc39687290ab20c143b554b381de042aa58c283246d52be14f83f4a95b03bc0c951a58a3e4692a55c3d70e6952a633480d6a75709b413880952755529e1ce9372a94b01349ea54a38b0e061a188c3d703290c3e1888375061d5286026842aa93f01ac8fb530b8bc64c2a8e2c5d923894db606186488fdb019c3f651c580764712111c22305aa4db2a4ec1010975526e01d85d90369152628d85a10a9149b600e926ca38b48bc8e281b48fdb17ec3f6501f8d36407aa4cc12b025227d2a4bc5e50092129c215530f805a4c3aa49c04729254c462ed9310a923013ca4853198d3e4c62a4ac5e5084521fe34e860310fd524e2f3823103850cae301832aa6e31a742ed9370a747176c9d15491844e509aa47ca27014a2962a46c44b0865522e2ec803b0f171e2c0da548983c60202a42c58107521c828fac07b23e9519e3d387d4a74f519c1464793889e4e9a133c2430f26099a313c03b0bb252143135487892200dc10485d9036a111ca42d1c5245d520e20284b8a89b04aca26548188e2186a987c1e7261d51fe34084cca8fb08cc32751d9a3b251f4515827d150551f613d8283146d47665128a4d05122902053d1d9014d51ee3018616a8f3029451254778b821942a3ac4b7021951ce2dc8650a8e3176c30d4437a03a1e643f58436a8df0c045ba546da57e48baa35d22f28d3495c040483b907647cc9175467a3e21eda929c2430bea01641469253039d51962848332a583077c48046438c1e01ec960463f8c7e190c2e55463835606a41355461883a11eaa2fc141028a00a2a2ec403080e12a2a2dc3cf028e0642a2cc58b0b1a336a36ac5bb0b5e1b52a2bc3cf02860632a2ac481095217a430c936128a7031c0c45451a20a3b542259120a89f111c22a8ea8a89b15e43668723248e469aa25c2630975511e3e883e0a7371ad4178448b873209eca2342738ab6122c274426f84e60e2413748298ae24e6c414544984f2511e0fd8214a8831cec3359440a88b1b6c19853b386a24ecaa21c6df27e151061ea8736a87f1b8464042d78d8e0e9c31b871d10c621943de87a705ad50f60518125234550ee0608182a8731d042d154378f5a092aa1ac60d03ad50ce0518180a75b1b1c9d6543189b2048a220c441254d50be03981d4a85b09f40fd8639014a0852a15d323097d4fb69f6886285b70e7c0d7835505b550a624280a0a84f179c0e152db8b764b6aa12c57d0e413eae0fd8faaa84718e4677542184fa1a22a0fc6df283b48d47f2541b8e16) (q (ReplayFast.packedGroup 6 0x56cca8254d98696299a9dcc01729b11f0e0ce87c2a76309ec13f8a0a8f871cf43e183d7032219a4a6586db04a2299c1a5813b27620dc49dc836f06194ee63df884d150a500c53e53b1950a446c53e52bd84f228aa79ec3a722351f5e1d9814b2a9604b40c047c387ae064481180f5082a478433494cb07661c548da825105721bb4190813f072606743e182032aba226c18547c38b8616c4ad8934a86a70ef43eb93bc86770f3ca56425181de408a0fcc25123be58e40fc432784f258fa0fcd63503f109362a787d883f328745598a4b0502297c1e587350db604e432a871506a629c419d82b5077e072c9d887c30f66093412781f903f6036451a83ad064e06521a9c3cb0e6a1b6c79e8a1d14be0d545558a030a5a58c455a425184a258e452f425184a258e455b425184a20ebcb2083532c3e4ee495e8a71056a287419d83c11496195c14081cb07925882b0fd6392c3e09421a9c251078a0d4cb21829f23b5590e1e28251075e0fd41a9964104a20a4c525865704ee3ca454c8ab50c6a15f436394090e350d4eb20963906a62ad2b20d63915654ee605f829f0302476c1c482330472012c9dc4251ac720942b1fc1fb049958f61b48090a5274aa4256435394be287416b8a3484a3287452f835304a247845598ab71496195c50e8281216e42c491d85fd252509468f08277156e2ad452583c314be280c09383c91566160436391b1276e21741bd87ad04a158ee9ee91bb2849577636395dcac730f24a56437d856a0df2b1bd2a91ce20602b03c5eb0da131be637960718f131be3638c6e864f0c9c1c9555999ba556466f46b986420d9a193c3270d7157ce1ab95f2ac6b52ac1d7959107ae06441908368ac67579caab56318d8e507235cc11f0d720b12b17d1df055558b68f082acac5706bc5c854d583960d24a6a93b0ac530aac3bb56278fae4a5a8cad195246d5896a069623a6521c32b10c191032604ec06c8309274b4e941275185a30a093a3d7c1fb0f5d4a661da9298ac3f1ddc8f082aaac3b4e5469147cb8792064233ac3c10ce91c8e2498722840f0e7c10382d105921f2ab09c6372c25586e124904685b30e5c16c56198c6e465aa93cc070672304a123d17f0e26549c1235617873a1c82afcc049251915668bf95f90ab2458a920c60b2481585609591a686fb07ec1cf837c8eef0ebc3bb56138d8e1c72007c00f003e04da166c7a506fa0b3410954f19082188cafd542ba85634645ff86391a6150aea15863529e150aea158bfcac2346d42c3881d0902583e8d59522ac1b04842b5560b8cd2532ab04c5e70c91581e3648d2498df1b1463754c5ac0e531462b560786a20cfc64342c185820cc235dc4db0d75518e1e980ff28c5581600f8011019d580e00f80ceac031b342bc812b276d57fe3a192bc8ceb163c33a55f9856a57e2afec3a3284957ee2d78678abe304f4af842bf857e0ccaafcc7130dc2091aafbc3b9077a32b2a95c3d12a5557d630085caabe70d7462b54c5868a313236ac6b10daa1bda128c657298a094279bc261055909961328f3690a3218c1ab8850abe30f04373927f252d1f2e3e588690e39094e2f38252abdf08d40238bc98bc2071212ac2551791094e02081c4849f094c1bb824eabdb46ec9de55eb8d2e035aaf4c2b510de21c43dd87c10eb60b6418681530e154e1e0279386abcf004400c8086abbb16049db5583808e01141784d2f9a5e560c6564d2f8dc21b8c697554babba552c06855e58dc24d3aaf1c3990429189631284c0abc3003409955cda4325732aefc2f500960bcaaeec017001a0342aedc023002a0332aecc03d25a5575e81183d307ea098406b55d5808612b2ad8c6cf2b61574eae6804105e157469b985370d8a40d2a15c63b1a2d153e2a784fa8cef03fc2408677097909bea15826e90af17042dc86fa8f8b1f1442b55cf835606a413652a3a5461c72782d0871fe6083c78255cd85e256cc0e146758dce1cba338c6710cea172aae5c1432695537e38b94deab93011402382f6ab8f158424294e49e6f026c79b4d218a6e3482a29c5870766514aae2c4810cd212f2ae1c6b10c3e1b3aae0c52d19a9460e371918289ef43a427b55bf89b215aaa91d1a92a4553ae1d98587103a194ca7555bd8b621b3aaddc2f52b664882a75d4eb284156e626e828eab6f163c37392970a4a135409e93e2ab6b1b8488d55b385e217ac17a55b1876604bc17b8047030156be03c814aa9870ae4a6155ad874e4dcaad5c35f223556a6273855b092d52d61e187ad2969091e1df917f0f7e091c3b5559d87965672108c1fb0421569e024929cab4b123c3bc55a38786195c128559fab3e34b28bec3c922f9568630586f6ab3f52dc655514f8c1a1bda04ec569013a120c8a7559d8e7a1cdaacdc5550ef613aaabac5fd2ae94efe7fe93bf1d41566611282f0ab2f0d741af8b9084631b84385418984620622a06c3bf28195656752904703c6401aabfc3b105ba55faaa1c3b10376550aaa8c3b103765542ac9c015004e04caac8c3c907e5563e3048678ab1b005c0ea558b81660282ac4c1f103ce412aac3c30b031d561621d84beab071b7c653558185720cbaabfc21f0725105620a8190aafb0ec409780c5030155ee043935d007e0602abcc85d22fe4a5aabbc30b0319372e6e58db103d23502abac5ff0e7155ce3629044aae3) (ReplayFast.packedGroup 6 0x11cb2591f92c9a2852a30ce7b0846405c2f482f680e701cc0ec942f0b5e0ae436794f2a59f00ac8bec7c30b2245f43a352218bc64b3c3285099a43a53ca848c5dd0bc20bca784d099212259147848491151100ae01583ef24414b162c688288b77079c833402baa620d843e1802b0b7612e4240903f833251822ddc02b0b7654c41b082eb0f8610fc29d93230b22152c81f86a50c5a4b1281fc89d0c36178481f8e7d297f06644f7503fac8a3fec74f903f03c62852015d531075600ac25c84812b8d00ae2dd94832a620d841f282eb0f8612ccb35843f0a764c8c2c8854b00561a9431694932c96088e50c8a2314224e64510402b812a4c8c03a83370d36227495a861b2cda16dc2f0928d2a0600ac1118e7d143258fc3628a20a62f212421245bb85d654c41b083e5075616ec07f80fb032212e418a809c8b7701d422185bb0b5e064418a91f702960044ab74fe78f861d1a309c04d05ed11d68b782f2883f013ca5f42eb85d6107c7f39531054211d423b86a526ae4c5a23ad5311fce107c17585910c2603d41e48191290612e42b48481214210ac0a0854508e92c463708b10a7371d6c38650a1876203ec1e4927525793f9e20f82eb214211dc7f385e50f4210aa7f3c5910f860bac942841f1fce4a7485084770e8e0eac3b784030d4a1fcc1f7842b2a1a17a4a9282f2a143107c7f3929d05d64a1434d86130fe610ac23a9643075616442a295712906121407f80fb0792544c04e4fe78766107c1759285030e1e84946441f85d61f0c2c890a1083e0ec40dd8fe708ee11e4024804d2a160e34178854527360fbcab3d45b06d54e6e2c886a50c5a1d1c74792c58332282450389ff273227da7f3c41f03760ec42c887c305d64284350869b046e08d40228049071a4dec23a82f10d7a147419b87471d1e120e0cc8a091fce27da20fc59105d64b1423b8479083a107c026804f2a620eac24186510d4a0fbc9cd4483890655c42a255318f8616443a352c58b221f0c17586110c2603fc96254cf8752446aa30d56714114b160098015097245ec2e582bd0e8e0eac1e4809ca1434a14097942085d7428417586a10b22533c1f782a107560f9ca8692c52a625182ab3ca0713fe27f44f8966513ed54c63b784052a620642962c3ab087212cc2c892c52b7611eaa67d0a12c855186962847aa44303fc15350a187660bac35087c30b221d1c1f782a12a1a01d42028591258a11ec42490a129d64a32850c3b3030204b41854849876604bc02481808d6b537c36744a39ff640fc0f18e9e8877562474a81e51d5d0baea678439087612cc20287c30b2259c41d592c50d6a0bac34d847b0bca128c215946126ae070cb2d8133023a009414787170c7d0bae7479323075601d420284450d4a184c44e95491d1e1be429d83ab0b220cdc1f282eb095212b42b18095253a4af4102821d21424a449bd8e7d0d7a58fa175d2770b12488427994612cb604cc08e82eb004a1aec42485caa8c30aecab3522184720e44a7a46b5ace2164496283ab299e10e421d84b3080a1ad434d965d08f651842f2804d009e162491082f88d6b59c47478439002256bc2c883ab299e12cc35286132cce1ad2b38d4cf2c8559be35d85caa8ef16cca3b565d8026004415e95670c7e1622a36c48f0ba251b2addc01128c2013402785892ace0bc235ac0110d6a546c2c495672b76012cb2e5567871e0af4ab354cf8b224b14a6756698766544c17a82f3034e540aa67d6690766533c352847b0946179421584a7030d533eb3483b3087210ec22287c30b221a6c309889d0a761d1cb389549040a3a3c37c9323076601d4202833707ca59bc0c8814b23ee0c5401294210402158c2e594cf0d76087435e90a11cfa58fe5118a111fcf4f84994870e9cfb3f9c74981df1cf93f9e0f681e71fcd428684c90a1207e3fec8488e9f03c658fab38c4b3113a59b41d98405251a0604096966f2a1a0c2ab37c3e52cd559b62c384a8acd70ecc03a84050302061c16f8563072646d404d9502a7374e6c17b5669825e00441d9843900ea1f0c2c887471d1e06040a586b52ccf0f940c856658c764e6205ec0bd0051598e0f39252a8e716bca395661ac962854b269138acbf03bc99b565da4420bcab2dc2f9243655ba85ed0bd219d59660469657807a043a3e1c2510f85595606a8112a6f70ec49bd565385760be2b28c39b07320e7457454cd80de010404542e385c65332990c71505724c823e1c7c30e7a590ab27d64f2ca207840f78e94aca3412c0f18eaeac9f402c7f481e91cfd59362618a16ac9740a476e81e320cd590e0ce819913f156062f486cea97f0ec4024804d297d088eb228222aa5f410475081e92109428eb1981909ecf149c2978cca844740fc8518e9f21223d9c7fd81e30445546ea8d86a4a4f749ec11b8235008a54ba9d8c07100e656025aed3b116b957262b98571198d53b61d992bda36a53b41c945398a5e14e45454b5d94824af4b218b5c8d6b560cae486b50bc6177435256498b7616bc367550d834e06b4a8656478c8e54faa51c0c1294554362e485b72a19591684c8e9f08aa42422e0c3b30b82534ca6f564384f2284ab20c5730ae215bc686563f891e4712ab7c1c32add58c61ac83431421588617a86b12a094ec69d88a25050a2832b0fc53b0e1956c61cc839d147155761ce911aaa0b))))) (q (q (q (ReplayFast.packedGroup 6 0x7a498f5697918218d445356959b92079c6ef567184862daa28cc4450a325a5473d96712d2e113c2258df4ad2f352c2238d44ace3146422296951cf659c46a48df308aa380ab4ac445084e5a4e2b485630956524c2545691ac862a040cb8a028a330e2c28c806900d60652b47ce071bf2111c70a4519888a146217fc2ff07be2e0ab46c44d1c0d06fe1c88385037e07142f38238ad174aec9708122accf5a14b338df8acfb5a140d385ed214236fc3b78dd503ce59f2b44c5690ac6524493584aeace35a14b4496711bf1074e0d186af060e16b43cd81d2ad135a14a328d51088a5a1e0378518ad0b069c2f095f4a8cb115470a5323a646519443650a18e321c5c20290a0ad071224a3f55018e2e5402b40c7170e2a183437a45038096140ab3fc7170e2a59faad0c7170e2a5682b3fc60b0a121bd26b9ce191c0612dc6b956078e2e0ba4b0342678cfe099ab3ec5cf0c0e38d410280591baa099c3408e14acf71b7c72651eba3d620eaafac7190e2e1014afa5679808e0894b3bc103251949062029240aceb1c5c3675673892a48bab38c445084d59be60886df182d59ae700844b1aad59a61c2838b0e2a0fc43a255698e2e1c54ab456678bda490ab32c59d2515173e38c8717034e100c2f685ca8827173c26f848f0825598e7038df90896354243bc5fb03be05cc43b949aacc3598455c863b1535598631c863715390006223848f0ba210cc000922eacbb160c2d0565b875a0a841fa564d8c8e1a9a0dcc5d90371591603592e0ac7f1a04133555faabe07a40f08e88ac1f0b3c1688faeabf3030425655f183c2411aa44c031291149ae112876e9fd701640f38080907717ec9354833892a00dc41d88329d2f2a3c2618a9a9d033fac7408eb103c23a5a7f5d5f103de07a47f555f1a01a078c82655e1a3e610620dcc1b908312a262648a88abb301b40ec55c780325782addc3ab05be0fca5b3c63916cd53fe1e494feaaff0ad4af8552da46a54b2246c52f0d8a15f438884d50b16501c41088230ef64604273871f0e360dcc246855c90ab0a241f04815902a2152ab5d45b13ed4fb69ca86cd27d91026ab58408831355fc2b1818884eb0f4c13a45bb873616eaac4c1072bb153be1d79590a91b15cca7746bb875a5232161c2c30d7550261409408a757573c9d5486b8b1e21aa90ac44724294bee03892faa69701c49a545f980ce17e2ab7c33b06d555261d995032a260be2a9fc3c1181539f60ef9062894739f425155318d8a413a89ec50b227954be1de83bb0772305aa8dc0ef097d4d5e9ab9530813b10140d4809caa1f424430d550b85e6186417854f7874e1c7aa73c1f103d639fa2ddc3a50b7552fe0778110a6f745fcab25357ac7200aa473c8e70d8a23e2967d3fb145549ee2b484bca47b5284a7b513d80f2110a850c60f0b9540fe0f19062883f107c21248478e4246041de944683130ec417381888faf53a476e46618b5e110a29cd1e1054d1026196923d28690b7e1c3837f05e5037602a80dc805700ac3e1859103260f243a341b3803e0044068402b85be0ec401586990cc2199434a86910f8654c40d9954885bb047409941b3836612dc25a83e506c2020c1b083b124e2164407d8191108e1f5c2a5840905ba14e2204c0270812052a3ebc0f508f211dc3eb85450806107438b81412141211e0c880fb0b2240fc2c48847072253d4174850708f249ea0d9c3b12a9254fc25b83e506c206ccabe8083227a164493e84770a9649ee29d9660a4e3069ca734847a07e211c2c48389072206ac0dd960ea2fb067444d513daafa0ec40d98235046e4dec1c881ab025a05fca91503f876208d4a878238908f0ec493d42df85be00ac34c917c8faf11dc201841b0b950b7e07d80f50056099434c84b7096a19b434a86910f861644a9883ab07ca0d840c894df0106211c16f87d7207e152c96785398a7252fa81fc4770806107420d92912a2655ba3ebc5872cda51743b7848311024efc441827911110b7e2c8903f29ca1f5c2af85630a260e4c2a582df08ee57e40c04f098ad212e24fdc3ab24e116ee1d48be085d7066443e42dd837a0ec407a81a703760b74174945f0616080437c966e8447229c26188a0805700ac175953104460a849ab8647090203d407d83c90322520c25c950b0192546a204c4090b8e16f437b851283670ec416e82e7284206042b181b28907540c0c24223805654c41508e8f07620bac07f80f501f60f241f8942f0a7616442a587c3090618b434d909f0446592c2dd8d4f2afd120e2c8854b066e1f0c33d86a5201254bc4fd80cf037601149bd86bd090527ee1028f0913f644f4769966320c127ee0cc89faaa5f0644a4183b12afa542c94284b9284215a48da9502aa172184300945f0b6e186a21dc43b2a5d53a6886844b2255539e0d58234a8ab179c32852cf884e59b4a7384aca55f3bf4a2d886c93f727f426189fa813b183c31f4073a9d2146a015c09d259e1a8434f802b05d61f0c2c8874707560a6c039853b28aa542a039d2af00e5542e2c8854b2a164a7402394beaa1712b421394bfac9652faa2ad4530ca6161ca2a945d01f659a204ed2cf0d4200ac17587c30b221d1c1d5829b07ce14eca85928529c612e404e82b9207d542ea8685910a9647d4a858191001247f481f550ba3ea01d420280f50322540c0048181251a) (ReplayFast.packedGroup 6 0x37c33e86210c5a14646fc85d1091e18bc6ea85eb03864e0410280611ad117ae31680df0cfa37e4247862f1baa01bc020840507220e3c2b381a70bd617c4233968b299a00a408380e68be338dc06f8df9091e17441fd86212d26146471084df082626d43ed86bf0ea217d42f887071b7e38e41698de68d7f137c35f8d0c8c5f37e432a96930a3209dc3528ced08ce388431785eb1c6e137c685462f8a325a4c67682770caa0e2c0d390a1298236fc8df8243186d18462f785fd0bfe180c7058e0f1b72188435781a30ea10bbe92b8fea84bb079c02c92611fd5037e0008e032d0a385201cc71928a9000600080391c2901868e78036807310b478480010bc248ec34a8e1e80031b7401c96930a321c6438b81a716f601842f085fd24da172c00a84f301be48ec1c883850cf61a5c34a823904ba123c6ef80011aee076cb4a935f1aad097634b8dd70c22076c6e081e726be354a06fc7190d1e1922030c6dd1a762dec36e9693085a146403087671c66037c3068dd501b21a0c676847700d24dbc0808e3b0eae35a206fc7671c66174428c825d1b7e1844b3c890f1ad101861778061292635a2030c2ef0cf62dec36e80390a32243434c8e331baa35a40008d7503b636fc0f3862f1aa100062e88061099a48544018801000620dc8e9922d0eea000406f85a904f218f2317c0690c5d243617796930d5610b42b48d69008e0894b3b84ba85df2dec36e842d0a3215a448682ef1c6636fc2e8890fa65a00da3abc0a307220e1413b82390e2e1c547198d750ba200dc10681db0fb62fdc6df922d107613bc36f87571c7124365bd86911c751d9e38c96088dbb5a4c21687191bf2178436e8d7f1bf51b766fc8df5085a1c642b487150dba19ec33e86831bfa3734372c5fd0cf2098425d46dd96f618443168df90bc237d4b49871907221c5c1c281a70bfa172c00a81c30dba358411c84930d2e26fa36ecdf90bc21c5c38c85fd03b636dc9368039270237340f38d450c5f04049b74611885a18362b484ba837f1c642f382270ca100e601c9693085a1c640df8dfb0bce192478486911c0106fe01c81bf1bf10bbe0ed84ba837f00e4b4985190e321c5c0d385e10c1a0bbc0df8dff0bfe172c49189130c6a247a306c42d0e321c5c48685cb0bab17f478441bf834e146401c85e105de37d4b49842d0e2a06fc2498d61270237343418bbf28f61b8436f91eb1b6d0bbe2168e01038b1a5478441bf8db61c6438b87150ace244c3b385cb0a2614fc0e28e0080735a4c1fe85190e321c5c38a81a7037e00e417785d10baa1784306848f172e2eac489890f175a48bc2e587db0bde17f42ff8611175219f43178e450dba1d42306c5d50bc20bbc0df96930a32069cb3a87190e2e386c72484e51b0e2ecc48b86350b9618445d845d585de06fcb4985d50bd6385471b848f09ca2e8a2eac2ef0ba206fc01c969307fa146438c87170e2a069c2ea8e15091e2eac489890f175a48bc5d4862f0b961f6c33e85ef105a38d43a892650c0a36fc71c86e52039175633d82ef0ba206fc01c9693085a146438b81a71c2a123c5cb8913245e11dc3ef80411072070c1029333295e38d2177d6930e320bbc6c18e1685df06fcb4985192a022e9430685d509ca2e6448b8d391c6635641774d398e321c5c0d394930bce35a42e586110c912e962488ba309ca38fc5bd93311c6d2dce9328f088ecf2eb436f8ba48c1b38fca498d6e85df146469c94931aa6016c0199469262907163088742837f07141779693085a14643068e1b037e2dcc6b2876708ee39223b3c2ef1c361d9c7138e168ecf178438c87670c912dce1778e1b0a321c641c887170716069ca498e171b0a374470a85e125fa392492789230b96180c2fe8dbb04da38641218b72a49f1c6438b8e1f2cd218442e586c5122d39265cc86c5173d3616b49842d0a324e0411285e108ee2e7c5cb863b16bd06fe30681c52d2606fc6e88d851aca089408392aa9b0b1834b4981c51b0a385c1778e1b1c4f12546c3cbab0d8a2e8a0dfc04b04ee389c1738e711b0e06fa713c2ef1c36378c71387071c25389e1c58e15271a06426c3c135026e02fcaf34037806e59ca6c2c7191b07179c3248e150ecf1a6c70f460d838a0bbcb49842d0e32183424784911a7617843b38d591aff19243478f089ab3178428c87190e2e069c71f8d6b2702375c6ac85cb0c0617f46e093591c793566486891708e2137c71347678bc20bbc28c87190e2e069c69c94931c7e354c2ea805b006602043b391d3082e496c71e85fd0b961b144914d398bc2146438c8d391ad600cc324868f24b635b269dc491091e35a4a498e328c1b0714b49842d0a32158c5cb8ba30c1a4bf417384771ce204d481296988c1b5a4c5d586c5038a5a4c177860d1c6d2dee2168f088c1b37b448987190e2e0e2c1c781a70bc2172c30185ff066237147248301170d0716b498d7f0c1a07145d18bab2c0e493a306c48f0922360ca498d58838b5a4c6bf860d0e2e1b3c6bf842d0a321c6438b8385071e069c6c382f52d36071400a8041008e172c69d84771ab21e4c2fe8d848c1b0e141c785e70bd656cc6c18d87091e2e8c5d586cd16f50c7e38b87150c1a0c7c37b569b973e2e643668b78ad33010417395e7026d563e1c58190971313d41818b8884bb1c6438a825d2b1d45de0259176a63f)) (q (ReplayFast.packedGroup 6 0x387a321d20d0b2d18462ce86430c2210142d186952509190e30885bd0b6a185a31ec73f0b4518be2c2843c8c4f0a4c8d946118c4e13343084627880a100c239461185ca22822fcc5f9137e18ec4a245f98c6a18dc49a45f183be419a2f6c3c724a1167e2c2859e882f0eb49ef42e5802a007417284168baf53a4228845721f117562248ebe882f105c2ea41b9807606e22eac4050806175475e8ec9088e3b4a2eac40508061754227845521ed175620284032206112c88f45d1abca458a2e7c3d3032516e62c1945c882f105c20284030b723ae42268eba8b73114c2248ec6882f115c20b45a98b0242cca4245a58c2e11ca28cc59923511336202840701de12ea258c3ab07e911e633484b8887b1c548d44417880a100c22c845121e90bbe2d785b90c9905ce0b985a90c790ba60958127159509765be8129158106fe03692e08313016c018878a82cf0e9c31b85730e41037e248862680c3175c10493a7271d013e223932d2b4900e631195fb0c9100de1408688805f00ec20b402d8c860006017802d1c2600042e793870072378c1748e1b0e0200da01cc705006f38742ff8e14805f00bc0168e14805f00042358426805b00b401b80010b9e4e1c2f6876f08060e2c2b3802f007211bc2368e331c0e3884a4994911ad2013c1fb9177031238dc6c0916f09c6191c03080df0c0a38e428984f102f22d0206fcdbf1baa0e441c5826d1c6a1a041218c3c80c31c6438b8b72809f00b4000803908de00dc71994911baa11b4710802f1c0e173c2f684030a321c6438b8de7009e2dcc6df404f83ca4b949ac8e390c0a38d2017c0010816599a016c037000217b4016804f22ee018401796852cfa5244719402f8002173c2f785191c12381c6be94910bfa180c0178dcf1c1609746dc407d863a50ba030c02d00c1013e016804f00c33524b428d50809f00b400085cf009e180c3078e06809f013c01680010ede08142e7967d1c0e373c6f08db90bfa07c402c963f1c15013e01680370002524470496851c6500b6030842d0e32000420187170bda2dcc00085cf005a013c6a086811aa217f46aa404f805a00dc28c804f0d02037c71e8dc300fa524c98781be81bf00042e785190bfa38cc6df9493261e35a2027c02d0cf600dc28c8dd70ece12246d8867b0e2a377c99585910e8500b601b80010b9e1464177802d1bae37546d894930bfa357c6ec87931b961ccc97e87e91af620140b384cd1ba6122421e402d8a3200042e782ef006e17bc01685fd1c6636fca4981e7009e1f92016c05b0002173c2f78519005a36fc6e180df03e210cc6da87e925fa20146bc947f02ce12246de843d88d639ea016c0370002173c28c81e726b238f471a94930bfe06fc722802d0bf10bbe21685d51aa106fe6af93591ad9037e01b8dc11b86524c3c98d5c809f00b46b44037806e037c6a880010ede18b41c8838500c208e40df8001009e15a425884ba837f00043b78463299a030c73d40df8002173cb4285d4816f158cb32407d9bb2079c6e14037806e01f400085cf00c259f42ea84790071020602c81e704cd01860308000806f000401b8061ad1245ba01bc0010102173c03086050c1200e422f846b006e146438a8e071baa36fc71c868303ce2efc5da86e70ee5020600080610bda100c38b81a7295d0186000803908be3c2201cc427000100de000842700021dbc8b785690ac618b425780b70b9e013c2018567034e117c784860528be146a000c00100c247d403d85f1034e000403090a10b9a00e4b42803701be14646fc8dd50066123c9178683257d018601c80012d0a00dc06f851900c237e46ea8dbf0066174424782ef245d018601c80012d0a00dc06f85191bf236fc01985d1091e016491787df0fc620143b6808103d2379c38a84cb099a164433d8e3b07de1d2201cc0012d0a38cc01c80012d0a037ca498061092235a2030c0012d0a37e201cc0012d260e441c581a7007237ec21e85e7037e19548508dcd00c209b46db824316d900e60009685080a00dcb4985190e2e069c0198e330bce06fc3b3803927d642846ea85ef0c0e36fc71a825d84860972030c06100025a146ea406180025a1420280372d261c5c0d381e71c6636fc3b380390c1e4faa000c0011c0e00dc0008df30066037cb498519034e17842d28e090ba2123c91787df1072018410286111c1618bc33d923a8c2319f49994061800237cc06f85a51c12123c01b80330a32174491787db105a17841fd87190e2e069c72084f3002a172c2ff86030c22383c6dc8e0d263e0ba46f0403781be5a4c00081a700c21784b428df3006e1694704848f1e1218be38c87170bfa172c4df86951c21169600096852d261d9c34d8e10806f00040309685006e373c06f96930cf61a0c3b38e08806f018400096851a9216941028df30bc2037cb4985190e3215a438a81a7037e4e047048d630ba2123c01b87df107218bc33d867d0dca382a317c7190e2e4ccc70585fd0d2e26fc2e540618002018470345eb8ad24932258c069096110f620287190e2e069c6fd8dfd0bce181c2e5406180c2101406f96930a321c641c887170716069c7198df91aa2524c2f381bf1ad242842e58dd5092236fc3038e3504da090c6138467087a388461985251861018603085eb1c6917c6813825b24f517ae1c581c3896e064a030cd510082) (q (ReplayFast.packedGroup 6 0x23e68c4966a860737bc71d88f9000236bc1818ddf03d60e141c788e71c960bcc9258b8091cf1c5c47348f9800236bc38b82c705a24c1c72548e78bba1b3a466c44d1c3d230601f9224903716bc37a43039c7600541818def000236bc38c8717070a0e3c40d8dc903c2242c43f8e4d0bfe172c2ee90912d36392a43fc38b071e1b6c19892269037562443f88c08607387c6f780011b5e15a41c58563071e23346e481e11c76239c7008453088e38bc70881f510364dc46cb83331c9a390c2548303091e2e1a473ce1f119a38ec6f780011b5e37240f085690ac6010c97988e71c5e1134708937926e2041c25748e78bbe37bc0008daf070a0e2c1c7923f25861fc497782f12c1e365c1998e4d06062dd2466d2c71c7615a47a984bc918f00046d788cd1bde07bc0f088c6919b00046d788cd1aae078c71d88d39b923ed4ac748cd8ad24b84037924c918f355c0df8dc89183390c70f80011b5e0e442b483850ac612bc6b8823b0926083c5f248bba75a4ea463148b5823a46ac1bf8184915b161494085070321229e1888511097d228624084af294a47b244dc3a9014a46f2446c38d07060bc205ec7150e8902c600a80b10179221e00a80b923a10ba61ab835d16ed0976174825c8d633d9cae042c18d620b0243ec87d110e3c8c2478f1c910f124c24a910290fb44ec7968491221d1fe640587f88edb1b142bc886a8c5f13d472646118ac616822fccdd903da35522c4c3c50b11171e1b091fc8b8716349ee45bd9e82586c85b45b9878e0a4c8df45b5817e08ca2d2c64327c116261b0939c8a330f2449144cd9dd6078c83a4479a33e11e40f581df209511e684281e1208110f68e98778880b0f1c14d83f085cb3b6c0f19064804f00046d18d9d09be36aa011c3911511005600a9482803b46ec9fd4015803a1db401385852352168400e876d004e16141c28187099a00041c882e5002a008c34c8691046a16e406844038af2135409593ec804f00743b680270b060b942dc86910b41009e01382e5003a1db43a080150046100c23c82e5003a1db43a085c30b6a101435d86508807229c172801d0eda009c3a082eb0805101e0f681df1d29100e20180270b8616d400a802301aa194420285b50b8e1b3c4608887115a029431d86c51e691016172801d0eda1d0430885bd0b6a0a9408994810d55100e20282e5003a1db401387410b6a171c20186cf11ce45d488e848f22a51016172801d0eda009c3a085c30b6a1944175c3c92cb5009e01384cd1135009e266802684473f8c7f981e71cf100ae2488f30804f065c43e401d899a45f4266840705ca005401183c9004e0344b2d8695099a088c00e402785d6170c172840507921334013801500464c748e38563026e00acb2d94ef04064cf2015c3c903224dfc01544058cda0b92111c4cd0caa10f42c682e5080e229c336888d07861cb443791810446101400a84030b12226c1e4819111824fec44385192cb5162646094a71159146634a937f08ed11e635d80d4887b0b9423c84cd118d007600e8405002a100c043890d08ee2282203c407080610f4b3682eb899a0baa21ec4cd05ca18b43238199087a1a4434987770b1223042b985190e411626201840705ca18b43238199087a161c25580a30d221a4c3bb847910ba21948bf87a70b12253c4d2848b2a2a25822c4c2e50caa163439683bd078619b44aa4519873a0e9c498443d85ca11e432a88ff11f223342c68573074e19b439088d310ba0f0c9e142e5926a1c5417285890c5e10f42dc83d7295a1464ac9887d11765a5c45681291f5910f62e185b50c92160c21e4589926a1db42fc87150b1222d42d24589928a24d44a5874d0bf226fc2c49639122d162638a8588937f1db42d2876d0806497c17549458eda252c3a685c30b6a192c32489452c720baa4a5cb7b1269169612885a48bf324d41eb843d129626fc56082e5002a008c5b6862f295a160c06795930bf23c9c7c8817910f9252e4a5893505ca10f42cc874c937f2b044df494bac72252a4dfc5c30b6a192a4a5c935137e2b04aed82eb0eda005401381330b8616d432585c7087a160c2fc8f270d9e3e448a6817911cd16262c491a88bf317e44f4894b0c7227124dfc9350c5e0b942a59639137d2b0649a82e5158218bc38a85b5172e0f2c45a85c30c922e644df854a97330ed405f829f030208dc8bb8922972f24d4560862f0e9a2dee1728b6d87ae0644a8894aa95832db4560893505ca2dec38a85c30b6a146421e85830c925a5c8a84b7b90fa06643b6468b85021a2a4dfc5bd0b6a101400e8015080626fa5b9c3ad26ed2db612889349583133445d4a89800208d24dfc61729b526d60008391070a0a4c11a4945880e100c2c380cb09550b9617289358b8616f48f08678922f170c2da84032bb6192c25645a5922e22ea172c5a505c9248e1d783f085cb0b9412888a08b4b16f42da84050806169248fc0ed2045245e26388a692270e74a12490f9d2e131c544490d880a100ca2847378f861cda45ac587235120e61e8819129560c8404847e586c20fca23cc405080e11e23c9c0bf021d1e2e20690948edb133445a42f587560bd23b3c58728751d5e36287048ea30d240e590508e67400c7f681e71d091c161ce93d28dcb0e8c8d7939485eb0ae41b082f48dbb0ae41b086bf878a0cba344ce01088e) (ReplayFast.packedGroup 6 0x38840d1865109121de43f18759036e0b1c3688e3709be0b1c38b86d719ee1b1c71b41a3804e38840008da50bb200ec2f18e37259a1f8c3ac93ad036d037e38a80df0cf61a0471a91e129e1037e1c58191032600046d280df1ad200ec38a81c51c6a068c0e18489087a200a0e2c69129e2457454741c3ad06068ea3992b7227a354492d8e06807300e400083910ad20e142b184ab28f900e60b283910716159c01e803927261834135886d05a610a4959851680731c5401c94f082cb01bc2f5415b802a00f41c78567035206fc03692d32576048c9ed4039807a1c6438a86790072181c95380c32991018e01380631bf1020689e819080c7009c71985630ad212a4000839104ee0e1411a80270716369470a820b091e1a0c5f28bf3088e1a940e18e06804f0e2c0138fb5032101861068d5a804f05240e291a10c0215a42b18063113a187498892b509521a840138dd31ba2375c6e68ddb091e114c26f8ce8804f0e441c5826d0c02186c2e68001070a08d430e867b0ac615a444e84a9085a020425e80d9256e018401380071ae6056c6dd40278002009c6d48dc31c7a05946fe81df091e2d82013c0010346090c0ad80271b4e36742478c30834737046db8d5d08a620ca0adc1df04862dac2998b6e80c300047148da31b7a38ac6b381df04860182040c391071609b40008385046a02040ad81a303a6384c22a8d4e83a7115c2298d4a8347068c0e9820b060259c46e041d38002366401382431851068e5af8be70602009a0adc00107220e1411a8da90bf235547148e1902ca11645af4063acfe0e3c1c581f5066a18040008391070a227495c9311256a186c97f82350b9a068c0ad8da91b32369c6d68d8d1b3a36ac12185f50c42018c1fd81d282b7158c2b484a9071e0e2c19a871502b636ec6e38dc11b6e082c2478bf70dc22f4a0adc1df0606056c0318307000a3914105826682b7077c6ca815b1b250c0e5b48b5b048605920d1c5630ad212a41c7838b066a00046d88dd11bae366c6ec8ddd1b9a363c6ed81a30bea1884247803b07f60c1c3578c9f102e1b14af04081800236dc6fd8d451b3a37f41058080809f36c46e88dd7009e3732180c1df03da34fa16ac0011b62366c0f18d40838b05240e2861c82cb00046d4820b1c79056e121820b16ad054e2fd8067086d05260008daf02b6384471d82d5118e362c0a98e010bb20594717844925ee1f6c91681491b92019c41d92eb09de0c0c72641498292056c7088e3b05aa059471788c71b1600046d781531c02176422492f70fb648b418f8d5709c23ed418082d31b2e18bc678431f800236bc0f185411b920c7c726416585aa38ec0a480011b5e05946ab81e311a5059671d814905aa056c0008daf02ca377c0ef8dc90602151a0a9c2d51c76056c0008daf0ac6159c2ef92ef02a610c43018dc903c6355c3f8854882a700540ad8e111c760b542ef92ef1c9a231c6c580011b5e1c6438b85671c5e144c27884e31356172c3018dc903c6355c02192bb02a6365a271ce2f02b6233470842d585aa38ec0ad8e110292159c27185ff2ad20c0c19086ff0a29138e16a815b1c22159c27185130a361a243f88d57089e387a37fc4310d11138e16a815b1c22151c4668e2e86071c5c38a85ff0de90b5638a830309de0b546e496812cf62e8216ac0151c76138c72385fd060613bc0ad8e11000236bc38c87170e2a242c5cf8ba1256a172c72585cd0bbe380416a8795203a0bf437386ff1c99138e0ad86551e110c0e0ad83031e110c062b38300860700545cd8e3b02b638440a480011b5e1c6438b85670bfa242c5cf92b50b96392c2e685df1c020b543f3883b1b920c067da831f0a350b5601d91d323e200bc36681b682cb056c2b4882f0975056e71d8165118e362c0ad8e4d000236bc2b4838507161c541c78601256a392c17c82d5060238042728c730e0238bc0fa861d0dc2312c19a807b24064fcc52d4301802a362c0008daf1c960b541c7838505f21c6438b85df0862172c71784e312cd05bea56808882cb0e2c0c881650f3e38ba0b2c1651c0205bc2298e1e82df00540ad8e4d1c76180438c871702de242c2e5416f8bba1c047254165913a38ea0adc0092b1d05260a48def1c7655a4726870311ce392a0a4ce3b02b606a40b78e112142183c0a48def000236bc1818d5703de00c41c5838f0bba177c7258e0102ca1e3c8f9930d1c5e481489e833282df00540ad81a90e321c5c71d86030ee6172a0adc2fd1bde00046d783031aae07bc018838b0e2a0e3c6e48331065e0024708901d0f2a47c40b2816f1c9638bc28688fe829337bc0008daf0606355c0f7803107161c541c7815b05fa0c0447c8dc9065e052403c8e11203a1e548f881651c9623fe9688e3a91f30e2ca7d47739bde00046d783031aae07bc1c2838f0bba177c8488e4b2cd60b445bc430187160e3c19880770665056e6f780011b5e0c0c6ab81ef0ace056c03d80771c22365c1808e4d0a362e22180c7170e2a453a0adc15b1c9a0c04ad08e10860337242fd815b1c9a37bc0008daf0606355c0f780310e2e1c540b78e2f0602392c0b28789105a07349c28d9700e214346bb86ff0492181472343018e2a570a0adcdc900a637bc0008daf0606355c0f78031060249cc3ca91f102ca392c0ad80791c2223e43b9415b9bde0c0c6ab815b1b2d)))) (q (q (ReplayFast.packedGroup 6 0x46e44b747b982da3e6a3cac2230f1f3a740f1903c85a33dcc7d482d11ea91e363a0965c8f131b1c47a4779835606b41d683928ee725bc36389de8ed322f4363888e8deb06a40d386f48eb307b40ef8e988e331c640ce819911b51c66476819713251c0e381816302d605b472f47038e063ab40b08e668e0705a40af8f6e86ef219443487a70ec2578c1bb83e08dff17142db8f29076a192493846fb91ea18dc46546bf835206b435f46f5ac9e2412378c6f10dea3e1422a8f788deb112c2278f7a8de3398c73084471cc91bbe2db85c90d9d1abe4bb863712e51ab635786ad12ed1abe36386ae8dd724a436389468daf241436389208d5f1b244e746ad8d8a259a344c3c5075e46d2335c66b0e7119ce55b86e114e119c60388079102519beb308a2f146e18d451c466384e2573c07b41a388f22402011c0010722008c11986910345197600b800d019d194638885790ea5186630c85eb995217ac0ce8c888c7f03bc0c7462f87ae408c0e18481235518861e985128c3329cc2f58c8927762f5c6578ca506ba0e64a53886922ba1d8460a860d84f648da305c1252841181e364886a8bf30ebc2c287650a9206122f5d63914e5172e36484ea817b1bbc37580bc8a931f2c25593628a830f24b0845178e7e0f2c39a4513832600540c844f18d8e0d44a9644e38ce619bc05e406188aa0182117c21f045e0e4a270c919127606bc4b544df8066115402c946a8957025402280148953064c1bf8186805f1764270802e8907188c30380bc887b12b442f8006886f1c541eb91aa8863107406384aa881713542c584f883a31bec99086f4802b00540e8438f802a53fa199c01509050cc600a9548863f0054a89430b802a4af2181c01529d90bfe00a9502859f0054ae5426b802a561a133c0150ce108f600a94ea83a70054abb41c5802a54920e1c015061503de00a80f6836f005437841a3802a4eaa0c4c0150cc505be00a945e82cb005431f415b802a4f6a0a4c01525f5038600a934a81bf005493a40bd802a172a014c015005102de8c88a78813b516c2a3408babda529a040c57927d900c6070833303a9009e018814925720524013803107160e141f885692b1e020405e81f50d2a12e2041c03f251d02061c5838507e202da02bc5db0071013e0278dce80731a6c3254031804e00e402b80011b4a379c6ea81eb071600c46fc808101162de416780831b01022e02b8001070a0e2c1c782f1010759140c84031800236946f38dd503d60e141c780832a1600c2041c0011b4a0b441678e370c323602040c08108165a3a040c057000236946f38dd503d60e141c5838f0116020416882cf1c6e3604b2286191b2237e404183f11b7e0cbc17f408b80de00041c2838f25c20bc2040c0011b4a379c6ea81eb0e2e0e2c38a838f006237e404180811b7e379c1c5838f1c720cc4a37408387160e3c4368e1508a63884285932280af00046d28de71baa07ac1c2838f1aa2020c1798e3705a22de401894651bf100c66ea80011b4a015c5ac820b041200c2041c0011aa236946f38dd503d6020c70a809d142a037c6df808b10fe38e206fc90b0ad242848fa85e327e638cc3418b9c810700046d28de71baa07ac1c2838b01060fc41ef8b8c8107020cb31409d88aa020c6fc408b8e2e0e2c38a838f01030024305832f0ded00e60138de7007205a46a8407d812a064a030d21724ae197201cc38b007208f40c94039804e36440ab8de6806335a44048e32804f009c0188dd51c2a052403e8dbf00720fbc0008da5071602f4945867b032616444178d5100b25224907876880730524013803101023754030808b007235440aa879f1b2101861f78e150ad2158c38a8e2108a61164b468df91aa201bc021859d00c1022e2b4882f097901863a4808b0d3e041c03040838e2e5602040cdd507de1a6405e407d80fa0e2c0c9838b01060c740c8407d9e120e2c2148190807338546a8844f1c0d00c601c803100fa010c1c5816e80fb0594018406383be36fa030c4af084900c601c802702920004018806100c6369470a8e331aa2381c2e981ed089e0622031c27700ae1c642f2864b0d223c22030c00100c220246d282091ad10186719800104163692018c039004e05240008063006236941058e328063018403180011b4a38547198d510d06174c0f68031036a1e343dc880505220f649378489099e1644945406180c609dc02b85690ac612bc0308e151c6635a4341849317e628bca3a86a480c3000403e80611b4d01f610582091ad5018e13b80570e321c5c2f288090c96194433d8691013a00046d28d511ad238d46df84070412494a02bc00107220e141198809004500e600a802700021c5c0318da51c2a37e42ec8039040a01f46a8845503da522c0c4805300aa015c02c8e071aea36446df84b7063a06a430791e91c6a4fac0788681151d01f61c88277070a000411982051b4a176401d815b1b7e077c0da8789010201f47034081888e4c2203ec03d071601bc0448101032500e60138df91c2a018c13b814907161c5403e844708aa114c7038d511c4201bc01c80df24f602042b4856328e64e4c25540df8d2253c201cc39107161ab41388691007101f601380011b4a0e2c06f81df03da36fc6a8808f032606448ae807c81bf009c6fc80011b4a176401d8e1500c6052438c871701be) (ReplayFast.packedGroup 6 0x4cc7ac949b1f051bde2f6889700c61abca0986fa80c717b4031889704fe2202344c997050223c2031c27700c60914053406380c609161bf94ac80c709dc0d381ab0b6a17b42df81a90b9249c4098862d0d36018c1db83cf0df6236c4d0899b12f61bdca4286e110ba45fc3948243048a03bc79f419b9212066c4644063a36a018c37d89088337066c48d45ed8356069c13b83ad24e208cc2f686472c7209dc31685b9002600840678689117a230c44987770e8222c49cc88a88d1309dc34483c507ea1a6c03188808bdb0eb413b80a7116e0a0444045b9835606b438a83cb0725129e11f81a9002606ac0d385b911ae0eb42f689b5004e08cc93b84450912129c25b88cb0352069c47d87ed1b3247146db48fb9b3e47146f948f987aa0e4a2dac3b50b6923d613b8039125a240413f888304da249a0dac5c50b7e0f2c93c40a78b8a16dc0d581a704664db49384035806a029c0da48f192122474141890291db09b4481483b835220ec474d0b103be41d2473c1a9034e088c0ef81ed1d151de63bc803891c73ca445142478dc2091a46bc3c70ef1235629f859c91a70d144834789a03615aa12fc5c50b7e097c1f3837f0356069c14a88d30476041c2df85b703520f3c1eb878912a624244cb897b1342072c32b861720e11e262df85b7035217240d386170dee0dacb27891d1206249448383450dc21e22469c3cf045a03bc2e285bf04be233e0c7801b004a042c25f814b119b004c00d843901191aee2df81ab035a0eb4465888907920a7c35d839307d749c498883ea91970eb40d485b905260f1c938877926620faa463c3b7236921fe39d94aa90f3029473748338546043a37dc1970df51f8e077918a8f13195c87746fb91ea0e741ae86fb11f61e24474835310f24574467827f11911e2637d88fb11ea0d741ce88e322361b84a2d88d68df70f5c37d47738e7652a23acc0ef20411beea5688788deb15e436285232a591bae29f85a28d5f067445846ad856a5802270c52d0dc61c2a136c1a903560f4c9f341a38e2607ec32b94b482631c541eb91b480af06a40d390072be2423a027c68f200100e61e485b70b9204c41c280390da2013c1fa86ad0b8a069c6d58ddb041638fc02b8e36809f069c01c85b70b9204c436886eb1b56376c0d492c11b8900e6098838507e213840988361034604c401c8715129a06a40d5804f04f2230c9f3895e8073172438a85bf0dee16dc30b81a9034e013c01c8dc903be36ba01cc5c50b6e06a40d581a70d2a00e413686af1b5236646d682430dc22542357c1a903be371c6e086e1041624aa027c5bf0b6e186c2e281a9034e366c16a8ddf262611a401c804e83470d840d144e182620fac74781a3870a543419b81a287d73754031c1a9034e018c6d242d18ee6251c4a186351265068e38a8921122a24944808907074e56d2098c5b70b920b4427081a30dea46d41d583af07d61b4409885bf0b6e1ab4357861b08e2168c3f18833034e06bc7ab816320551abe31686ab1f5e1abc09386fb11e11bd60d581ad0dea0eac1c946f5834606ac0d686f5072504c6009802502611bd61f585b7035217240d386d10dd642e483e92c12075068e2df85b707e21bd40d18617075624a44a383af11961d640d1c1a9034e068a3acc1a9035606b404891b90e7a1a5449f91b1129a09b442e858d124e45fc1e193e10e56511449546f587e20ebc1d581a90b92069c3ac8479260e21fc8dc8833035e069c1aa86f50f12403a43fc1a7035211e4417c5bf0b6e185a3b9c77313ca18e44e047738c7618dc4de475985a20ebc4908637123a46e43f146f58026009409881990ee60d5c0938f748c2b1854107820d2005185677f820b1e19138616884e10c2a0eac37a87588fc7239c48d47598b6e06a42e481a70da21ccc48090b9041640ea37ac1a9034e1bac36b959504163a240f38ff08c2b0fd4270c2d1035606b41c983eb075606a42e481a709c211e498381a703521ab439944e187d60ebc4648921120218dc48e91b90332246a168d1b507560b4427083eb0c2a0d5c2e285b70352069c37a890500723a02399c7330eb241140f18ea289c30ebc1d585b70b921b4427088d511961e2446388c889c31f8c1d585b70b921b441d785bf0352004c0d3802110fe233430d85a30a7e234c27087330ed220bcb2a44e189c206bc4a39391126d234e1d588ec919b06a40d388cd080e4efa43fc905124221fc48048cd875616dc2e486d1004a0ebc0098131034e23344828921024e1b1c7ab48cd875616dc2e486d10352069c39996390ed11f8e2e485b707561b441d787e30756233447388d311db58e444748d391a6231a473c1991191231e0d481a7118d234e0cc8788919b06a40d3896f0ee6246c463c1af0e6520ce41988d48fc7231c46542d1a36a0eac1d782d107d658e43f148c7833224fa43fc1270b021b1c44d965d122120ee0d39032906706644b7482f833259743b947e39106223c2db85c9034e1b4444081af0ed240ea3dcd00d210e082478b42d185a2185604886150b8a16dc0d481a708f200e4806904d03be421a30ac0910b8a16dc0d481ab0b92241449086d10d8e413c84590e70c961a4413690ed0486240a168c1a9034e0b4423c835712090b4604885c50b6e172401c93070b7e16dc0098025034e04c40b082d10f72235423881990c2a)) (q (ReplayFast.packedGroup 6 0x478412894ad0cf20dfc324805f05a202fc11d405fa0f23d348b8805f0bea09243cb43e78a3e06d417281ad0b8a16fc12894ad07a619e41f3819a8a3f58e40d644bd818254f212fc1ad2c72097a1f3c0ef097906d617281ad0b8a16dc0d485b90e32041c377882f053e0fb41f3864b0a3e1fcc16881b5236920be2dc825f85ca097a377c5b905ca1bba38cc2e50b7206a40d3882f2c9e1bbe1f7825f835a4784a56825f055116e617281ad0b7e16dc0d481a70b72041c37745b9835a16e414a82e50b8a16fc38c810504a20cec33c88ce8ed3557c829901103c63ada2dcc2e5035a16fc2db8769020a041c30b8889111e17142db864d0b71223e2db92a7111e490c256488f8b8a16dc3254889834e20bc819476985ca1c662df85b70352069c377c61709991afe8f09639055116e68a48f330d7e4592245c63b254a4fea172c48b0dde06b42df81a9034e18fc17284bd0d321a5c2d085a3099a204c233913c897b18fc00d8025097e1f8c285902085cb06b43779023054a1d1c0d6863f0dde0a9400d80250e3240841728107119a204c25442e589161bbc0d481a7099a1a5c25f850b05ca001c25e902c85cb06a417284bd20da078c77144bd8b2a06b414e895902d616e2245c1ad054a0a8c14e82771206240448483bb0732122c3e783e10676234a245c1ad053a240c151890103f60a9448483990dde09dc24594a9124a1da448386f70caa12f444d8883833a246a3b4c33b0359122e0d682a512120a7448182a312021bbc34c9337122224849fd863b10ca1e9c245833b0146233a377c0ef03591afe107849312651abe1d393fb0c764e22266c4cd206516e60d48eeb1d36396434b82491de1147e2b191b487d30d6c3ab43e387624c82194c6552ae10c2e43188690f7a1d849fb41e186a20e748cb922306ea47020dac8db1b8207846f441ad835a06d444b83e307d20fbc44081a9002646d46e488b10322078c9bf8d56836b06b419b832904ee06d41dc83bb077a224c44488c320464ba41308321241506d645b88bd073a0f641f087d12302129c45e839d284a228c79488830c6e22a4b0b41ad865222dc13b81ad036a543425388970b6e172444786d10ed20c2c1a88ded118d0c2e44788bd122e17b42be88e3110506d619488b7117a06b413b85c50b6e004c0d5801b00420dfc1c281b50c96220c31b84a70606223c44b88bd232e0f6c377876921cd06d60d683b5094d06b619488b7036a0fb41f381ad111e220418582931112147c2dc88c28a3f17142df81a90e4a19e432b91b511ae37ac0f08dc2861722dc45e85c50b6e192c4418637035e236c8da41ad87ce0fb445b88bd0b8a16dc0d480130356006c01081ad0c96220c31b830b11b637a46e081e1110106b61f383ed116e17142df80130356006c0108293111216e446186790cae06b46f5830a835b222444081ad034e0bc445b85c50b7e1c9432b86790a3e072c0f081e911263a0c33586be8a3f06a400981ab003600846e1830a836b0ca445b81a90a3e0eac1f981b5078a0f2c1e388931186222432b907b0396220228fc881111e0ca42df85b70c2e0d54872432986520a8444088830a3e1abc44781af111e16dc2e481a70da21da41aa900e8d5f147c44081a90026006c0d386af0d42021cb2746af86520eacac8851f86520a844418881053622240d483e307d20fbc28f81af111e0d8444981cb1b9246d228fc8b123690ca613b851f1112220444b86af112e22f4a2088c3077a0ca4454c5791151245e45e888f0ed21e3e1a887048a3f129c44b83bb047e22f413b8881054e3ca4451857d065322f41ad87050d8a22a2111c1a9034e088c28f878e86471b7c9de852d2c45017619483230725002e02e80930015245624795a50cfa4afa486c5730d8e48d43ec490b802200340a5431380824bc2091c31d0626048a473c655266d147e13b88e68817147c205422f800208ba44dc5610b4110c62c384308bab15fc44d445188a21752209c453082523fe151964c91f70cf4abf466b807e4dfa1eac3d50cd5171e1e285c691eb186458a48f18002366246dc0011b4d235e0008da89197000469e48c98002366a458c0011b5d0b361cf82cc840f083c10347ed867e57a2399c41529e91bfe1df94d48def1c4ca5a46bba772552a20fd495083d0cce1d983328d130e7cb0945ed85125862171c34b23050a4600082e2838b06b40e24131817a1cd2067c1910292408a031c06311ea06a40d582770522033c1bf83ad076a4f0409844a78df6225a067c2770356069c11980cf017e222413b81ab23c9033e93886470356069c11980130042033c011826d0261008e0d581a70466004c01092710c8e033c01284a726060f1c01188d6894f1aec481429180c623d413b86ff0522029c2f688890dfe129a2f6d46302610a4613b86ff075a04c413b946282631bec4a9406391ea06ac0d38277047e17b437b85b500c61bec344406384ee069c0d588f50dee16d42f68063026209fc0cd413184ee23d437b85ed00c6264c4cd8245034e06ac2da88db24e204c431689a1290a21748bf93e1067625ea031c8f500c61bdc2d18277034e06ac2da86fb0cf617b42df85b70026168494182911076186c4c5899b0b6e06a42e481a708e21b3c3628732852323d42f6898b04ee069c0d586f70b6a236c0318013004a0a443db91f10252) (q (ReplayFast.packedGroup 6 0x23744c3899d131a189629985f88c174a24123861b0c1618942dec987131213142de899c8c4b58e430d889f28b6478444a888b281a1b8429e834b2c45182e123849689c705c424bc87b2c722372123c4972512091c28e86250ef112f620083fd09c5125e3cb82478c16091c24b87c31385125e25e867b092e0f643a2965c897b12f430587ab048e26dc16888aa897b1f6c4f394130ca61fd425e869f117e528c060837f022600fc13347f58ece22fa25ec4bd117d1f6e12389c2892f091c24b89c3092e091c30587c3936e1eae29985b68f2f091c3cb4497892e1474944449784a2125a305c61b048e269c944851d0c151e5e0cb88e08dfb00e40c742478dfa091c2c28779832e2392123c2470b391d4e1da91e701660614062826a8e330fec20093950d9a492237ec6fd0c4a091c94046fd8a6e186c29e89a8849314cc4d74247848e092428e89d30b6e27b2124c6fd29521474124873b0e311bf628e82490e311b4636383510afa1c12305c9b10b6e26a224bc4971155091e28e83bd0da2091c1ae819711ca22ac8ae93bb13a2255c49c839d0ea5091e12384978b6e22fa123c6250b0a15dc1de83fb080216dc24b945b22ba0d741cc898512ba09ec1f087cf0fa2091c3bd82b509d2182c4bc46258b6e1892368c51d0da21bf42db89d88dfb147437e475384f646bc9fd4661884a108c00686608e3327342db89e6892f189424b89488dfb1b444e44497a77622fa124c249032e23dc37e84970aee274237ec249032e23dc2c287f50ffe45fc3d586fd129218e41cc8719095203bc45f47199292028c9ff91e112b91bf62c283b523ce02cc0c280c504d6099c4ae83d7079e27b4a068984892f186c4d884c507f60ffc24b84990c72028c8f389488493065c30d83fb07fe18d42be839d284a21943fd8497093a131405188df113e161412445bd87f60ffc2de45a98c6a0fec1ff84c50b511bbe29f86798e8a168a312c19711ed186e30d82510cf1186e30d86250cf203bc37786fb8a7e10e442d46ef8c360ef433c863f02761bbc19d89d9139226042db94a70dc2147442e956d0fc51bbe2c793bd21d21402312c9ed0c4a274a36bc585076a479c17f81848da30ef427b46798cf222fa27bc40107fa1b7c9de858f09ed19e6455861b0c4b14dc2db461b8cf222fc312861b115519e6b1c862289c7138c40884f88c9726e49fe893c8c5f4fec31d88650ff61272312c62304460f24a56887a8c470fec2008899131a188c46e928127761474497899d0af20e9c362924926e5188e4ce898d0a6e17e44c6462190221dec274461b8a6e17e62c083fb08024dac36292488beb1d04b2d450188020ff436f85008be355c439892ac8b9318d4a4245bf91ba1cfc47e45bd8c6a16a22dbc3fb08021b142bc9249294d16d6362857909cd15261d592688a8317c48144513810e0652271c3ff08021d4a255c06f08d24b82253c04308de4972099c0452c0604ca241c16f032110d61cc885487d715cc9be93e087cf12042c380a707ce0e2c1c28191002a06121f3c8b50ad50e3e1d7854086673a940f490468663079c0f68fee8263188c3124013802604c2067c013019d0bfe00984aa85cb004c24142cf8026138a05ec013017909b6009862e84d7004c31042678026144a11ec0130a91088e00985f883a7004c44340b1802602c200ac0130029070e009838e836f004cafa41ab80260cca0d4c0130661069e00982fe8313004c920416f80260b3a0b2c01304d5056e00982668293004c11e40f78026074a070c0132a45029e00981c2810f004c07b4063802606da02fc013031100e6009816e805f004c0b240298026056a011c0130291008600980e0803700a4009c021003606ac00981a900be0f9c011826d007200bc031808705aa0db41e783030046018c13684a680c70cec01c402f804609b40174039804609b41b5402380be06a41f381a708f2008c2df85b70c2e00e434a83d32b9d00e61f3803906be088a01cc05f00c6029c102803884470f9c02f82230352069c23c85bf0b6e186c23784450046185c34a869b1fe6421c8409089122a41fa053c0a712a60f9c13c806284db008c1f3805f0b7e00e41d683eb0046017c1f28778814f0f9c142806280af07b474d402583ce3a22011c05f004a00e41d69271040a0b941f381a9002606ac00d81a700c620ecaca80870b6a029c08080230d1e16f2012c025005f0f9c02f8063050a09e41368896804b00941f3805f00ad0096012805f0356377c99f402580be3db41f381a900be069caca80571076411c80385bf0b6e006c012861b262611142388469212a429c84b802f00ce17ec3ed922d0dfa10d49758fbf09de4d0485d45b98786461a28fc74d216909b6136895289171f0ca5443e78a3e242437d85b90916017c2db85c907ce0ecc48286d10dae0d442e2c36d2115122e480890900be09ec476888087cf0f9c28f89090df61d9405189210b7224041cc805f110209b4a518903122207ec24545b98a3e24241f386fb277622021f3c3e701de220228fd63911010f9e441936312110b9602f81ab034e4b5c01c425f8d4257aa0dac1cb286d06b61d994a283370784a1e8376812707ecad14035812600d202fc25f00be597428f81b5035a066c168c0c10b0e092607784a880bf06b40da82e504be0f9c2e285bf0b6e06a40d581a701de) (ReplayFast.packedGroup 6 0x139e2fc85bf08b606744b18899076613e4a51898909ce061c0c08561025e16da273c573014602fc273892e8bf3182c0ce898e8b4f1af417a44e389c6169c2d4c379092e0e5412389d5048e16a44ca85b5ac7222ca2d4c24713c216a4459915d12b616d44a083b5017e40944e581810ac2116c4b8812d2afa16de25e84f7032600e41c480a08b6b0e741de824704f60f843e8918127f60b444dd45a9848e0d0ca2d898286f3125c1ca824706f227841ca849706f2138c2d3c19d13390ffe056803886f3091c1bc89d513b615cc1ff898f079610544e485a90d8a1c64405896d10c60524918864b137218d420b89d687ff16dc4e4437986f22314b1c89a30b6e274a1bcc37904a215cc1fd83ff25d2408c2d380a3012a00e406380c5114a18bc44245a7a0464ba40a0945b014e15cc2d3931d03020ecc2da85bf833a26322dac5b70e32258a2d3c3fb07fa0494026812f0da6169c36291130a1643f22d3c97f12d215be1ab93e488bb0f2c39e845c8abb55f405345438e6a1ce4334874c86f3091c4f1854306f10f561ea874c8a87091c2a1959d13b9150e12385430af2272a2a1c2471396091c2d486c51016218ca7b871b128218d479489ba8a430a8c3c94513a7f609ec8ca44f989b2050409692d8892f125c123819d11dd12661fd83ff0b2e20a441188850fee0ed4a19849886f30de44e544f7897a063a273c3fb07fe18ba25ec0e901ca006a24ec3d30a25116e2bc8718880303a4a2b4395872a10040ce898d2c7222aa205c6df0f0910061ca824713950e56123845b072a23bc20588b3048e12f44dd89e10af212742b184010e3225c2200d16f07f610041d98849262e49f4273880709d2049417c8181070e0e3405684150605139e2c7840107fa203c2ae84f902aa139a24ec579048e0fec20083ff204a250431d939112e20ecca108187024a028c27487f9093912f612389e11166528c1d9840312e1102e123839508b613bc205854309ee163c38983fb0802157425e88070a41150e12383fb07fa37dc6f88d4308ce150a205c247072a116c20584f78af22782205c58f07f610041fe815502be188427c439588b613bc12383fb07fa0e5427b8df71be2150c233840b1a8513de22d839509de091c1fe84f70a863814903840b1a9913de22d839507fa139c205c56f07f610041fe815502be188420544e789ce38142368d4689cf117c2318d4c872b15bc1ca44e3ac7222fa22dc24708b6138c4f1819d0b4d138e12384e309ce23bc0ce88dc89cf4ba409d83fd080252ac36d84fd102246043bd824707f6139ca54899513c227742bc839d116613a4a1289bb024a1d9a273c19d0f2d138e974813b07fa1004a5586db09fa20443bd84ef048e0fec2da856f09d2139c092815f0d7a13dc2a284e289ef094443d44e3a0464ba40389635263a0524271445b848e13dc4f1824708b516d612385a913c113de0ce84f70b4f2314b1c89a28a43053427444f78ade06742c584ef07f610041fe92e9204604ec205881123961dec41284e909ce165c092815f02561af42da8797048e0fec39e931d25ba15142c384e312ea131c4b244e3812a01c417a890b035245bc9af8ebc88bb0a948ed445b84a222ca1bcc2470b6e2652124c1cb061d091e124861b0a8e168c22e82490c36138c12387ab1359091e12384e308b6117430d84f711be23dc290857906f113de12384e308b611742bd84f688b7188c39f845d0492186c4ed89b313da23f4290936b0e46116a271c2230c45091e311845d048e15ec2bc822311ed091e311845d0492091c30d84e30e7e169c4ed89b30ef227b429084c50b521b1446289c7101650144318fe50b7d169e311845d0492186c2fc89ad13b218942d345f988ba13de2918379872a0de427b44e389c6168430d85a30a3a11742c289b10bf2237a271c5a108ba09242c284e30f5723ac31289d889c7168c28e87ab048e161427183948f57160c31187ab2c7222923d5c4c50c461eacb1c88c48f57188c1e5959d295a22e2311c2470c451e5e12888988abb10041ff87130b1e1572391d1810fdd1176123898d08ba274c39f861b049214062a385a288bb11743cb872304921f2c111813b11d614048e5887123c255944684797848e26323c2c3570e151c8e124858f0b4f088c475445d848e26342d3858f02e21f2c09d845d0a0216048e58871117e4574ab2895c8c1758e4457445d8e2610041ff858f08ba14022d3c24913910e56389840107fa0ffc2c786df0b4d09261ca9639049116f636285d48493092445585bd025205dc1ca83fb07fa1f2ca2d850b0a1a050444a8517118a1b8487f92671f1116f61ca9639072a088c43d445b87f60ff422d45b591ee16a61fd84010b690e561238899048e09244c6899d0af2147420083fb0d8a139c4058863101a1e142d4839513124ff449793bb11ba04a41d4872302f50e561238249131a26742bc851d08020fec36284e71016218c1ca85f911b90e56a51839526e516a6123824928b625f42d4850b0a1a16f44d187152956408ca65859925f116f61fe86e1224d16a6123863f113109269409289048e186c124860b0b5216f446e45a9a5120924305863d138e23f44f6861b0b5226ca305c60b0b461de63a0873f13d5182e12389992796268a124c60b0ef250e447989e70c36168c3a089cd049217e23bcc2470c36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201e403964280af015c7f84807a8b64d8c1e480d9285e064409d8807082e06641e489f313de27dc502835f039614ec1408817295614348364817940e205c1f790412aea185c4ff85dd2ae5205e82595750c2e27fc2ee9530900f0eb440382a107e20cdc0cc89f3101b27bc4fb8a090dc24f840e58792900f06644f989ef13ee282450281cb0502195c8c285c28fff006400681368ff314ec69047f5ab4e4fe23f7c01908851f6e062801a8f93478460e45bf8a6e16fa3e1c53b0a8a429a16cc6c902560b623d5ccdb0dc232123cbc74105d51e4eaa988708f1f072c5c74785868a52c207cc3bd01f11de61ff91c884db161c38a826c8eab0f5c376c6db0a85198e33186ec8ea72c445a6435586aa1c3a39acc3f0dc259ba391c08f2c9d070e2c2875280c7018ca55400b8386002a38cc1c30f911bb60e188168ccf070c99d45ad838616b2331c1c30ea9192e1da84988c4b0f1c1d681fd25ea404a311c36b2ab5188693790172345154e1d98498859b47ec8f74271a3021c44b0b92330aa60b320d5c55509d103e61dd8c3e80bf0a5c0fe83b507a6199ca6f954300be09c433180f901e606ac8cd4615890a562a0d5c56303550f368cd83cd029516d60958f9c8b5314ec273c35712190746a6f81d085b710540a441c7aaf64d5a0cdc1c705b629fc2738aab03362ac497490230dae065c500419b85b629fc1de8aaf073a066c13b8a1b06b60f843e89181294e2a82273c62305b70b6c1118a01155e286c1af8aa1072b14dc362903526d50b6e555839505b506e682595750c2e176c2ee85df0bc2413482790491fc618d436386c503710e560e3819b05422ab45558aaf0ae609dc7948a97154218d426386c510850b6e0cc8a00838f2abc0cd81c72c5a29fc519862315560e5439d8ab1077a0e9c0cd8277032e0d7450082db0c290e560cb941314010e3e363878e838f28cc557838f155a0e549b1822301b2280440c885d0f5a139c558873f038d139e0cd8277012616a20e3ca33155a088c500881910ba45fc0e38a5d0d8e049c2ea84e6838f2ab41e4819b07560fcc15583612bae29bc0e38ab0872b2abc5198aab071e2ab40b3885d22fe16d4558902325d214ec0cc8a010a8a0e545578a33071e2ab431b816715421b140cd862107de218c4058a970c9e131c86c882902c21554a004621955e28cc1c78aad02ce21748bf85b5156258bc0cd438f955e28cc1d3819b04ee0a6c52481fb071e088c3c68a01152e18ec05282150f4e2194a42438f8c422abc0cd862507de1a7c5558a1b146614ec0cc835f140215146f290d90c760e3c54b4625955e2aac50d8a33074e06641af8a01075e53bc3128a5d2c6e1b1c0d786d3207518961b0862480ef50bc0ea807726991886ace8ab08bf31614a0c41c7a81a16a20cdcaaf038e29fc3108197140216142fc83d725d2408c20a86d71466066c537877327720ee41a18aad03560a2430aca5d0dca2a820cdc621038e29fc0cb8a010bf2408c97486d7146616141ce849925960ecc556835d14ba0a2431b86890d8e066a2fcc1c714fe065c500839d0c422ac41de835d05b6297436385f914de0ad437087ed22c615349db816309e117e631081c714fe0e740cb8a0115620d7416d8a5d079e064c0c884150dae04fc51985a90d8e071c53f83bd0c4209ec38291970afa18b454b83ff297912662c28765030a011403e42db8b0a0ecca108765154204bc88d849900fb0f3c03e8482838f188416d93770756297439f809116e628cc2fc8a01155e0fe428b86050796049c36393630f9610542ea91ff06422a5ca6e890b23ee1e3442081c7253a18547d442db8c42088c5008aaf0c9628cc3768a5d024e46c436388630f7a0b6c50d46ed946628041e48621082a1f2c55883ab1d1e0fd4537890b277247dc50d8741019a2ab437c82870dc23dac0bc8f0e8c971884500936301b20f2455885f5075a2ab41f883370c96297409391b12bba21741bd87ad1436478452482812b45192e50083c9075a0fc419b8ab107523a3c312ca6f0dc2446c55046219556188c31083cb155e189450083af124636845568337075e0f2c38a8aab0a76408c974841515420c541c9864b146609941d394cb0db6446a325c6c50ae63ca454b86350c5f40d438d462583322aaa310caab0c42188e0ce8a7e8c432ac45558199140218845198f29152e15c4557862314ba1b1c3ec83eb10c629bc3ad83c5124614ec19b870e8c4716347478a6f154214bc36285d10692286a310c62114ba2abc2b986c70fb2218c3de8a1b05b604ac5504621955e0e9c7478a6f1542186e9b9860ba3764f822fcc3af26ed172e09382da8b7f04ac2e545b787a6478a2dac5c30b53478452444e7acba2a5a271c73f23bd12663708a6e8623532c25b8310848f0f4437985428387070c0cc81c3048e12640cb89948933091c2da4497897a064a1f3c3d10dda1ce20e1c3e7048e070c29b89ca832b00e40ca445bac9e10ec151876e87ff02d4063801a819f0f5c06743e78a76070a1cac58723920bfc96e437981ea0f9a0e1c395092e0de42d481c309c50ff61da93ae87f712f40c783ff0951070e2fc84e70b1a58e41e49363032222ac0a0845b1122070c09780a683870f2420a88ab08b622440a488a526c615cc1fd83fd263a126404a84c70986070c45c889f009200f421c93572201) (ReplayFast.packedGroup 6 0x28dc42e853122fe20a43968329121d16e62b887fd0f9a50422d2c1b5048e06649b180d92c72036c50289f11412195c0fd827d0b1a16e20dac1b50b2b234c06d8a51144a293ca2d863b147e4e6452344c3947228a451386ad14610ace0cc880c836b091c9b180d90792064409d945b0986237c0cc96390c160ebc3bb94e304ee14ec2b08563056629dc51d881714460efc0fd81b510b9130e12388eb075e237ca2d83c926c6064409d88e50a76538c2b0856305662aa455e8a770d5a29949ab88b5256e2372159c571078617a453a834b0b4a165426182b3087220f41c945e98b1a23b49fd882910ba45fc39686552ae24f842f448ed946203cc51448e5875e0a9447248eb91be091c0cc945b2c72182e50489f713e2182c50348e5900e22e2321c58d0c861c9a46fc0db11a758e412344c389862a42421c34704910df61e1871306f920f6132917b29a513262648a9b153e07ec13e83cb153a13240b388650f4e20f40519363152a516c45a931d025e210a45fcab927f628da40bcabd27f628ea304c6092a1119fea3c89f28cc728240528a3a8ba30e641ce8bf48b2b0f0440b42d986ba0b62172d2db05c90c46341867e85db142c18842e185da0b82049c27d012515261e28548880714942014567852627ea134c56704d10f1e80981fd078e0a4c1d688be840f1c44103437787320dda01bc3c3006d13861a584e0848f0674123459387760ef452844c981b628ba123c8d3048e164c53d8cb1099233143348cc9198e03bca5b8c8307d6066462988071639164e46982470986131c65d8cb914f219a40778cbd296e32041f58663100e3142123c8d3048e06642c98b1d07f629ea2c9d45b0b2a164c2e883fb01b62a145158a8714ce182e30593fa87f703bc31f88b70952050405c83fa8ba30664a2d8b2716522c241a585d111a31b1458f42478b22091c12888df01b60ab4468864f0cde476485a48df8b22091c33488d12951198e0cc8b1a8823237cb21440f8822103c33148e3828205140e948a78686144a334c3d701de19a4453952891c304a462a48d3833a234a306c3990c19144e1ce851291b71d84a584833805220ca403c4f9100e02e405684bd0df9201e27c88dd09ee00e425e880691a7516c46988db0332237c4708c8d19ce03bca56863f06fe05040a281d30302201c0d38cd30d5a3172470c25111a5237e1288b2891bb0ecc097818091b7234cae487250b221d1c0cc88db01de52b431f837f071205040a281d3285206040d38641017a0d9c9f748db961214ec2d248d391a2036c5338a7b0a7615c42d28a8701ae52a48118f3711a516962c685a491af067453d8a85150e4b14515480783260e2440384a891a323442c892e90e8d234646b85911fce164446888d711b61d1a332cefd23d2199425f48db86ce190406d866907ae1ce42868b5d0a76420a46bc5910e990b9694a82e491a7193c8ec866f2139234606d82a6919b00fc01c43338dc228fa0f8c3c111990656a17819483cb0794847905303ce3ada0f2c33303e207923f2c3c50fc923164628006832b52dcac68194919f29843ec8ab8919b0f0c51f48c79576131c54f440983ce41d2039c40923ea01ca462ce7d2135230e2f182f8917f0a4411948bda2de48f245cc3c928b60da41f8461f8b66187a0cad4b72a82065244fc239113e192245bc439102522d60c88141014d22ce2a0909e916357bc11c48af808649f2455c5af25c522a684d91410cff19fc8a148a59fb608da451d59903012286285881283cb079474d489f8472179c11945698ad255c4013474f80020eb410b874e858b05041624899ab7e021a167c27f14a106f60de82ce8bd329a42618a6a883f108c2f4841e912f00e4a1843118a120c4244ac50d25d1224ea2d8b089123010c8ee488f8abe1fca445d49913fe049c52d48898e2a07f447c40cb81964a62443c35d29b12216a6586992955220e11c82370096037a322c3b50309032e2c380cb114116fe3bd85be8c830d74320433583b60cd2320c34b06ae312205ed2a118b61b1462a401387ae190432280bd00261a44a65488186962e0a328c53115510cd615c833486e70dcc328487b8d8a13aa42ac2010c910b8600082e090830ef41e1953e907702cc0628038900f158405047db81661f6a37fc3d3032606440a080868c2b1b8437f456fa6e627fa2aec1cb061114be1f589f6852f14bc26385710d8a18d4918886310ca219c40587fb0ffa165c2ab85550936503ca0040f38d8a0d2c2e840dba8b6201c1da8f290aba0f4c0fe8193032203cc01c80c52afa06043c1804b0ac608cc11d8393052e3bb406d455d900e18549b1945b107615bc53a8abd06961574a7e8a4f14ea1b4c92c83691081212611982370bb63eea420d04f039628822b7c83b079206440a08f292c824d8ca2d855d1e52029c062931d024a210420b856f1092210a2b7ca6d0ade296a424c849098e18d4362871b10c6219c40587fd28021554a03484994e61ab45304841955229dc3568a6490771c94a2d8591107621041b4484394d61ab452c48418aba4d8a41dc3c929de248c15087428c2b201c0ce945b14ce18545428a7d0d5a157452a4615a8b6299c0c9818f071229f430a80392afa2a1452a86ad867a1ab2417c4f92afa059405381450072037c30a455d89f21572403d1e1100d205e370927f27c1)) (q (ReplayFast.packedGroup 6 0x123215fca4f157228840e3c35f038d0a5e0b792e884e71b24b0a41c7904a1d6c413875d0d165474b0f4117817e0ed4abe8783030210042b1812d01be530a029c19d00a6045c0e38a86848f28ac54182471509071e08b805314fa00dc2c88545006e014c08b819b0dbe13540e38a2b0e2614a4a2c85710b221d1c542832911ae38b41d3911b10c6219c3be8161101609ca13ad28f057e04da0e3c1c70ae200dc0298117033614a4a2c85910dbe0a5c3a58a83098e190c32a8657148209d438742978dbe0a5c52a805f148229f4ab2887123964fc409d813d03220f3c53342978dbe14a42738a84838f014cb21811780a6045c0e382971476231c01b819b0b1614a44148abc838f0a5c01b817f03360d9440b8abd1552218c362875b09c2071c53b4365806e066c532836515790a5e0bf83af06e62aec554829715790dce01b817f033614a42c882a1157a0d94532805f1d1e15145288a770df2288c37181cb2a7641aa1b2c40315510ace1a3855c82ff0664504411780a6045c01b819b0a520f241b2817f0cde11f415984c70ace2ae445f8a3723c2004400688dd10ca0e9c0c88a4d0296028c3d381fb1d1e09dc10a42b38b1a15c42cb8821104645fc8c088bf0b8647845128829149d05fe0bf91e1079200dc0cd85290b1a0acc43788712302472c0e3837303222a9c09d86df23490dce9fd88ec8567071c0f893bc838f0f2420a83af06c2071ca77417fa3c205fa149ca5314ea100c536417f806e066c1d7852905260f242c882b3066e05a4a7789230d3e4d8c20a854529c655ec3818edf02fe124c72942938b1a15c4149859686cb00dc0cd85290b1a15c42c8836509d255f42b385972bfe0dca2b3c3c90b1a131c55284d526c6064407a813b02de186494b85218dce4f8a1b9c3af1042208c8bf877b252e0dcc7478361057253bc451874f024a0bcc35e91a7148e170c55244e9806e066c1b2847d8a5216342b8847f0b2e478423e447f898e103c55c447d904245fc23e8a4f0b862ae223ec823230220848bf847d149a57f451e447d8b86103e530840315490dce30c85c3147d0d961e48037033616341508923066e0d9402f8e8f03e24ef443887c123961d6c36f837328064fc409e8a7486e729b45238a19039654da1b2c03703360f241508923066e4784159c52906e60d94438875b05650dce29486df09ce0acc51e937b10990ace36f92590e150a4e4119181104245fc1b293fb2aca289208bc0530526045c0cc89f1140e4fec42e91e122fe5594914429385660a4c263819914090a4e15981170a5216342b88597104245fc0cc8a050b8648a4149858d0a5215c42cb882122fe207c32a85b685670a841d681170a520f240cc83f1140e0cdcaa2819124521b7c09d84e713ea3a3c1594365aaca293a08bc0370335014e01b83650a42159cb1c945919b6339429484c700a62f8c4148ce680a7516466d863f027652b41bf833b191a03bc2b884c70b2e208c8c0877b1042203c4cf80bf06e6339c0c08cd30ab611f423f8635284a1c6c09291b7234a13a41b886c100a61ba408b840e86e746046738cd3284a13541b945678a420d942b880370b1a58e419d878f098e1ac42948597104245fc2e192970acd1ac63e484c70b1a15c42c885c310ea1ff435885968f1f186466b92970dce04f443891cb27e2333a3bbc3c9017e4c7420a85e9a3ee06422cac6df2c3d1486290963903322ca2290c5210a52162c1b285712c72066459284c70b2e20848bf92970b29159e8f08c0a8a4300dcb1c819916410d96b1c85e906ca03bc19d91e1295a3234612837f19ce14845f181fb27f618ec1d3885d10ca1eb43d3856704ee08545ca80a3036a061c32a883e8acf043c051944917290d9601b96390bd20d942b3472d831e527c08443658a5251642c880ef06764784a56863f0df221041bf813b06ca1b7c395887123961c3c27f869926851c3e2a2915e86cb1644088949f030a1d1c409854506ca456a328c6df09cd159e8f08cdb183a0cec31f8c850ace1eac09d834b10e21f043c7830e8bd358e40cc8b29006e066459085e90c17478457745e987860cec584834b064516e63718f3c8acf4f842b345a5854a0f2405f931d26c606440728015007e044a2cac33b1611159eb1c8c8487370e641cd8ade8aa306644fe44c98c72338a01bd1e1006d0ca69678a8484df0a74078826e85d30d7c174432786c2159a123c4c7105100de1238037064e234c3928199148a27f4ace84c8864f00dc12388d306520ebcace83270a63293c5268297148d0c9e123803711a60ca406d959d0c9e516c1e5841503ba0ebc33785310aa22ae453a827d064e28822a8c247006e234c06d8329075e5674298853b0cde4fec432875d0aa2131c13e868c8aa34fec431875b28b62a9430c86c506961c3a298ca39146e0a5c5184329a452066406d89f1140e18ec9fd88650eba567450284c713de0a04346432783960d1c826907907de410a0dac3bf036900de193803703322cfc54f880728b6347c6368ca10d5a343a193c03711a6516c2c68a6b153a2a5429880f2836b072c19340378b2a091c0da85a5006e4d8ca2d83c92c72036c55e88170ca2231c3378aa914ee219c2dc86ad0146299446e88b4806f0f0c2c69363075e58e406d866f29c6158419484c7006e1544505432981b6163455c88bf154a) (ReplayFast.packedGroup 6 0x1a7c06b41e9a1c241bc0f48ee490bf21fc42f48958aba114c22c8ebe911331e431a8c7690ff2ee45d38635176d21ee60f8cdf03f61aba43acc79179631a4603851318ad217e5dc8b9116fe2e9c5b883bb073a0d3c31248578e9a57cc99290e48ceb0464933437386e643a433a483da93e18fa419ce9302be3d82414c0bb29a11d2e414874b188209fc5db4829983e33741408b908acf52542b34827832e2be2412c197168516dea0682810b6d0436077810c86e7163c1b9482390be4a4a2cac39f0b2a1832142c28504f62dc23b1c197160906361e78401031a1d8c08748218bfe4c4240bc3610572424430b947b0bfe171a40ac3a52859203613e8faa8ffb14b43d84763827e02c21b8c3710ec51fe629687f885cb03bc99b82e5254d1e160d187848f9b0f8491b83bd18891f2605887f28c0f0e6430347b18dbe4d3cab2478f873a0ce413894468f0b1f3c3c2424f8f7e1eb432b81cb0dee093c1bd80d926ea0c223c1c3bd2c4d1df601481088c4b15f49e646098c4a2dfa1e8c3d123fa4e7430487388eef0d44a58474b85160a0c5b840e783fe039a39bcbdd014a2c8a387c7cb0dd3145c39f850d0b451b063e5813b0d63163c36f93f1239a4dca2dbc6570b6d10e621c928511a91a2e26a887a803b00749de408b877a022a338c63f01de19c441f9209102516e6151863f01de52fc03585b88c8721fc44a93ca815b504c2c294ad0c7e03bc19d837f0952061405c80ad023200e4ad79557097e1a64a5f4625850a0d6c1f04619aaf24fea2f8c3a90b1e58ea2afc8d50a7e157c2b085f10b451856a1e83768c0f4ffca33860c8b73050441945b790e61ecc43887c10c29169607788b68b2f4f1c35445958ab21f3a08bc807022d162e36f858f082255922b8c0ef021d159e8b7823a8abb441489c84571da915468648f1b09224352298c8a5071a230a1e6c7b10f82210a14bc037079a066c2c58297091a014c9748a6b153a2a5409d86e306964fc440a9402857f0afc1014521806e0f340cd8529052e014c5358a59153a131e1a586e312190f36128848c852f123438a8053079a0674811852107660ae4a6184e7013629ec14b8361098d148602980370676066c274ca59153a100c54a44e7a5d21004811813f03a6138646e84bc898f560c46e448d80a6071c246819d1991123602981c72c722a7a0eec35f0b29071e2c68053006e06740e38cc114f60cec6419297027a1b9c43891cb27e232fa0e3c0530b1a00dc0ee81c72c7229ac94b813d0dce21c48e593f115290ca68dd816683bb014c0ee9639153907761948053091a0774b1c91e10792163452293dd10de46040b38a2f26c6064454a80f50042100cabe8a588653014c194963915351236b1c855088ff195ca044329ac820ca21f1d297027a1482194c19d079a014c01b83291a2a332468f83af07c631b454f8d0f07920a9408b8e8f07e22fdc65083370b710f8e01b80531a2a100c6874329879a0f8c194441190e2472c9f843e38b1a014c01b853b07c610446638a7b197e03cc19d8c8288230f3401b85910a8a014c29d858d08223a3c37c847f14d62a540798a9c88ff3a3c08b915d08fe4a5c09e86e710e21f048e593f11862210c5d1447f970e2f4c60786df04f24292208c2a1054a28bc54e8a17152a0e9c36f95aa87c7066c6608d131a0e0a940798e8f19350ca602983e30652314c6358a5907920a942d286df12462f1c19b83a72236319a194c52900a623ec20883290ca2327a194c053065211f461c8d0d078604ac303447d8a521942208c5290ca22a721f1c037033658e466043cd833a014c0cc85512c722c72108c27904210dce09e86e727e10ca60768b84861f03bc41f4117876a02fc151811711ba060409684bd0e590b0e19d8c8a85270d0c1874247876a02fc1b94053833a014a0dec3b1298506a61b080e280a706a4161805307ae00dc0de858b0a520a4c1238a852a521cdc36d84e714a90b0e0298571006e16440ee858b0a52567432785452c7219bc7128e232276131c45f8ab9154a1b1442e886309aa4f5a15fc26506c9077601b81c7ac72066a0dec251033506a60298571006e071c15f81dd2afa3d9c194819b14fa162c1eb902325d2105409d8a8509162a0c26386350b2e2084411880f2302469438d86db0d7a029c07a94cb058606f40d4432980a60774abe83b1017e033c0c042bf838e00dc149819b14aa2a142018a7c8527094402941dd83321c9420841c780a61c5401b85910796105c15f8293038e55f429d85450eee066c974841527720f3418181dd034e0c7c98e8229043a58cc2518a1f14420ca450c41c78526105c1e587152c72066c29d858b25d210541e681c68527105c2b883e30eee066c2c5852908fe165c412875b0526496427043e3882e0eb41e581990ae258e40cd89f513ee28142c58529027a0ad426392e9082a165c0a58821023e1efc4449229056627ba15fc053082e0f2c01b82bf1d1e0c9c14f819b0a76162c0e3957d07c607fc14b41c7833215c49148a0513de131c0e38596857f014c20b83ad07961c542b8803708fa58e40cd858b0a524ba423f86250b2e14c441182bf2302123446781c7143111f60298417033215c401b9639033627d4502858b0a52131c2cb88230ef609cc4ff4373a5d2408c485802303010ace1df82b286cb215ca654329898e))) (q (q (ReplayFast.packedGroup 6 0x71481192e901ea07a40cc902301b2122c4f88a0502ce27dc1d3827d10ba0efc1a587ad253e1954a6586db01ed07a61d5871505720d842a480212bbe0994a6983e72b79071681180f507ae10541d58715049a58440d3824f06c207a20b3c9f102ce281207bd11b13fd00de0798591006e036cb21902301ea0f5c20a92e907621c54abe81a70a860714053830300420604a6e9621043a475c42c403789160ab48ec80370b221d343e14037ac860f5c38a8591006e13e4a2984810b0e03dc2b5850f0a850a6636f87aa83bb1b8c53b40f3833a06640ee963901e504363628aca81e712340d68b290b222c9c3a380f3164a170c437918102ce2b6c06180ef05ca597c953810b24be4a5492140f3835a2ca40868adb074e03cc590956510de46049b98b1e81e72c7c29d858d01e6224a0eec199033a0772138c34b046107760ee82712c86163414c8a850a76516c53e80f314cd0a6614b85870786066c542942114fa04943b6427183ba2a1a127c3c912460eac9b18191082a03d40d3931d2cf2038ca99424d847a00da0eec3c9052e093c0ee824d05b60a6406d82708533066c14c82a107923a3c85193568533281c4f883a72aca21bc8c0856e849b0a5c1d5823d03ba093c175824d033609c650389f1074e27fc30d956a849b0eac1e486df2aca21c43e083f3032227bc1b0813b108627da0eec24f052e16443a1824d04e2036c0cd956510e21d6c0ee89ee84e3281450389f10652170a127c29707920b6c504423d8b0e4b7411e8186849b3ca4b14424b82522aa2102c6552cbd035e1a28204818303043b380cf007e013408980d72bf1084e07795c483d30f5c20a92e912160c7c81183b30b8207a4a82421187ae1054974813f0162408c072816f2956532c44286912baa044a086c2a30186191c47f84ad0d5617f4989810c840f0f5ca5b952b0de6051c19a42058dc61bd20fcc27f06821e0a0f9c4810e6507a638a8315057e0e4a0bac0c1021d0376363870b109a213c40791810499024e39e883880e758e4077809300e605d45c8829501ba408c3a492a705ca497c99b91f507024e1c94a9243099905d60498c5717ba2e4406e8cdd05ae337a049c09300e60b443b1409386a207a403980931e5205d2049d1e100e60b441cb827703d2310c91b87cf0f5a45fc3e88bff01ba34c45a8817104a234d4049837d2a8e0364acf41e980e607a4794835d03d20a540f983bb104d07ce13b86e5104907a68f080dd00e609dc0f9833903f2081416881e8840b0cec5ea41e987b60ce41cb820503d205c419d8b12840b0ceca9341f9867632a20f9c2d103e62f0c57283bb0aea0e3a0f9c39703f2209c1dd923703e61f420fccc4107761b9469141e983f618dc38881e883e718dc0fd827083d3081416482071019037619d82a301ba2f2c14e8c0703f62f140fc8c7b18ae01cc13b94c5189a0a643e680d90f9e239c37b40dd86760a7406e8c1f1722531403982a317ba06bc244899103f2338466f82cb10460d8c3a3901081bb0a74151827701ba2d8c5ff8bc3069a07a206ec07301ba0b440bac19716a103760fc829d01ba2dc419d83bb04ee531412740dd85462f3c14e80730cf6122413b834d035e1f343e787d10faa1eb43d291810f3a4e541cf83bb03f6084410980a30c5a10f469384cf10021dd406e8ca30612209206ec1fb035e072c1be824b03e605d406e447f879e120a1cfc277053a0a8c5e7834d0f9a1f448c0939518750c261e795f90ece194c0268266859707ec1cf867b04ee18b4349869f0382084c81c87a70cb2196c4328308840b1c443d182cb04090c2631681c10e3a001c36186cb099e201438c41f983f2315c14e8c0707760a8c5e28bcb18f2531c304429983f6315c1dd8b7f298a313430681cb2a0d07e60fc829d16e209dc5c883bb17720d44127c6e5175d07e60fc8072840b4a8c10941f985464ba443f888501ae097c19688230d72593a0f4c3bb036b1b945fc4073ac7206d45bf825100e606d413b81e9052a50ac5b18bb917222e9c5dd95f3073e0c220f4c073036a09dc42f41b5ac7201cc12882772be606d463c8c6918ae31ec1ce857d1112211a0dac0732be606d4128827703d20a54a158bff17e230045ee83a3061107a603995f304a209dc0fc9559072e1f343e7833b2bee07a461a8d17193a093c68d41e9abee0e5c3e687d123021f3c0f48d351a62310c1278caa83f357cc3a4836d21d60db4455885683d318d4b0e41b580e6094413b82050c9e50ac0da829903d207e463c8c69180e31dc63d847f27f507e6102942b0c9e06bc3a1903683d34c0441581f91c820fbc0f441b5840a50ac32787492be606d481b81af18f231a462b8c7b178a0c262be8846836b39048b2407385460a9414e8073114a0ceca624073853a0a94151827700e62f2c3688bdc80e70a7415282a300e657cc43a4073867609dc15182a5053a21ec128834d073e1f343e89181117e0eec3e787bf0f5a230c4638c9d1a36072c15a878306fa06d41848d111b66195409d8072918f06bc1cf887b069a1f343e89181117e0eec3ea879d0f9e1efc9fd8cab2a2e0ad4184815503e51b465e183bb0da1230e19d8362917f310c9fd8c348da32ffc3688bf090f72f740d78bdd10f6330a45bc8951db922965dc8b6317222e9c2898b7091473ac40af8f7290ff041481140d78d26) (ReplayFast.packedGroup 6 0x339c29981d90add059601b8cdf058632ec9448cc719a210340b28b2719c6131429985688b1b14fc94442c3806e337c16185a511a910c62d082510e890b0e66c825119ce10c4671915d1846334432b8373058510c601b8cdf086233442d28cd906761dcc1878c8b19ce19541b94431806e337c46a92cb0b3a3364673851d19a213541f182c282cb00dc9408cde80f34314a2790d0802f00dc66f92810b0a163466c807919a213542188591002e06141bf8385076a52b40d980e0802f00dc66f859100fa163428e8595002e007c8fb81648b2b00dc66f859100fa322c2c68cd904ce0f5c1f18ce68b23161425491a30eca03d41bf8266886300dc66f8585086212a40778a84886302e45424079a502151c240858508620de40c7929b254e01e48db81848b1b00dc66f85850b4216343a280ad150916362c288d5004e167481183d725d222b428684b50e7115ce36b92e883b300dc66f858322de16145938cc7088a108c212926f201252542d7800d008607645f080a51e55076611b829503b2592c5c941f78bb607da2b4d1030ad2405c0bc8f8c8adf00dc6688cdf0b3a161459381292512331c20685a30a6a3df4ae3945b22ba1f8c077863f10b619946458c230d323d0c28890590dc209048524569a20649bc791455dac620d1c5334281850209fc541455986fe4cd2294c06f0885083613b87b90416083477d44b38966098a26bc58528410dde1a882890d1218dc0f0817906ed131e06194bc891b508c5f641b5806e2f2c0da8bfe891722dc263855d08aa443223ec03717ba58ac62b445d9d3a41fc22a9080881700dcaf943ff806e2a0451a827b14950fae1f58bb30d8e2df21f5c6c50d922e021eac69b11610e0e01b8a5f156a29c42768aa28673148c19c95ac815318dc1bb943d01510e0613d8782869b148c19cd24709f50ca6abc871e842700dc55141dd806e33320cec18f03220dfca714199867e15620bfc6df03b903f601b8d2e81e718dc31a8bd881cf1354291808081b7148c27d40c18d661372049ca81006f06740cc80fd006e024c8f096390182039c0bf80f30672516c23e819a812700dc30580fd006e590c1948aff01822ca406d80931642516c1f58b0881b703f401b832915fe0304594858d0ae62c949be93dc806f4784109856f006e03f41a6819b28b6036a1a6c34d08fa03f21a6c0c1150d0ce64fa80c106722822109c0c104250c7e205884d109e45fc3dd93f50e5503f607e8a072c722c9a07ec0c1042615bc542402f8cda4cdc07e87a10b0e12042b495bf087e15ac1ff84d7005d0a5e1ab87fc8427071424640c181820c7a06dca7d0d5a299a063c0c706f1030606080db0b221d542d440c18332067414b82c701b616445938a8525d20d5c06086d3017a1d34a5586b921e1036e8f09639042615cc01b80e7052e56740cc902301b2071424585a90702217436d819b0f5a532c06d945b0caa0d321c0c40313fd084e14b8199038a281a108c3810ea5060e9548e710305063607688e082eb1b7c3718c8c81db049c0958b1e81270a5c1ea82970126528c1bf817508ba03b42c886ed0b51024e14b817501da100c0cc818d01260e0c587418d833206741c185a916121b6c10841758ade03b4b1c8199033a14a43288b2881db084c14b81990b2a0a740ba940516aa23ec076818d162d05d614b8175053a06640ce8297165203b447d818d16111656b1c819d058e308c6738357017a1ff20bac29d01da05d22bac6992cbd15be16882968427084c14b456783960cd22a1c841184a0efc646453b873a4f3a297c61d221910f62bc843c866b1b9c19a41678a5a059a14cc7250531149e93785668a430eac40b450f86a2165227dc5790d150f8e2c783e289db15e49e841e18d8e0782029c3bf00a513262c79442898f147444a4093854a024a220c3970eed03ae0758440861700dc60340e7858e00da055c0af01cd02a61cb830a800702ac00180a889171f644fa4483a17e436c2728f6e88a318ec264443d8d9a4e5492384ec8813450488284951e490f9e0528a2887b74e6c42243d5aa2a00da1cfc663153d0e361dd83bd15f90e0e29384c687031b7c3718b1886fb516c0cd434d940a27c44f989f704fa0efc94f43398a5e281a19ac793252d0ca6163831fa3c200da184c3d529550be65618345158909be336826e85d7120444c42db91d240ca16bc7d70bae114476542ada2de0ab2165d16f0c250b26775840921610afe1c683832bbd0ace84894f2855b013417c426d85720eac12c86dc84cb069c0c041c787561f92017c02f0fe5014e0fd8279282900c601886dc806f067401b81c700a658e4601405384ca58e40294265ac7209920e3c1c7006e0a5c0e2922880a7014c60c4265835a0664577424f8df2457a0e3c037033a290201bc03704a2071a01bc1c72c7200dc0ce848d038e0b440cc8afe847b1e6c2d641c7806e03cc0e38037033a295429083af103a09b20e3c03701e600dc0ce8a5514ca071c0e2c3af047903ce0cc89f4806f03cc128803681ef0dec159403781e600dc0e280f6849b1b8c1a4824903d31f1438641c5a04603d406d848b0756164429d8199038a27bc1af81e906c2205c2a290d683d327bc974902329fa242cb1989f7002a072c2a28832838b0f5c38a9611052d059e09e86e309f503de0798037038a03dc0cc8a0681ef)) (q (ReplayFast.packedGroup 6 0x135406b8c1689ab13540ec44ef83b2457462384d58a4a13541f184ef22ba0cec31f966f027610422c8c5470b39076619d863f22ba302c09d801703b2094461285a30a3a14661a587f483b309440ec433f89aa0f8a06ec58f0dbe14b406e40e781ce2ba42f486c7058e2b8409a86d30a6e16d2073cae10fb617a428c8aeb0e8604ac0738ae70e822b6c574834f09da022c56c945b15c5039e2f4851d0a322bac073945b15b20cfc2c847db8bd20b1c28c8aeb15c2039ca2d8ad9026a1b84364812b1f621b547d740e795c217a40958ae30bd2039c57447a98d8a15e4a9645e98bd22b6c28c8aeb15d25944570808b15c6516c56c83452b6910462c7841127d117a63a18ad70bd214645758ae30b1e1f2c09d86df10762b640e3874115ce1f6c28c8aeb27ba1ea241dcad70bd214645758ae30dbe163c3e5813b252e1f6e43891cb27e22b822f4cae10bd22b74a2d8ad90f9604ec1d583c90a322bac29a87db07e60cdc57487f58dc20f04362827106e3446c1b8884c8fb714d428c8aeb0e861d04573834b0b2316443d4d1e115a917a63a1945b15b21464575853f15d24a2456f85e90e822b9c32786e10c6a00148f09555087117a637587428a3309444f84503a1d213220e2d1e103890e961d287a90429128eae882128447095cab08086838b58e400a922a830f160c3fa94bc823f160c9fc4015879252b411180150d16047c3d183a70426516c45f86b3068e574208fc015038a0f240c8945b04460ebc41d81870ada58e445f868b04261acc1a3811f11de14dc18ec6c50c5d047e1d783c9002a064441d81870ac6060420a93630542146408f88b8828722b444486ad0615047e0d3809b26790056b1c81430f964ee400a85e9075e071435d88eb030100560a183c90a0658e40cd91e10286088c08f80770f964ee4b19813b117e22dc35983472ab6072c19a85c302be408c00a8f5a823f0f240c883af0792050c18e80b32c72066c8f0822326c60bfc03892dd0fb60c542b1811f042608a410e852500ee55ec3598545094517a60a183c90a07242c0c8431d882a17a20a1c3c9032204fc0a19021027e050c3bc8223063a4c743ed92b70a05228e451816902c239aa281c5450ff21c0c1b088d70da63b840af8f9c863b050cb1c813f04460ebc17f81870ac60c7447688e9034d0c761b0831d0a0615143fc91fb11ae1b4c83492ed20563b848898f2f227e016602c806183c60182476c7f90a8a4a3c46b86d3007e23b2477c8a50d1618d444948ed9dc205a486d45e98bd20602475c3c926c600540c8411f87920ebc9b18191023e00541c9856325b923a604d94c291cf194c0e5885886230c44454868122c123967f481e71cfd238630b923b2b09237e01395be91bb0e749e647b98af21bb23a5c45528d9074e63e88dd18ea1ee43a58b07044631641ce8c710af2035c36293730116313c4318c7f079e202c9748415234e04fc09291a303a6298246ecc7111ba237c583813502521b4c3628fae91bf516c46e87b904461b4c32083670d8a43c246ec7b911ba1cfc62c839d06ba31c49b988690ec2065c58390230ae62f343068a6122ba302246ec7b90e962c1c11187448e9729840cb963918b100de01b874a850b00dc1424073806e01ca39bc0370e6d19ce01b867291af00dc63748d3806e50aa467c0372b2d231e01b94e0918700dc65348bf806e29c245bc037149522c601b8bc2915b00dc62144cb806e132a452c0371565228601b8d30913300dc68c4895806e2d42449c0371531134601b84d0911300dc609487b806e2c4a43ac0371899217e01b8c9c90b700dc6494859806e321a42bc0371955211e01b8cac908b00dc6794841806e342241cc037194520ce01b8c3a905700dc6924827806e33e2412c0371691208e01b8d10902f00dc66a480d806e34aa400c0371a59067e01b819e8fcb00dc66f47d7806e330a3eac037196d1f3601b8cdc8f8b00dc63447c3806e297a3ddc03718ad1ee601b8c768f5700dc63c47a3806e28d23cec03717a91e6e01b8bfe8f2700dc5f84783806e2f723c0c03717f91dfe01b8bf88eef00dc5bf4775806e2dc23b3c03716c51d8e01b8b8a8eab00dc5c84753806e2ee23a1c03715c91cbe01b8b228e5700dc5a9471d806e2cba38cc03716711bd601b8b048ddb00dc5a146d1806e280a365c037175d1b0e01b8ace8d7300dc5d346b3806e2872267c037099d1a2e01b8ab48cdb00dc61a4665806e2be2331c0371881194e01b8c1e8ca300dc68b4647806e2d3a30dc0371a45184e01b8cfc8c1700dc6704609806e34ca2fec0371a35175e01b8d348b8700dc55b45c1806e31122d6c03719f516a601b8cfe8b4b00dc6754595806e2a322bdc03718c115a601b8c2a858700dc5f441ab806e1c543a48ab51546297c3668e4a82cb496409a888b1f5d005e1288ce702ca15a466c851d28b6322c1a586e12c460b0c65d81650a3a15a466c8cd104a2339c2ca8be122ba516c2a18c8b0dc2005c59381290b7606ac66382050e5106ae2bd840d014a05ec3bf878122fe202c0d5872a8b2b05942b48cd928b6322c1a5915d04a2308c673851d0b2216e467145918dc258922b7c63f01de22842d044318ce210c22b4c4ef02ca0b0c2a345338dbe1cba0ecc67b0e89059601b82c319be0594338859c82cb00dc1618cbb19be33442ce81652796) (q (ReplayFast.packedGroup 6 0xdce8f082a32c7219ec26685bd0e4a1d244568657216e4a5496d80ef170a16b42d282d107f620ac21188990f160dca2d6c8570e4a2004a9086e72175159e1cc8784899b00a433d86be88eb0cb40ed8738854709442eb424d8a5a09320f1d05f03c6406202ac055268a0a8a21ac007207e3b521b9c2c30b590a8e22784ca853f528408d8474852b0d74440421191aa4d820d3c3bb07d10606235861c8263204c0ba410ba186433c2488f1680530a7c14a82a30ca2060401493bb026218fc19d890b0216069c1128107295a0dfc1c3941704a248641b587c90fea210c3a28768834f094419d87db0caa1e940cb8372826310d4014c181295a0e241bf8387052a0cec31f941701de094432880ab05460a7c0398749034e142c0a28141007200a40dd823b0f920b940988649007e1ae42ed84cc834f094414f833b119e060431f813b0ca20a5408581a70d71042e07780c3254e4cdc085806f08ce48220d3c5fd0cda208c2b3885e8303069c19d863f04a202ac151829f06d606049dd835d107602ec01c86f9032e08443a290f290871be41ae836b24321f2412e88131eed20ee14f82a304a20cec0d3835d06d618fc077865102161fc43a285509027065c1084181853e0cec0d3863f027603bc12882a3052a09dc03980f7017e060408541a7a95a0dfc1c3833b0c7e0944055829f034e02fc08380bb044a486401c87c906c61fd637c81750c823ad40af8f768f930dac17841a7834e1f223edc0ef0c7e042c25f84672575069e21a80ab0c7e0a5419d80ef04a20a8c14f8073119e1d2441781a7021510d612882a3053e10d23e4c0ef04a218fc19d865105460a5414f890b02164aec3f88467097e55540ba836b0fb6527c0b087c88fb7434c78c8491218d1f2607782510c7e0cec08592bb0fe2119c25f955502ea3e5477a84911f010dce65f8c8319920dcc660470fa94e2cd2328c6510e1e0a8c14f887f0cf11e9659f8b37166a0dcc586470f8ca2041408380ab05460a5414f827700e6060419d887f0c7e233c3a4813b034e03de46785a50e9a065c1ce86470cca1cac43d92370cae1f3c3df80f70ded069e09d94d70e5e194c3aa88590c16072c781833502f2205c4668f6283030ec405590250302069c03788128ca30944328870e8e9b1d540cb86c28e1f0a7c46782a30e9a55bc86f816b1d6d0fa62bc83e88ca3168c151829f0e89140ea28850308aa111c76545039d7e113c87c422b84562152243c5610b39017602e941683ff124c2478f1e814307fc05780a1090e227a264c5370a31103e2d79098861b0c346628381ac72026a186c09b061a094468e430d8702194439283d906190e060cb8b3a86a3140c9de4231877a4ef443891cb0992148c2c786df10d60544a0d40dd81360cec04d823101ba23d45a28343013609448ae93bb187a34a45fd8399070108c630d80dd8676037447a80d704a234da06ec5250dbe104419f813b26a223d204dcab90462074c363809b15060d4406e8aa50da615e4a5390f110c6202c1b3961506f908c606e8aa501362a0ca5388630eb61b141ce88a506ba065c29b911b140a1b6c2a994ab14e608c455d40dd81ba29cc20781d30d5a2a92207c09b150603745398745154a035c387819a81bb516c0cd88a501ba28142a9840e81bb026c0cb8a82813722943e58015027628142c0809b03a6049c1ab86c70f4a1cfc9e48abb14e603741be47a58136074c3638357002a281409385810f4a4f2453947a58136074c3638357002a281409383c9114a1f2ca2d819b0a5a507c55d851706420fcc1d68a370baa1e9204dcaa50e6a2aec3e5813b013614dc28c8a7281371cd455d83ab07924d8c3e582b906c2516c0cd87c90d7a4f64aef82f302de026c17047c98dbe14b400a8a05283a0d7c50f47a5acba2a6a3c7c35701b91d0e26c81368e6b229428b86db0e7e04e432a83ab0f964d8caeb813b26ee071c06c8a4d04ee29cc50f81cb274a210a387c8a50e6a1c3c5414735914a065c502863987661d9426b902305fe4ba214cc2990f060a0c458404b8096033a2dec7e5050622b22dac1970f0516963f28197112913561418431832e199214cc27d0512194a0bac29902ea336a161c251058658e433d874506f610c2246c5a5058612349dd84d4891b169424684d5832e2cca246c48d058613545f681fb067632642d283bb050606b46828c650c6e1e3a246cbed2c7219ec24685b516661d14a0982c28b6b33bc19d8c990b4a0b0c26a80a5068a181a2d2c33b058658e431f915d0cf610c40a081450b4a160c17287c88b4b0b0cb1c867b197a13541868c81281a21bc8c085b48ad30d0c0cb8b0a85870b0c8f085688af718dc1d383b9051218e2161c6130676216c1df85bd0e3a00543ea82830e6a0b0c0fd86370f1e15ec0d688a70b491cd630985bd0e3a00543ea839d05060cec42d83bf204a3ca42b685a50c6a18e61a193cc8b7b58e40cb87d48b6b32ec65885c9163513be258963c89ab58e407c41d9825216f207cc25101f2457460d80f922ba19ec186819715e903e60ec84d504a203e433d84358e8a0dee2b785a2861b1d14a0940f9a2ba03e40cb8af70b0a4eec5e08289073213bc21a87cf0fa20cec077863f05a21efc3d28c11095204ec61980a30c7208541bd8735061913be1a1834f1822154c60244d584a20764277915d0676) (ReplayFast.packedGroup 6 0xf3c01780fb08721e8480b80ef01120f240a2c61f016e4bbc28140ff94fa065c4ff40f581ea225c05340ed831a03b457f40f781ee00bc3d0945b295a064421c820502764a142d092870a3a03fc3a08145076618841b38641032a1b4c11a92592196111c86241958da6496486841458a3a04ec17240ff8a3a04ec3a2801507560eb4327823501fe04d4445866f1f2103fe11c809a81ef06440a28141028e04ec07b802f0f4212fc94284b922f603bc07a80ff040a121ca698233087209bc28e8253011e065414c82170a06109c3918a211432284428c8a22842f0c1410b872314290c161f880b685330dac1b4841f053108e6262823885cb0b140cb8a85150e29f428c8a6684a74ae43d09009097e03bc07a823301fe534c047861d0bea1a6c1b58253016e1bc40b0815f1d4e3aac2238ea8858f2c7c5948b090a322c9a162ca07141227fc28c89f6856b221c54e8a7b0f522a52129c133110503de784802f0f4252b40c98191087203d409d8205046603dc12992870a4e147414cc02f0f2e516c047861d0a0608d2129d285005e52b40c882050276516c12987a1250e147411c4253805e1e84a568193032203d411980f704a609bc1f7938b0c9e034c102813b0872516c8f0809b0cde4a1c28e8235098a3c1c8a5839f0cae19fa137c5a1005d094e01794ad23c20fcc1f88741055508e654e8a6b153e146454a4235952229a45458519152508ce2c286d729c903de01781930322081445a8439295a516c8f083930f42559c94285a101ee08cc05b40f7884651842d980f684671d1411a80470082140c350869b047208ca11ac745011e140c350869b046a08ce4438b5d08b9081601794cb0a1a4a1a0ddd2850b410596369816483571b4c09a888b24b23dd20d1d43f197905c6520819713e5050e0cb89f681ef051c16240c38f761f940ee86ad10b102be05786530786182a057c3bd07761702050c1431065014e29b86c906ae0f0437082712836213c2a685be805f014c017963900e602bc05085a4815f014c0178073014200bcb1c80af01de52dc02980c3032e21ec35686ec8187065c37a40a181de18fc471810e810317ac356861a805f014c3e1868b0142024c017809b0102224c48988690ec2478422088b6810300bc02987c30142024c34581970da212042c382130da604ac29b80810356464a017c0530f860284049868b032e1b441a780c3112600bcb2388b704260ffc1dd86e48187014c3e180a101261a2c1a783a30afa1f64434876123c202ee45b80c3246d028634580150da2014c3e1812728b622fc15a833d2bb9014e02980bb2c72005407b80a1040e1cd436888bf0d161e8c0b883a90e220d2c40c885d10c621943d6875b0f4e068c4498677116e084c1df81fb04fa500c3b583052a324d8a0d1c81502df478445b40bb81ee028402982070176094445f809b0d161e8c2bd8579042503de05080532c16567433486db0176233c34595b10211028641780530142081c45f86d10d161acc1d4834709450286128805380a602840299639015e201c01b80f7032e191a07bc0f700a603bca5b9639015e201c137843081ef014c07794b72c7202bc403819710f61b0c44a827f0682594439580e703f6183428987cf0e32081437b405381ee0f249b191e128b6064406c88b702761a2c45f80150da2170c1e4816f03461e8c3598673079a014a0d1c2a10d6616dc04d416f87520eac1f883370ce6042688d821280af015c82340f781ee14dc10940f7a8b6084c3398093119e1ea434540c3812622dc13f86b2815f024c07794b710b2005c0618807015d030e04988cf002e1cbc1d480bb0c1603bca5b88590dc2446c0ee40bb84a2024a057c7bb0d5a0772055c093006f58e401b80af0f0602ac1b980bb0e5e06b4403833b04a21f5c40b88590c32182a05dc0af2c720dcc01b8783074e4784329829910322174128833b0c16068c42c40af832e0dcc33d80372c72478414c80ab01760eec19d80c3015e21ec12885670e5502be0558373035a02bc2bc857d108102be05583730cf600dcb1c91e1053202ec1dd833b018618dc057839d0e4215ec42e88c322fe551c128884681870e7416385e90f3a06b446987930686189205dc373015600dc8f088b1032e19940d6866d0afa15ec19d8888815f0dcc05780ab100e065ca2d887b0f7215ea057c0ab058e00dc40381970bd102ae055825100e658e48f0803705320dcc33d874905a20b9485a86370b6a039a055c0372c7219ec8f0829911a6193c039851e806f00dc061837307f65234b1c802923c216f43eb87bb0e5e17241d1812710ce1d7c0bd94ad014603bc1bf8389021208cc1298558806f00dc050c0ab01de00a4a56863f071205040a280392aa21df201bd63906e64784061825107f6028401b80af017618fc0b788c709aa065c2d685d68143194c3eb860b102e17c4397403787f658e433d82510186478431f83b10e9200a409d86510376028409f80371e223db40bc80f70e5d06ee1d88029105206ec29882328ca30ec408c80a1001a1d62050c029097a0284084806b00350fee32880bf07fa00a4077863f07f659140844651817e0ff4014833b01de1cb22ebd48d073a4f3431a81970e3116f60cb85bc8097012c1fe45bd873a523433287190dea0a0c1dd8635069e4f32061c0c3005215c22d6c34310f5))))) (q (q (q (ReplayFast.packedGroup 6 0x3740dc8cbb034632cc9b5885d22fe1ca432a863f01de20fc2ce850b00a5025e04b96390b29025eb1c8097014e08e412740a781ba06e454883a9012e066c3e5813b0d622a2a04bc02f0792064409d945b0352025c28e850d0a2e08d416180a719ea340428c8d02814f0f240c8813b28b6025c28e850d0a2e08d43a082a509dd025ea1c945b035203740dc80970586457467a8d01185a18f409486c50a6e0efc12b8d02812f0f240c8813b28b6029c31e8234808f00040238225019a025c2a4424d878a0ebc40e92b10b0e120407a95bf28961d0c3bc83612761091e34486c710a1037602580dd048e005465c80ad14f1091e02580150fa9088e1af95d081bb00540258222817f15cc81140a9855e070c158404b809602fc06e87730151037605f83d9048e02dc025863914ae1b1c54840a9848e0f64126819b017e408c02580b70ae6466431c835d02ee037452b8a91145a02a4344424d848e02fc811804b07b202dc2b991990c720d74a2d83670da622ec158908a848f094405fc0bf032e06e205fc04b07b202fca0980ad0e8902fe1268a928097165419d81a904de09442d44013805202fc1238013009608da126c26f0352516c1268613104e022c422426f84de1b841a28a912aba2a2a137c27b04de45740cb81b927760a64617850f17d50a661cb86e1068a0ef436387ed22c615342788163279109ee37083450c260e7488d884484df1b841a281970372161413788070b2109be9dd91ad18c6446c62f425786961b84138941b109e1534acd42538b064a2431f84810a0e151a127c5a9049e06e40cb8cbd1526123468187410a01093e2d4824d8b0a1642111c2c314f107167348f7f08aa3e3a0dccb31038a06e458d871d04462ccc11cc73f0a01088e0e28b2d03722c6c11c8b010a5a0eac9b183c90f96009c126824f04462bc459586c50f61093e0dc8b1b04722c040e28b2d049a3a3c0d483c10645088e11182572986242a126c35f158d08e60e28b2d08062caa119c4272a15085e36d851683a70d2c36283710e15071638e81b916361f2c0e286e916650716a2d81a9165606e458d87cb027613220dcc3d9016e06e419d81a88373094459982fd0ad24674370911b165506a6534915d181a06a46408c97037232640e282c3192a46349de8c910b72323c5e892390af209ec3ab41c58352320464b886f2302529c64741b984a229a20d4d63914d105be29b8a7c821314dc54a40a78a6e2a2a00fc01f076605240d9826480ef0054031403185720f140184063ad22018c3e180a70da21a2c2c087d90d8e2174431917f0f7a01dc3d184170b86085c0b740778b961aca031c0a70da206a403b94b90e7a197ca5586b30db6018c45f819906920ea4084406387560ae41b095b300c501de053807705363a3c36881990b86074c45f916310de46049b5821280ef170c45b821710e21f0403b833706c222fc35981cb2a6e065203bc5c3116e085c437918103521b4434580770b020ea42d3871e835306e40d48125038a029a10bd5650329071634585c30756101445b83c300ee516c0cd876d042501de35988b7117e19cc03b8751005e1be20dcc1a90b86074c1b088bf03324e5c10941a9ab3a029a093c3ab0351029e36880a70252084a053c68b23c222dc09381c525d204ec0538361117e1acc1268194814f071481192e9024e0eac36881b9117e081c990813f033614b405382bf0d7a3f94431880b09f6084a0dcc1c50da2049c0dc94cb0db60ea41a5810883730eac1e483f104ee408c06c88b70102195410b88bf29fa0d2c1df82330d66072c0dc42338f5e206210bc3ab07e61cc41e841278da207143e1812706ae1a2c2c091b10d8e218c9e4875b25d222fc0a3819b0a5a08ca0e2c2130b86074c040821710de4f740e2423386aa1aca10bc6d123024dac34542058b0a468c0c292d500d24a6a0eac7370fad03f61028807022e1fe42a281d50e8e03f412741d58766201c38a92e907ae075448f890b27720c0c13293390c520d92106c39d074e1e0a102c093117e0ee41a1839d07c21f448c094a70425075697480712045074e2c78194813f027c1c9419983161a2a0c6c23f04fe0754a7c40e981d254d20c5c18b0546215c3f2802f100204f437384111055062eb1c868a810322840c6818b01010656017819a831b062c2f581d3013622841c087cd0686065c32381ad100e0c340c6891f048e198c2898780831b074c1c087cd032e191c04d8807101a186c292818b0bd60cfc304418b8676026a0a2c5b3103503c6078810e81f723c446481e71195015e854867d215500961648e4100ae56540ef802481ef083478240f58b0616aa03cc07901ea2d9c5d540f58c6e18d45b04079861a2d9431d8bbc80a712fc07b83cf07920dfc0c5805300f212e42b2851b250a061428e80ef0db6221c07a8a8513f2533c53e40f5832e27fc3d48a0680f303dc0c5951e80a700bc07b837f00a601143b2804d007e10e40c580ef079e0f5c1e484b90aca051428d405381ee0e1c03c805301e901e626084850df9014e07b83cf07ae0f241e983b7005e1e8407780fb0316029c21c84d90112145428d851d202e1b6c0c684f90daa0d9c320805324b201e2029c05314ae2a2c5498a4314d20e5c9d981991099014e6598cbd1902314402986c90aaa506a0c6c0f70316029c26c851b07ae) (ReplayFast.packedGroup 6 0x3fd40aa816902be3ecc7f98f511f6a0bfc7f08f3b0bf601542478fff0bb6238210dc8050691013e1078ff7062211ac7fa867b05ca086c7ff85f3009d086e33d8311068e4954a26420f88ca083c73b821b000d083e10788c900de119412f82a30b32401a12fc06f08ca5964047421b865222747fa420f88ca152a084c1090dc20ad207cca2f0f2603e418680ad043503e607c835d041e21a42e888da81f30f6407c421b832e039a107cbf50ba24dcc5f741d9a77a007c437812523024ac41b9937283ab3b9c8a28311225d0706094834c835b09dc152829b0542029c3a0959d273e083c12f81ad0caa4d8c3e5938b01b204ec375856d033606ec0e08a39147628c41b986b0838307ec0e08a09153e0e7c55e8aa9025207520e0c19b0b1e0f0c94f87b310e614ca0ddc1d9149d06b615280a70e82168c152820f014e1d040d686a308ca06ea0d6c2a5014e1d040e081ad0b45070615280a7250a4e2a0d6c2a5014e083c29f869d04be1d049cf82a126c61f2c10d8611244206b40e0813511163e9a0e0c3c90756530cadd933d2ca656ba0d6c1c1035a509a12fc2a50f1a029a107c2a5014e1d04b2e82a5014e4e7c3a082a101a6083c34e825f06ce0a7454e89fd06be0e5454a429d80fe023c14e837b1d76124c760437b8922125476b429d80fe023c14e8e51091e393a1b3d009041d0a76047807f1cad097e0698a0b13de285c43c8a20841f0a8415280a7273e034c3a0820f141627bc50b80a504be39bc510425f854a285c053939f13de15fc1508a0b014a0a6c50681fb04ee18b41d2824982522862107c2a5014e1d0410786a3054251cc2d181bb227a1f2a107c2a1054a029c9cf80d3041e281c54e8a39014a0924553938301763c7a124c2a5014e083c54e82a114724e7c50380a501a601fc72a420f854a0a840538741273e09240478a2f0d26034c33d914922ca3ccc77582e5041e44643b7903284930a9405387410542092412f9383146202ec88c425f85420a94053939f0d26034c3a0916500fe3b542498e5484931a4c15280a70e8218ec8b242158f1e28f20ecca4713e629140ec8a24841b1dbc982949323a9075631d83a4835b152448540db8252036a0d3cacd07d22d02039c1a7041a0f640ea807306ce16920d3c383041a0f644678197053a069c10681d5035a01cc1b382490a2619920d3c20d04be00a413b879b006e020414e8767034e22c2106c38300e607540d68029054a0a7415787d70f061d54106863b27f621943d3836706f507560d68073005209dc1cb8199041a0e6c3eb87830c764fec8f0803710ca194c04087a703f6085407e81d487370d740cc827704be15e401b8081053a231c3ab437d8c7623720d6c37d00e60e5c0d685a4872f0a941c1c03701010df612f803701020a941be802f04a20cec40b860b2b6e21621bec073006e0204152829d07060df415283bb04be09dc1f4874c8707194c0cb81ad0cc90d361a69372870347d489a94d702550df60d68072865b095c346425f80521dfc41586cb00e6478401b883301020a940ee835b0a2621040d681970dd9092614e82a5005209dc35c87d7073619b41ad92370f9e1efc40782490bfa0d4c017882284930a943eb86b906b60a74336887f04be4ba4442813b0db60cb4124885f028e0c84411845b0a5a0374216812a86f7194c0ea944886e70ea41d380e686e304a41d24367879e06440c9813f020613820e7c1cf0f321fac1a143658d8a0aba1abc63b164d0d562be853a86a327bc13f89f28503284c1408a40869f22cc462828d20b6424c0ef9014869311142654347888a13421a2c445245d0d0e2228432867f1114217404b88ae012a19ec53d00950ca622a804a86471164025431f8a56012a188c44f00950c26226804a860b112c02543038892012a17ec44700950afe35083d4803f148c15f40198032007a018c36100610156227805484cb0ecc13242e580661d2a16bc3bd06a10b261bd802e81f303e401b41f78d1e07da161d52f0a850abe00b8a84855316148d1803f231d0a36229804a850b0a14458827f0ecd09061548029055d082e29a804a82e7082c2e98241051a1edc3da8837105a05ca15fc76d09f61b142bc836f10164ed202bc6a501360c4402b88a884234a0c10842a38c020a662598442852b523c4fa428f86ba29ea13dc01100320232137c48b08f6012a060c28f0966030212bc4c50095093e24990bc8473571c97042358c3a04aa0e2c04b038a21843784213867620f4a5f42078bca49120e9cf7502be3aca0bfc17f033506e61af829483531dbca85407f80fe012a0cac10b1e26123c78a412b88ee140c02540d785ae012a05dc40d0095029e03b809301ae029c2e182130d16022c1be40a781ae029c10387f9042601dc46780930d160e74a5387a910d21b6c3b083090175035e06b821281bb13fc2aa84fc81af01dc049868b117e035c0ca40b78a6e074a053c7c300ee024c109812b069e1a2c1c1840306f9025e2c786df0a5a506a025c0dd012e012c3ea80a7197a06a439d8cb9058602da0d4c04b012e1f542d180970096029c65e94ab25d214343ea85a10ce229e20d1c3570a5a1b7c2c7831e819b0f0412b40a7812e029c06e80b6814f025c0258cb301ba06e404b804b197616041d480a7196a0cec0d486c50651029e19d81a907821c9402580970faa)) (q (ReplayFast.packedGroup 6 0x4e01b8081022e47841fe8017002a062c00987ff08160b0c1b180c3014209fc0c6870510ea1b3441c405d83ca4eec1da8499032a0054794855d02ea479c05980c50b0a061413383d707160e2408681c306d6079c112805d00fe405c75b86a101a9017624c801506d64a040d3855d0b0a23540cf941302fe05543508fc100ba593a0f3ce9d00fe23540d841e5a7760ed424c8195002a15740ba91e7016603142c2818504ce0f5c08681c304820dac74e816b00fe420c29f81b18df205fc84641a78df250d430f853f25de593a0cacf2927760ed424c8a1123ce02cc0628585030a099c1eb8a23142e04940ca819b105e235450793bb143202ec105843d144105d68f380b3018a0ed42c2818504ce0f5c00a8499277605d45088a1314460f741ef8a210dc2446c50c4195ab6e28620bac3b5093200548f380b3018a16140c2826707ae070c9dd819502ea299c13f8a3e832b0b3c5434175a7760ed424c80150aba070c0ba819b027a0cd40e581a682eb4eec1da8499002a157413b91e70b0a061408680b3018a070c01c818f285e06c40ba819506d610ec37085ff1d6906c62ae8a41032a188a0bad3bb076a126400a855d038605d40eb827723ce02cc0628585030a099c1eb8389070e043413f8a3f14a206540cf836b08760794a8782be834f56dc523419f8b0a005446a836b0df205fc75a41958b0a055403f81e711aa0cd40cd4175876a12640eb8015277609040dc817505020a2c04d4175a776479c1da8585030a0434062849902b610ec3ca954f1791056e00a836a821b4d9c335818e820f005c087402ba22a00ac8a04105854a442a081c03b083103e68839123060a3b5a079c0f917b103b607682fd06223b02076d0fb06523b3206ad0cd21820ca475740bd9f9e0ca47e140ad8176441204fc09f05fa0c44762409f9da20ca4880401d803a449476c83052211025e8a083291dc901ce36f93bd26521c2202ac09f0ad500a61948323221d007600e90fd06223b0a00ec32900a9005e04b8197003a0354a2d80ad012e58e400b8029199232fc64181290d8a0332014d63906020074a2d81b906d602b404b8177005201cc05e810301da042c34f855081db1dbc07940bd81da04d405e8f7481e70b2c17b82df252101ceb1c8073003a516c0dc836b015a00a4369922101e6040c08594612942056a081c01d28b658e41b5809702ee00a4081818f2536064c1c395832b9903ce056801d00524884b1c945b03720dac08388af0215035604b819700e6007432184cd2c7200a406a401d8676007206ac0d517bd0076056809723c258e401482510b760b0c079801702ea06e4082801d2236332a00ec10d17b60074669410d82521db436285d517c504166648cc1197e56dc64140f3832e025a06ac097099a02b418680a50afe4784b1c82771842333c07981fb06e102b6039965d2c7247842ba8240812f01cc014809701ce02b41804097812e01cc06a802704a503561808073015a0cec12891e101aa0e3413b810515da2bec5798abf068215f4086410581aa58e40828ad115920be4289410581aa0d6c30687d1230204149fd870e820b03541ad860d0fa61d6c04b8251162e2d5437082d481ab035434f86a10d3209448f09639005209dc57788d916522c9c58e8ac506ae07ec1e1871306e64fec357801d10ba06c4718916116421dac0cf86590cb6516c3c38667056e2c2206ac073020a040c0c983cf031e504c01482c92772242c06a4105820a52ca086cafb06fa2bca082c0730b4614742d09413012e0944b1c8277020a041c9c1818f2536064c09d92bb2c8a0e1c1db83cf00821f24163836b037215442b68b3d071e2c0a04bc30100e602b4039825123c258e413b81950a7e04340d38aef16522c9c4688b2107860d7c04b41a787320e341ac81a716aa0d4c5a541a7834e0f843e89181294e0d4c5a3410d958a2b445658ad3159a04342bc8230832b0c0403985a30d321f8a085c10b049e0652180d63923c20902079d6390052005c0798bdf0c6e114418642ffa0123df2172c1ad0c3907e693793830225002636e80090b8d018e19d80a6805f0b9443d806300ee1cbc44a839d23c2094401786650e5620940fc86c285cb0cec03142d5867a1c32169c6c70ff901deb1c8076819b14dc06642b5826a3e72152cedb060a44a2151c07505450a862c18111022601c405884812c1903ee07d830105a90a76341916480bf017c24e86ff0d750a6e34182e484bf17cc340804e841f064409d878e82b714fc3814087810e03d43d084db02b5015676782fd1db100ce02a8e77006605ac7fd4055841e01542378ffc80ab083c02a84691ff901567fa8055000e083c0198ffb1fee11cc12f833f0fce474c14d90030e02104c802900710423ffa14dcff70066083c239825f00aa0cfc3f488050bba0a6c33d921d24010a6e0038347041d097e0198ffb0bee17cc2fd900520023f841698ff30e0e400c9b29006841f00cc7fd820f1fee0c24003420f800e00cc7fd828d1fea470c7fe4055806614b47fd403380663ff2027c34304be1fa2019c0331cee11c41078ff7000e0bf42538ff48067001c02a8ef9041e3fdc188846b1fea124402780330c2e17bca26821ba4aa0d22019c20f1fee0c4402a8ef908d63fd424880330b9a0d1410d87de84bf20141a34055841e3fdc188804f08d6) (q (ReplayFast.packedGroup 6 0xcbcb4083250ad60964114862b267102d610d83428163160c24080eb11aa237c05840b384ae026a02ac055213d02be284812a8157027c08240a9815202ac04d807f0b9221943ae863501160ea40578aa90446288a057c0a707f22dcc32a82770d0d02ae04d807f0b92219c3af863501160ea42bf8177014e01b4069864f014a3ce40bd873f049502a60bb807f014e1d040d683c90f2e12c4036888b24b21752045c083013606b4053874102ee0f24258816481070ea403f942510ba45fc041808b28b601fc2bf83a9284a218c405885d22fe02a4b1d8555281a29b43628537025213aa054c099078254e204cd1e1147d022e40f819a8107020c32b87cb23c204ec51f81f1066602dc52340838cae516c0cd80090f96478409d821480ff020c535945b033601fc274408380fe022c52c407f814e01fc53d8a9d002a27f41d4800914d60d2c0418a9f0a2e1b6c88d8a94810701fc53d800914d62a743e5813b09922a5203fca9d0152066c04c8a5900fe2a7c0418a6b079e083a054c09914b2516c0458a6a813301fc54f83d9014e065c4fe8553021229aa045ca9d01071ab454a407f832e029c4fe877325d218e404d90230dae2964517807f07b2029c1dd8a4528820a3c04d8289014e598454e83770d12078430a89fc80ff17b454e40798092044a036c06b1456017c0cd806d1476065c07380a70c72516c261406d80d628ac1ae805f0336516c51486e1146214dc3d48a3880d728e402f819b1462029c00a945b0f960dcc514813b0696132488d82171475017e02f8a2b146201ac51d80a7147207641b786c080d7029c2fc80e714720dcc0e0405f80d6017c5138a392b62029c31c80e7038228c2035ca391476022c518405f9472100c518405d87ce27da02bca9d140e029451c4055a1260a3484d4047880e3eda01cc0bb2b5100c6156842a80371cfcaa640198cde193c0024013802a0eac8b7801305760a7c17840138756499c17882f7057a5602004d45b00120bd41b083ab014e005474781c7002606b415c83c500325924a82962126160b042c488a32a12189c337401986c20eac07182b90e9e574a004ce8f05720d841d5801900360024172854701ae4c9cb22806d0db9006e73d950a801321b40044019814e005474781c700261cfc0d682b9078a0d841d58019003616641c988bd0a4206b4137847300de00c4155866b04d900c6193866b0061006e1d580151d1e0d841e282b9035a029c0e3873f0026006400d83270a421674ae3803125da046490c91b70cea11dc06095de80370eac00a8e8f06c20f1415c81ad014e071c39f801300320e4c01c94f3028a006a01cc2b907560f141c981c70e7e0d8474780390b6205142c4825504d20154101403985720eac1e283931d1e06b41b091d700370954155401983361c5c1c8800105e60064327866f1ad60e7c36f8005028a1b3a00cc23b0bc608aa009c73f035a0ae41e283610756197406996052b06011c00d80df064e049c17980990a92148401882012942158c013866b08ee47d42e38511028a0622007c05d001e0b447948587091200540358013103a1d9424c8185016a099c03c826b070e017c0a480190b3a504c1b5803903521294250876f0a7e137490d82de80732d741538387070200e40c78075025613cc15981b90066407c84385d300ad00e61eb8039037206c202fc00f0b0e004c0c2881d251e0de40c74013801e4a6c063801280af420481e879520fe137c74e401386fe06441d9800f25920464166400f80ba003c26b80a90106017c035800f09ae04bc2a983b30eca161400a801300fe02aca7180d10d76015c0c980990716141a041c00f0aa6056a02fc00f07661d9426b812d002a04bc2a9808300be004c15340a9802e201c1094083802a02a203fcb5d251a173a007c083001d01e62c2838b070a099c0c2400f802601742c28183002a01ac055800f0ee6408c1eb82b10c9e0db4174847523c22d7403c400f8026005400791e116b9007607680f8801f004c02e80ab00d6161400a800f00e2538c00e817d015e0db4009805d0b0a060c00a807f054e1b4c174825b03a6593c1f540af80ba01ac009801506da01fc15886a12825003e009805d0b0a4a6c0c2800f29c902ae2c2819c81434a0402e405780ae420c0b58e9c80af05a40b68e9e803b01748d181190eca0e142c284a9010601ac00980150b3a504c8fd86d3003a47bc02b812b0e8a0db435082e924b2422a02bd45b0b3a07d425b853900ae51dcadc401d829623542859259003901ae050806b0cd64d748d140a1831e0644034837f2af5020e02e8585048a1d940c2809326ce020c0c74093802e52fa03cc79500f2421a03fc07f02d2058472e407f9d3a057c7b2405d814e091402e8013014e478414280370102005403f809309ce03f40cc4093802e102c46b86d30b8901fe053801300ba528c00a801723c201fc142809306760662049c03701020054049407f815e0a14b1b840b006601fc0da81af0f8a0c2c28987aa80ff1ae43b387530a261dd202ec01300fe00543c180ab01021d5400b91e1055e194c13c805d012703f42008b8501ca099405c847e80bb1d543c1865304f21eec23e80331c8241dc85686cd03b9004e02e8013014d01fe00a8092802700541fe9025006e04942b68081022e102c19d818b00261ddc3b184ed0d95) (ReplayFast.packedGroup 6 0x7601d802900a6007201dc0291dca4504188912c805300ec04b8028807700a4021803b00963b5c1468edf01ce3bba025c029008600ec02583292276039c8a840439aa60ca470b403b81da0a8c0fa818e8053015401d80290182047c024804324ba01d2021c11f0902038c1318042807738cc6fd85df036d00a603c8055220e00a488a81f5007501e63308055087e01e489e901720123e840a78fd480f3402403ac0d7228101567608ee500a7177c21185df0fba0302021c0c101ea01249b085b30b5e1fbc26e403b9f8a05547604037808645ca01acf8705fa3dfa002d131000a3ba41889146800b00148988035222e0bf48a3403580864f52002c08f226200d48a382fd222e010c002833d22b2005c8578683006e3e9480b8427091240c4978907303be05cc7a48101111e146c2a34037806a05347eb4035867a45648a382fd0fe2445a005c4270bc204aa003c007002e033c0fc400780ea187419e913904de001c03a80551e8e040407c80cf0069001e0058006806b00341008036801700d404496870161001e00381c90112005c1a78035016201bc00580d926b601e201bc87d061900d606c80368017036400b8111011200d400581631f1d00d601f808925ce02c2005c089001600fc14680ed02b2039490c8fc280170a34044921e800f0364003800b006a00ec146830920b6415425581631eb900ee01a90570606418c82e816309563d7a01ac03520ae012c7484035851a0c8c746400b806e005cb2b92f0800f036400b80c3006a418408880750c3a440c189800700760684307807b10da014c0df84291f1a0234aec8fcd007a08fc08a800b1e49014e86681571f9a14448fc40358186036406380370112419c02a8313014240a401d80f121ae07ac01a8f2b007a014c0ab92191fa503c618990290342183c03781bf08523e6404695d91fa600f411f811500163caa01ac5d9041200d2063c0c301b2005c82c811100f6443400b92f1240600f407840c38162022603a861c80f344e4795902900aa082488690290bb2080a02ac01700a901d603a80f90d2a083a03ac0ed01f209bc058806f002e038c00686a5096e5962029d0d702c23e62028cfc705fa3f42008c0790849003603a80c703f600348ee8089115644f495d812a801b031c03a80891156187489e800d242204ac2f287c70c910036b1c80c700ea0224029800d115607ec89e80c2801b014c0638075011200347a5879f04690036029800d018e01d404480e7004e08340288011292a04ac06a850b02c20712028c6450c9d004600881bd00a20034008916f025644f428595af05de0c541e7822e80a3525402841bd9012034c110812b0a1656bc0de836c841b031c30e4053818e187406380750112014c455913c80a7014c0cfc017011d014e06380750112039c013803d008222442a385070ae2014ca2d91e100ee12d49aa80071e4a0834104909a818f1a440cf8053018d070e25e9212827f527c01f83cf027e125a0cfc0890f3e01d2084c9f514120b4c503407580ea070c04480e70d221a7c0638053004e12cc21f819e818f151c0444075a92a070c34881090d3602240738027018e014c0c7843f00e9031e0c883cf0df205fc04780c68387525431f81c30c3a023c095420da20a448484d906310ee3d120e1c089038610fc2a341c38112039c013818f00eb01d414c419f8222005c0378529011a12ccb2b4089811204140cf861d0385067eb1c8089811218740cf81c3a92a023c1374089833e525434d86910d3e0834058806f01124b5400881c3016201548f08171255e01fc07f820b017641641219110833f067c348820f861e03b20cfc251033d083634d949504dd08169df8331080e3a1a101d10d20523d1c01ac491006907ee34d861c816307ec05842018d06455a0fdc1fb06120a3487c41fba20a0c0c89040b1a21a44e417e912a805f02c401740bf817e00ba08fc11f005d006e00d802e83e31bec01741e7841a00ba043c087005d0796150802e83c3192c01741dd849a00ba0ecc58d005d070e154802e81eb03d401741b5840a00ba0c3c187005d06c62a9802e835f084401741a9913600ba0d3c4c7005d067e33c802e833b18e4017419989ae00ba0cac56f005d06362af802e8317188401741898bf200ba0c2c797005d060e3c6802e82fb138c017417b8dde00ba0bbc773005d05d646a802e82db145c017416bacba00ba0adc59f005d052e308802e82932dcc0174137a56200ba097d38b005d04b63b2802e824f20c4017411ba34600ba08cd2df005d045e8f7802e82274754017410d8a7e00ba084c73b005d04163a0802e81fb1cfc01740f98b4600ba076c59d005d03ae2cd802e81cf166401740e58b0a00ba071c583005d037e858829d2291035e191915681a300bc24080b1005e160c46a91d5095e01e49ea40cfa51200ba063d1171dd20ca48a340c5a54e09843d040c380f204aa060d4bd005d02e69e2802e8167168401740a7a82600ba040c1c3005d01de059807e80c7479c0174037802e0442017c077001e1d34007802f032e018c1b588cf001e00bc05380370102478400b88e70182030c3a385970171030e8f0801729fa408c21d8479008204040678f0102f23d6a060c063014e478447388cf06d644d412880b98e8e414a03cc017008601e205bc045026e09d4947811d0236)))) (q (q (ReplayFast.packedGroup 6 0x8437c80070262438a00bc6f902623dda008c5fb00ce073a003d3630371000e00380350c3a005c00181050d36151c008945b01d2025c0dc808d008200f40154017802e00d430e801100761a54055403baa36005e0138007006a187400b860100964e8425b85db0d4e039c1514035800e00ec00180e7004e01342a38011006a00fc03c4035800e000c07380270a8e00d401fc4b3009500d60a6800704f601340088035007e13da01dc007009a1f2c0088007009a015404b809c8023004401d80068057005c2568042804710240ff802a800703e402484712292012423380890092005c001846d021a11c404281a9021e070c0898023023644647998fa7092205840bc8b3515924394272804f22d60fdc16d404f8242048c4254003809e012423684710006014408091490352044c02d8065002e44648588f3304be05340ab91671f4e43940ed805905b6521c819405b802e1aac06f830d00b6124488c405b9e42123c79c40598bce45da028c04908ce03c2027c04908ce11c48994049832a151a01bc049002e001c0278051096e00dc35493a30d4d00de01b804f00de000c30e814d25c23e9a028c037009e01bc9ad8106809f00dc00180a7009e053411c8f8a809f013c01b8003029a03c4034805905fa3e5c01f805080b34b847c14051814e3e5cae3808c809f00dc0b593828093023c01bc003006e3b6c77580510c0201240274051806e3baca3880371dd605ac76d861d00a23b448048ec5003a123c02c84b70d2e044403f4059806e3bac0b58edb0c3a4024762801d091e1a9c00b807e80a310b4027d009013d012630186010bfe000474d8ed101620c1c27a8152806f0554001cfd102d603e402480031cea0ca47ec90091f8d000e024804f00de00dc7e38fd900b2067c9b48fbf1f72000c9ad8ef6800717642488209099e200c8e987710206000c09492e11e9d013e02892f31fb1012602484711fb1012602484651fb1012673a80491f9604ac02c805b1f7e005c02784bf0d2e026a02dc12b1cea3f2c02d8fc70536097c7ee93311fbd013e02c805b1ea63ef42fd804e80b319ec03a8fbf002e01dc02c8fdd01f201247e3848f00fd016600b807700c203ac2b081f70c9e20fc25c822d044e3d4c23084691dee3ee47de8fc700b239d2030c5db002e01dc024846508e20cac7e387c71cea1b647de864d045a089c77b80611f7101d633d86830d023f749978fde809311ac7ec4047814e005406b87450c3a0bb4974819d025601d40a091fa808b27dc0548a7480671b7c358801f02a2446a017c125033100b6143806c80430c6c1e4836a80170fbc05940018002002c071802108be03b2010c0270002120407180ed04c6151a005c00101c647b4005806f007a023423380ec8017002c01680d90042005c16880fb277e079407a8407008e01140a681551cb50086005802d01b2593c08f80e323da05ac010822d2631002e071811f000218042ed93a101d900063d08001023e4cc403d40018f424a9c0b5802d019e03dc0058001292e52cc01780c529224c6cb27402fa54e033c07b816b00021e84348800b005a120421d8021270e079c10f9263052100869df840711c900060b587a1019e002c95380f7005a120407184890fe6000400b802f034e03ec06a81e503ce03d436c843501824efc35b80b5080e17dc818400b8d2a0602000d2a7019e03dc3d0816b005a002c00080fb2c9e031498d400b81c61fcc02492a7019e03dc016800b26c20084019926b2c9d00863d0816b01ea033c07187f30092002c0d786b703364a9c043809501ee00b4240931b00424e1c0f3821d05220f9403e836a804310d406093bf040a101c81784f50136011c082802106d5002e95380cf01ee1e840b5802d01c6106c00585472c9e10d4175931b014203449df40f781c64d9c10387f280f74a9c07191ed26ce04aa019c02d01c61fcc08f936708d610ea016c10b005a183c8fa8ff9297500b6085802d113a00b4085860f023e176c9d080ce805b00b408a803301c6042c03d80f723da00f441a80ce81ef118c3f0402d821600b406c403381ee539c01981ef1d41045608591f500f6409c12d933681ef03dc805410ba54e076c3d040f79d5e07b484240f3ac72298a078c1a90975036608f9493022d011608e82dd24ce011408b40d7836a00fc46094c9031d03562a38006808708dc07b804281a3101c73f40c78afa15dc55340c3a67a04d2060c1e31d9502f60b591a10f4102c689b915506223bca050c31103c502760ab80d480f33f3c03c8fc2811306a4a4e405180a23f2a03cc2fd1f9101d607280270316046c02484a1013a4d82026c04d028e151a029caa70252281a026c0750fe202c4285805300f201d405080e70162142c0138079011201d43f88427001e141c060801d009a0dac9b1812f07de08dc0c3866e809b013405e40c1893e525205ec6d324b20752026c04d084e518417b888d084202f40dc8eaf02be3dc205ec3c907561ad2058c07900ea242c050c42527aa030204ec5b30f1101e603c8074811301d43f894b300f301249b085b3203601e4937407580ea022400b92bb007a15c204bc09d06d500d601a8f8e8113484403a4079804e03d203ac79f0255015605e8e7280a7452489983111dd5012e00b8111021e01bc9ad4043821603ca01dc0d10a8d00a60e981611cd9) (ReplayFast.packedGroup 6 0x941238f3900120a52012c00300420004069864f0cde015c79c402380060084003816d0db6062407e80010136008c035866f0c9e034c0be8025149e015c13e82ab1e150096001800101a601fc9fd8f3910c60094052875b0696500c4ff40238042000c003817d075a03f409c865502da181436d8189000201fc04d80450696006c01181d706d201dc30e833d083e009c31a8aa7149e288405d81cb20b5009e0108003006a026a011c0210006000400383ad01fa04e40b68605079601fc0a4801b031a0da43c8803f023253740e88eed057a086401880228023000c0294007800600145438003000a001c0088a7d0a46009a008c003000a082c53e40078042000c00282af0136000403f800713f2172443287fb10c6202c0088a7d000a0d940054011800600140c6819b008e29f2003c0210006000403f8005055e15f404d863501ca001c53e83650e36218c432880b0ff6002c0ba819b2c2a469c0178a5480170084001800100fe15f404d863500ee00e2003c51d01d900160108003000201fc04d80050052002c00389130076218c1ba83bd0f7a2aa453b819705b228240d88a6480170084001809b05160a24036804b0082065c014800500160042025c0210006026c1418005013100a60108003013600a4144806d05060a2c0cb804b017e27ca025c003010227ba020c003143100a6010800300020d7404d83d900fe001c31a839d122600ec4318865076e0eec405875d065a000c0138003000201fc0638003000200a488d82730db605740b88a3d032603941d980bf29c500a600180288023000c53b81e114110016010800307b200440cd809b0082000403f80c7000e15ec0368197000a14dc1ae831c800b000c4ff8005004202fc3a2815a80830084001800100fe026c31a80068023008400183b90136004414180070077000c010800106ba026c1aa807e8023000c010800107720d7404d807f00220d54003401180060084000809b00fe00442ab855b0076059a008c0030042026c000804b051201b409e86e30a5a0d7403f80110d021c34426884f032e203c3fb918112260102025c0030042026c1458001027a1b8c29683b906ba01fc31986310e1a21343df880f05c60a4c06e81a5056e17ec11e81cc802304f4371852d06ba00440f482928083010424d854d0a9d010600180a300c6281a008c0030042026c14580030042000409e86e30a5a026c03f801101ba00ee40891811226001a008c00300421b8c296835d0136004401ac3db0d0900460018021000201fc04d801104ad00a68f08a46804f06340cd40078006003c003400b80060f3c0c8945b02760b5c0cd4007832e281a000c001019d00160018021000d0006001800107b2003c07f8021090200041ec80e3000a009c2a3850725d21d1401b40058006003c086819b0002001409d813d26a2050a002c003001e04340cd84810002038c002819705ae282438a83d7086e0382002c00323c2003c000841d022e047c05180c90c5a017c010800301360d740cb860713e50006001800500160004509400b8096033c001803b033614b401a86df0b1e038c014833706c2002c92c86d30e1621348bf8727002a0084001809b026a222c7c986811ed100a60108003009a038c059803b033600d436f802907da013c15580510082015423280c480ab0f140248137016e049a020c02100060aac07180b307da0ae4020840f00aa4d4c12a8e390a9101568b4814529e50146010800305560f1435e925905ea0ae4a7982f3028a0954170404f87da3ca4809804f00920ae402886bd0e9e0bca028c0030a5a1b7c03987090786213c5278a4713e61dec06d404f800601040009259141e0a5c506402980060f14747892324b21b4c02481ab026a11c40b48028809b151c01dc0cf021a009c02681dd0006043401d808f00920eac15c83610b1208cc05740498006222c024404d821a00ec02640498006496436981351f4500d6a2d8003157a000c0cd8aa9008e282409b8f29024a0ce4036400580060014024804b002a2af450480350336011c5544035806a1f2a025c0fd02d501260018049000a2a1c1eb871501c607ca024c1d90042000c443809b067a29f41b282af0af20e5431789f90c6e032c515403583b2009c07184810a0e033a002c00500061f2c09d936300e200541e4872501c6000424080cf0a3a00d401381750df205fc8fb82c50492362201ac5070e6500160018a670092009c07180350336120406780f504c6141405e86e1000900d60248027063e00d41f140498006038c0ba819b2b6e29f2023c3a90381010e010817a80830084290403f8042558a01ec021269100ee010861c806b134c07a403381720bec096402b878a071c1fa83af02690096001805c80434784001800f004206140d68183020a02441e48415063203e419b84ef096205dca2d81350a8e066c015802500d606ec03f9259111604242ea8a20805711c49808fa705b60972010c00302ee003c0158003001e05dc2c98197004227ba015c9f9150e0abc1d48a7d025200cc36280cd0336516c533402186a2281c1f489fe802f000c5438a410b1629f2003c10d008d000eb1c802b0ac2003c00180930c7e0cec07794ad03e2094425d813f00421be40038467002e04c40b190dc8057003c00180ed02ea024c31f833b01de58e4a56825108e2)) (q (ReplayFast.packedGroup 4 0x5c022801101360f941f7803d144216dc710909f1f32293c01681fd0185005e07c800300020014005800d00120f14086819b0296001c36992590dbe45e400b8137024e0ebca05803300560c5c11481b2802f000c0b2400d8006002c086819b0a3a000400280070e4a1f2c00a813b008a0b14adb808b154d002e010800300020014003809b003a000c005819b0a8e0004002831f000e01fcadb80bb001e01140048049111604d417f400b80420004005800d0c3a0084001800100ee01fc04d91410c6a19bc55380170159002e0058005006e143400a80210c3a000c0038005000245b402486e100470024022400b8042002c19e861d22b5002e0108003000e0014000809b001600765538083003700544ff400b80060084000800d00fe082c05d800b0cde14bc00bc0010316402420f80488017000c000807f0176082c00e9383221d00160108003000a29f400d801703360004003872500fe026c0b782af0c6a1b1438d886310ca202c3fd80430015006e0018005000201fc2bb8a7c802f000c00280070e4a29f4adb8a6726a2478409d8016800f000c00d8abd0006006c0008023141202a40034023802a001a00dc00702da008c01283ad0f960c8400d40258042000c000800702da008c379819b0a5a1b6c0c480fd013601ac337864f01a6) (q (ReplayFast.packedGroup 3 0x2429b8aa680130084001800500160004003807f0136031c00686350106003c4ff86c50e36218c3ad8271008a0024369888b003a007c086819a801b001400a8003000a2a9c00080070022003400986bd0da60334011400d8006001450380010022002c003810d001a066c004925901e60e840d140138042000c0028017000200445538007003a0eac0048013008a0d2c37095b721ba00647cf819b07de04cc17390a514421f2c1e3884910a6150200ec00324b20ad2009c003000a2a9c0058001000e1c9400480450df2187c1a5801d0026120c3e581410a224d1c01e8476803b00840018005000e1c9400080090c3e) (ReplayFast.packedGroup 0 0x42000c00380050002026c0058083001214dc00d400b8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33147 : (runProg 6 (evenMask 217) (s33147,get4 s33147 0) p33147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [51, 53] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h52 h60 h64 h76 h79 h80 h84 h103 h104 h106 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s33147 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,Z7508,(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),(R Z4762 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5502,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6568 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z3986 u8 8) u84 84),(R Z7635 u104 104),(R Z164 u8 8)⟩,⟨Z1208,(R Z4854 u8 8),Z1208,Z1208⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5653,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2850,Z6801,Z2850,Z2850⟩⟩,⟨⟨Z380,(R Z4254 u84 84),(R Z7740 u64 64),Z380⟩,⟨Z1369,Z5117,Z1369,Z1369⟩,⟨Z2215,(R Z5784 u126 126),Z2215,Z2215⟩,⟨(R u60 Z3055 60),Z6960,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4491,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5350 u84 84) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),(R Z6212 u52 52),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3454,Z7255,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R Z7542 u104 104),(R u65 Z29 65)⟩,⟨Z1131,(R (R (R Z4797 u8 8) u84 84) u126 126),Z1131,Z1131⟩,⟨Z1757,Z5538,Z1757,Z1757⟩,⟨(R u49 Z2682 49),(R Z6632 u52 52),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4012 u8 8),Z7668,(R Z244 u77 77)⟩,⟨Z1242,(R (R Z4883 u8 8) u106 106),Z1242,Z1242⟩,⟨Z1957,Z5679,Z1957,Z1957⟩,⟨Z2884,(R Z6823 u52 52),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4306 u84 84) u126 126),(R (R Z7770 u52 52) u104 104),(R u65 Z447 65)⟩,⟨Z1396,Z5142,Z1396,Z1396⟩,⟨Z2244,(R Z5838 u106 106),Z2244,Z2244⟩,⟨(R Z3182 u64 64),(R Z7000 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4550,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),(R Z5381 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R Z6372 u104 104),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,⟨Z3515,(R Z7278 u52 52),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R Z7572 u52 52),(R u65 Z64 65)⟩,⟨Z1154,(R Z4815 u8 8),Z1154,Z1154⟩,⟨(R u103 Z1809 103),Z5577,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2764,Z6684,Z2764,Z2764⟩⟩,⟨⟨Z288,(R (R Z4044 u8 8) u126 126),(R Z7691 u52 52),Z288⟩,⟨(R u93 Z1293 93),(R Z5075 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2029 103) u111 111),Z5719,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2952,Z6843,Z2952,Z2952⟩⟩,⟨⟨(R u79 Z551 79),Z4351,(R (R Z7803 u52 52) u104 104),(R u79 Z551 79)⟩,⟨Z1418,(R Z5172 u106 106),Z1418,Z1418⟩,⟨(R (R Z2289 u106 106) u124 124),Z5984,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3310,(R Z7117 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R Z931 u84 84),(R Z4614 u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1566 29),Z5425,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),Z6432,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3575,Z7351,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R Z7605 u104 104),(R u1 Z101 1)⟩,⟨Z1184,(R Z4834 u8 8),Z1184,Z1184⟩,⟨Z1847,Z5612,Z1847,Z1847⟩,⟨(R u103 Z2816 103),Z6754,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),Z4155,(R Z7718 u52 52),(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨Z1341,(R Z5095 u106 106),Z1341,Z1341⟩,⟨Z2151,Z5746,Z2151,Z2151⟩,⟨(R u60 Z3006 60),Z6866,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4420,(R Z7833 u52 52),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1440,(R Z5318 u84 84),Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6064,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,Z7220,Z3339,Z3339⟩⟩,⟨⟨Z991,(R Z4703 u126 126),Z991,Z991⟩,⟨(R Z1628 u64 64),(R Z5462 u126 126),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2552 113),Z6500,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3639,Z7489,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R Z7514 u104 104),(R u1 Z13 1)⟩,⟨Z1107,(R Z4767 u8 8),Z1107,Z1107⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5517,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),Z6584,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z189 u76 76),(R Z3994 u8 8),Z7639,(R Z189 u76 76)⟩,⟨Z1216,(R Z4859 u8 8),Z1216,Z1216⟩,⟨Z1924,Z5659,Z1924,Z1924⟩,⟨(R Z2864 u64 64),(R Z6805 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4270 u84 84),(R Z7745 u104 104),(R Z400 u80 80)⟩,⟨Z1381,Z5127,Z1381,Z1381⟩,⟨Z2223,(R Z5797 u106 106),Z2223,Z2223⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),Z6975,(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨(R Z722 u77 77),Z4519,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1490 93),(R Z5357 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6228,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3488,Z7263,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R Z7546 u52 52),(R u65 Z34 65)⟩,⟨Z1135,(R Z4801 u8 8),Z1135,Z1135⟩,⟨(R Z1762 u106 106),(R Z5544 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2720 113),Z6640,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4022 u8 8) u106 106),(R Z7673 u52 52),(R Z271 u8 8)⟩,⟨(R Z1249 u84 84),(R (R Z4888 u8 8) u106 106),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z1971 u104 104),Z5698,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2891 u104 104),Z6830,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u12 Z472 12),Z4318,(R (R Z7775 u64 64) u104 104),(R u12 Z472 12)⟩,⟨Z1403,Z5147,Z1403,Z1403⟩,⟨(R u12 Z2249 12),(R Z5849 u106 106),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3233 u64 64),(R Z7012 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4563 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1510 29),(R Z5386 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2495 49),Z6388,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3533,Z7284,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,Z7578,(R u65 Z68 65)⟩,⟨Z1167,(R Z4820 u8 8),Z1167,Z1167⟩,⟨Z1820,Z5587,Z1820,Z1820⟩,⟨(R Z2781 u126 126),Z6704,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z292,(R Z4126 u84 84),(R Z7696 u64 64),Z292⟩,⟨Z1309,(R Z5079 u84 84),Z1309,Z1309⟩,⟨Z2047,Z5724,Z2047,Z2047⟩,⟨(R u60 Z2962 60),Z6849,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z558,(R Z4363 u126 126),(R (R (R Z7807 u52 52) u64 64) u104 104),Z558⟩,⟨(R u60 Z1422 60),Z5178,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5996,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3314 u126 126),(R Z7161 u52 52),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z936,(R Z4651 u106 106),Z936,Z936⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5436 u106 106),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2519 113),(R Z6448 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3591,(R Z7364 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,Z7615,(R u65 Z115 65)⟩,⟨Z1193,(R Z4839 u8 8),Z1193,Z1193⟩,⟨Z1854,Z5620,Z1854,Z1854⟩,⟨(R u103 Z2821 103),(R Z6758 u52 52),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u79 Z331 79),Z4166,Z7725,(R u79 Z331 79)⟩,⟨Z1348,(R Z5100 u126 126),Z1348,Z1348⟩,⟨Z2158,(R Z5754 u106 106),Z2158,Z2158⟩,⟨Z3019,(R Z6872 u52 52),Z3019,Z3019⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R Z4443 u106 106),(R Z7840 u52 52),(R u16 (R u12 Z582 12) 16)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5328 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2325 109),(R Z6080 u52 52),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3353,Z7235,Z3353,Z3353⟩⟩,⟨⟨Z997,(R Z4716 u126 126),Z997,Z997⟩,⟨Z1643,Z5468,Z1643,Z1643⟩,⟨(R u113 Z2556 113),Z6516,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3645,(R Z7495 u52 52),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R Z7521 u64 64),(R u65 Z21 65)⟩,⟨Z1116,(R (R Z4787 u8 8) u84 84),Z1116,Z1116⟩,⟨Z1730,Z5526,Z1730,Z1730⟩,⟨Z2660,(R Z6600 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z3999 u8 8),Z7645,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1227 u8 8),(R (R Z4866 u8 8) u126 126),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z1937,Z5666,Z1937,Z1937⟩,⟨Z2868,(R Z6810 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z4278 u84 84),Z7750,(R (R Z404 u80 80) u104 104)⟩,⟨Z1385,Z5132,Z1385,Z1385⟩,⟨Z2235,Z5802,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6981 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4533,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1497 93),(R Z5368 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R Z6272 u52 52),Z2435,Z2435⟩,⟨Z3496,(R Z7267 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,(R Z7555 u52 52),(R u1 Z38 1)⟩,⟨Z1140,(R (R Z4806 u8 8) u106 106),Z1140,Z1140⟩,⟨(R Z1787 u39 39),(R Z5552 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2737,(R Z6653 u52 52),Z2737,Z2737⟩⟩,⟨⟨Z277,(R Z4030 u8 8),(R (R Z7677 u52 52) u64 64),Z277⟩,⟨(R Z1253 u84 84),(R Z4893 u8 8),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R Z1976 u104 104),Z5708,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2921 113),Z6834,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4328,(R Z7785 u52 52),(R Z506 u76 76)⟩,⟨Z1408,(R Z5155 u126 126),Z1408,Z1408⟩,⟨(R u12 Z2255 12),(R Z5864 u126 126),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3242,(R Z7022 u52 52),Z3242,Z3242⟩⟩,⟨⟨Z896,(R Z4583 u126 126),Z896,Z896⟩,⟨(R u93 Z1531 93),(R (R Z5399 u84 84) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z6404,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3539,(R Z7292 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z87,Z3860,Z7586,Z87⟩,⟨Z1172,(R Z4825 u8 8),Z1172,Z1172⟩,⟨Z1827,Z5598,Z1827,Z1827⟩,⟨(R Z2785 u126 126),(R Z6723 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z296,Z4135,(R Z7709 u104 104),Z296⟩,⟨Z1322,(R (R Z5086 u84 84) u126 126),Z1322,Z1322⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5736 u106 106) u126 126),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6855 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u12 Z568 12),Z4374,(R (R Z7811 u64 64) u104 104),(R u12 Z568 12)⟩,⟨(R u60 Z1426 60),(R Z5185 u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2299 45),(R Z6008 u52 52),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3318,Z7203,Z3318,Z3318⟩⟩,⟨⟨Z960,(R (R Z4667 u106 106) u126 126),Z960,Z960⟩,⟨(R u93 Z1592 93),Z5444,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),(R Z6464 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3615,(R (R Z7376 u64 64) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R Z7619 u52 52),(R u65 Z125 65)⟩,⟨Z1198,(R Z4844 u8 8),Z1198,Z1198⟩,⟨Z1864,(R Z5634 u106 106),Z1864,Z1864⟩,⟨(R u103 Z2829 103),Z6770,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z336 103),Z4174,(R Z7731 u64 64),(R u103 Z336 103)⟩,⟨Z1354,Z5105,Z1354,Z1354⟩,⟨Z2197,(R Z5768 u106 106),Z2197,Z2197⟩,⟨Z3043,(R Z6880 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4451,(R Z7845 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1469 29),(R Z5335 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),(R Z6100 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3373,(R Z7242 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z1006,(R Z4753 u8 8),Z1006,Z1006⟩,⟨(R Z1653 u80 80),Z5476,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2586 49),Z6533,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3658,(R Z7500 u64 64),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7533 u52 52),(R u65 Z25 65)⟩,⟨Z1124,(R (R (R Z4792 u8 8) u84 84) u106 106),Z1124,Z1124⟩,⟨Z1737,Z5533,Z1737,Z1737⟩,⟨(R Z2677 u84 84),(R Z6616 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4007 u8 8),(R Z7660 u104 104),(R u65 Z227 65)⟩,⟨Z1235,(R Z4871 u8 8),Z1235,Z1235⟩,⟨Z1946,Z5671,Z1946,Z1946⟩,⟨Z2875,Z6815,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z434 65),(R Z4290 u84 84),(R (R Z7758 u52 52) u64 64),(R u65 Z434 65)⟩,⟨Z1391,Z5137,Z1391,Z1391⟩,⟨(R Z2240 u111 111),(R Z5809 u126 126),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6990,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4539,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u29 Z1502 29),(R (R Z5375 u84 84) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2473,Z6352,Z2473,Z2473⟩,⟨Z3505,(R Z7272 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R Z7563 u64 64),(R u1 Z44 1)⟩,⟨Z1145,(R (R Z4811 u8 8) u126 126),Z1145,Z1145⟩,⟨(R u103 Z1796 103),(R Z5557 u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2750,(R Z6668 u52 52),Z2750,Z2750⟩⟩,⟨⟨Z284,(R Z4035 u8 8),(R Z7686 u64 64),Z284⟩,⟨(R u93 Z1281 93),(R (R Z4899 u8 8) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z5713,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u113 Z2934 113),Z6839,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4343 u106 106),(R (R Z7797 u52 52) u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1414,Z5160,Z1414,Z1414⟩,⟨(R u60 Z2259 60),Z5956,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3263 u111 111),(R Z7030 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z908,Z4599,Z908,Z908⟩,⟨(R u29 Z1554 29),(R (R Z5410 u84 84) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z6416,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3547,(R Z7319 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,Z7590,(R u1 Z91 1)⟩,⟨Z1179,(R Z4829 u8 8),Z1179,Z1179⟩,⟨Z1836,Z5604,Z1836,Z1836⟩,⟨Z2802,(R Z6747 u64 64),Z2802,Z2802⟩⟩,⟨⟨Z300,Z4145,Z7713,Z300⟩,⟨Z1330,Z5090,Z1330,Z1330⟩,⟨(R u109 Z2122 109),(R Z5741 u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6860 u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4402,(R Z7821 u52 52),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u12 Z1430 12),(R Z5314 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2305 45),Z6036,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3328,(R Z7214 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z985 u84 84),(R Z4687 u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1606,Z5455,Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6480,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3620,(R (R Z7387 u52 52) u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3978 u8 8),(R Z7626 u64 64),(R u65 Z129 65)⟩,⟨Z1202,(R Z4849 u8 8),Z1202,Z1202⟩,⟨(R Z1869 u104 104),(R Z5645 u126 126),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2835,Z6795,Z2835,Z2835⟩⟩,⟨⟨(R u79 Z343 79),(R Z4184 u126 126),(R Z7735 u52 52),(R u79 Z343 79)⟩,⟨Z1358,Z5110,Z1358,Z1358⟩,⟨Z2211,Z5774,Z2211,Z2211⟩,⟨(R Z3048 u124 124),Z6947,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4463 u126 126),(R Z7852 u64 64),(R u16 Z682 16)⟩,⟨(R u29 Z1475 29),(R Z5342 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2335 45),Z6184,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3385,Z7248,Z3385,Z3385⟩⟩,⟨⟨Z1042,(R Z4757 u8 8),Z1042,Z1042⟩,⟨(R Z1658 u80 80),(R Z5489 u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2590 49),(R Z6548 u52 52),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3674,(R Z7504 u104 104),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,Z7509,(R u1 Z4 1)⟩,⟨Z1091,(R Z4763 u8 8),Z1091,Z1091⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5510,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6572 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z174,(R Z3990 u8 8),Z7636,Z174⟩,⟨Z1210,(R Z4855 u8 8),Z1210,Z1210⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5654,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2856,Z6802,Z2856,Z2856⟩⟩,⟨⟨Z382,(R Z4258 u84 84),(R Z7741 u104 104),Z382⟩,⟨Z1370,Z5118,Z1370,Z1370⟩,⟨Z2217,Z5785,Z2217,Z2217⟩,⟨(R u60 Z3056 60),(R Z6970 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4495,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1486 93),(R Z5352 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),Z6216,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3456,(R Z7256 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R Z7543 u104 104),(R u65 Z30 65)⟩,⟨Z1132,(R (R Z4798 u8 8) u84 84),Z1132,Z1132⟩,⟨(R Z1759 u106 106),(R Z5540 u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2708 113),Z6633,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,(R Z4014 u8 8),Z7670,Z247⟩,⟨Z1243,(R (R Z4884 u8 8) u106 106),Z1243,Z1243⟩,⟨Z1967,(R Z5688 u106 106),Z1967,Z1967⟩,⟨(R Z2887 u104 104),Z6826,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4308 u84 84) u126 126),(R Z7771 u104 104),(R Z455 u77 77)⟩,⟨Z1400,Z5143,Z1400,Z1400⟩,⟨(R u60 Z2245 60),(R Z5843 u106 106),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3183,(R Z7009 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4551,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),(R (R Z5383 u84 84) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6376,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,⟨Z3527,(R Z7280 u52 52),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,Z7573,(R u65 Z65 65)⟩,⟨Z1155,(R Z4816 u8 8),Z1155,Z1155⟩,⟨Z1815,(R Z5579 u126 126),Z1815,Z1815⟩,⟨Z2772,(R Z6688 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z289,(R Z4046 u8 8),Z7692,Z289⟩,⟨(R u93 Z1299 93),(R Z5076 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,Z5720,Z2041,Z2041⟩,⟨Z2953,Z6845,Z2953,Z2953⟩⟩,⟨⟨(R u79 Z555 79),Z4354,(R (R Z7804 u52 52) u104 104),(R u79 Z555 79)⟩,⟨(R u12 Z1419 12),(R Z5173 u106 106),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5989,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7130,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4615 u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1568 29),Z5426,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),Z6436,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3577,(R Z7356 u52 52),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R (R Z7606 u52 52) u104 104),(R u1 Z102 1)⟩,⟨Z1186,(R (R Z4836 u8 8) u126 126),Z1186,Z1186⟩,⟨Z1848,(R Z5615 u126 126),Z1848,Z1848⟩,⟨Z2817,Z6755,Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R Z4162 u106 106),(R Z7721 u52 52),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨Z1344,Z5096,Z1344,Z1344⟩,⟨Z2152,(R Z5748 u126 126),Z2152,Z2152⟩,⟨(R u60 Z3009 60),(R Z6868 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4427,(R Z7835 u52 52),(R u16 (R u12 Z578 12) 16)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5322 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2316 109),Z6068,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3341,(R Z7226 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z992,Z4707,Z992,Z992⟩,⟨Z1637,Z5463,Z1637,Z1637⟩,⟨(R u113 Z2553 113),(R Z6504 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3641,Z7490,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R Z7516 u52 52),(R u1 Z18 1)⟩,⟨Z1108,(R (R Z4784 u8 8) u84 84),Z1108,Z1108⟩,⟨Z1712,Z5521,Z1712,Z1712⟩,⟨(R u113 Z2615 113),Z6588,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z190 u84 84),(R Z3995 u8 8),Z7640,(R Z190 u84 84)⟩,⟨Z1219,(R (R Z4861 u8 8) u106 106),Z1219,Z1219⟩,⟨Z1925,(R Z5661 u126 126),Z1925,Z1925⟩,⟨(R (R Z2865 u52 52) u64 64),Z6807,(R (R Z2865 u52 52) u64 64),(R (R Z2865 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4274 u84 84),(R (R Z7747 u64 64) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1382,Z5128,Z1382,Z1382⟩,⟨Z2224,(R Z5798 u106 106),Z2224,Z2224⟩,⟨(R (R u60 Z3075 60) u64 64),Z6977,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u79 Z767 79),(R Z4526 u106 106),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1492 93),(R Z5358 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),(R Z6232 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3489,(R Z7264 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7549,Z35⟩,⟨Z1136,(R Z4802 u8 8),Z1136,Z1136⟩,⟨(R Z1763 u106 106),Z5546,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2726 113),Z6644,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4023 u8 8) u106 106),(R Z7674 u52 52),(R Z273 u8 8)⟩,⟨(R Z1250 u84 84),(R Z4889 u8 8),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R Z1972 u104 104),(R Z5700 u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2892 u104 104),(R Z6831 u104 104),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u12 Z475 12),Z4322,(R Z7776 u52 52),(R u12 Z475 12)⟩,⟨Z1404,(R Z5150 u106 106),Z1404,Z1404⟩,⟨(R u60 Z2250 60),Z5853,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3234 u64 64),(R Z7016 u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4566,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),(R (R Z5388 u84 84) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),Z6392,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3534,Z7285,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7582 u52 52),(R u65 Z69 65)⟩,⟨Z1169,(R Z4821 u8 8),Z1169,Z1169⟩,⟨Z1822,(R Z5591 u106 106),Z1822,Z1822⟩,⟨(R Z2782 u126 126),(R Z6708 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z293,Z4130,Z7702,Z293⟩,⟨Z1311,(R (R Z5081 u84 84) u106 106),Z1311,Z1311⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5732 u106 106),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2964,(R Z6850 u52 52),Z2964,Z2964⟩⟩,⟨⟨(R Z562 u76 76),(R Z4364 u126 126),(R Z7808 u104 104),(R Z562 u76 76)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5181 u126 126),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6000 u104 104),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R Z3315 u124 124),Z7165,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z941,(R Z4655 u106 106),Z941,Z941⟩,⟨(R u93 Z1583 93),Z5438,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2521 113),Z6452,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3596,(R Z7369 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,Z7616,(R u65 Z116 65)⟩,⟨Z1195,(R Z4840 u8 8),Z1195,Z1195⟩,⟨Z1858,(R Z5623 u126 126),Z1858,Z1858⟩,⟨Z2822,Z6759,Z2822,Z2822⟩⟩,⟨⟨(R u103 Z333 103),Z4167,(R Z7726 u64 64),(R u103 Z333 103)⟩,⟨Z1349,Z5101,Z1349,Z1349⟩,⟨Z2159,Z5756,Z2159,Z2159⟩,⟨Z3037,(R (R Z6873 u52 52) u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4446,(R (R Z7841 u52 52) u64 64),(R u16 (R u12 Z583 12) 16)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5330 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6084,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3357,Z7236,Z3357,Z3357⟩⟩,⟨⟨Z1000,Z4719,Z1000,Z1000⟩,⟨Z1645,(R Z5471 u126 126),Z1645,Z1645⟩,⟨(R u113 Z2557 113),Z6520,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3649,Z7496,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R Z7523 u104 104),(R u65 Z22 65)⟩,⟨Z1117,(R (R Z4788 u8 8) u84 84),Z1117,Z1117⟩,⟨Z1733,Z5527,Z1733,Z1733⟩,⟨Z2666,(R Z6604 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z195 1),(R Z4002 u8 8),(R Z7646 u52 52),(R u1 Z195 1)⟩,⟨Z1229,(R Z4867 u8 8),Z1229,Z1229⟩,⟨Z1940,Z5667,Z1940,Z1940⟩,⟨Z2870,Z6811,Z2870,Z2870⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4280 u84 84),Z7751,(R (R Z405 u80 80) u104 104)⟩,⟨Z1388,Z5133,Z1388,Z1388⟩,⟨(R Z2236 u111 111),(R Z5805 u126 126),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6982,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4534,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5371 u84 84) u126 126),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u16 Z2444 16),Z6276,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3498,(R Z7269 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R (R Z7556 u52 52) u64 64),(R u1 Z39 1)⟩,⟨Z1142,(R Z4807 u8 8),Z1142,Z1142⟩,⟨(R Z1788 u39 39),Z5553,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2746,(R Z6656 u52 52),Z2746,Z2746⟩⟩,⟨⟨Z281,(R Z4031 u8 8),Z7680,Z281⟩,⟨Z1254,(R Z4894 u8 8),Z1254,Z1254⟩,⟨(R u103 Z2016 103),(R Z5710 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2927 113),Z6836,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4334,(R (R Z7786 u52 52) u64 64),(R (R Z507 u76 76) u106 106)⟩,⟨Z1409,Z5156,Z1409,Z1409⟩,⟨(R u60 Z2256 60),Z5865,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3246,(R (R Z7026 u52 52) u64 64),Z3246,Z3246⟩⟩,⟨⟨Z904,Z4587,Z904,Z904⟩,⟨(R u93 Z1532 93),(R (R (R Z5401 u84 84) u106 106) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),Z6405,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3540,Z7308,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R Z7587 u64 64),Z88⟩,⟨Z1173,(R Z4826 u8 8),Z1173,Z1173⟩,⟨Z1829,Z5599,Z1829,Z1829⟩,⟨(R Z2786 u126 126),Z6724,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z297,Z4136,(R Z7710 u104 104),Z297⟩,⟨Z1323,(R Z5087 u84 84),Z1323,Z1323⟩,⟨Z2083,(R Z5737 u106 106),Z2083,Z2083⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z6856 u104 104),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u12 Z569 12),Z4378,(R (R Z7816 u64 64) u104 104),(R u12 Z569 12)⟩,⟨(R u12 Z1427 12),Z5186,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2301 45),Z6012,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3321,(R Z7207 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z962,(R Z4671 u106 106),Z962,Z962⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5445,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2529 49),Z6468,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3616,(R Z7377 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R Z7621 u52 52),(R u65 Z126 65)⟩,⟨Z1199,(R Z4845 u8 8),Z1199,Z1199⟩,⟨(R Z1865 u104 104),(R Z5637 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u103 Z2830 103),(R Z6773 u52 52),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u79 Z340 79),Z4175,(R Z7732 u64 64),(R u79 Z340 79)⟩,⟨Z1355,Z5106,Z1355,Z1355⟩,⟨Z2198,(R Z5769 u106 106),Z2198,Z2198⟩,⟨Z3044,(R Z6883 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4454,Z7846,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1471 29),(R (R Z5338 u84 84) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),(R Z6140 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3375,Z7243,Z3375,Z3375⟩⟩,⟨⟨Z1010,(R Z4754 u8 8),Z1010,Z1010⟩,⟨(R Z1655 u80 80),Z5477,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2587 49),Z6536,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3660,Z7501,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R Z7539 u104 104),(R u65 Z26 65)⟩,⟨Z1125,(R (R Z4793 u8 8) u84 84),Z1125,Z1125⟩,⟨Z1750,(R Z5535 u106 106),Z1750,Z1750⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6620 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4008 u8 8),(R (R Z7661 u52 52) u104 104),(R u65 Z232 65)⟩,⟨Z1236,(R Z4872 u8 8),Z1236,Z1236⟩,⟨Z1948,Z5674,Z1948,Z1948⟩,⟨Z2877,(R Z6817 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z440 65),(R Z4294 u84 84),Z7761,(R u65 Z440 65)⟩,⟨Z1392,Z5138,Z1392,Z1392⟩,⟨(R Z2241 u111 111),Z5810,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3179 u64 64),(R Z6991 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z793 16),(R Z4546 u126 126),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1503 29),(R Z5376 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2482 u104 104) u111 111),Z6356,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,⟨Z3506,Z7273,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R Z7565 u64 64),(R u1 Z45 1)⟩,⟨Z1146,(R Z4812 u8 8),Z1146,Z1146⟩,⟨(R u103 Z1797 103),(R Z5567 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2754,(R (R Z6672 u52 52) u64 64),Z2754,Z2754⟩⟩,⟨⟨Z285,(R Z4036 u8 8),(R Z7687 u64 64),Z285⟩,⟨(R u93 Z1286 93),(R Z4900 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z5715 u126 126),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z2942,(R Z6840 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z512,Z4346,(R Z7798 u104 104),Z512⟩,⟨Z1415,Z5161,Z1415,Z1415⟩,⟨(R u60 (R u12 Z2261 12) 60),Z5964,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3298,Z7083,Z3298,Z3298⟩⟩,⟨⟨Z926,Z4603,Z926,Z926⟩,⟨(R u29 Z1555 29),(R Z5411 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z6420 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3564,Z7323,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R Z7591 u52 52),(R u1 Z92 1)⟩,⟨Z1180,(R (R Z4831 u8 8) u106 106),Z1180,Z1180⟩,⟨(R Z1839 u52 52),(R Z5606 u126 126),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2805,Z6750,Z2805,Z2805⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4146,Z7715,(R (R Z321 u8 8) u15 15)⟩,⟨Z1333,Z5091,Z1333,Z1333⟩,⟨(R u109 Z2128 109),Z5742,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,(R (R Z6862 u64 64) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z573 12),Z4403,(R (R Z7822 u52 52) u64 64),(R u12 Z573 12)⟩,⟨(R u60 Z1431 60),(R Z5315 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2306 45),Z6048,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3333,Z7216,Z3333,Z3333⟩⟩,⟨⟨(R Z986 u84 84),Z4691,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u16 Z1612 16),(R Z5457 u106 106),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2549 113),Z6484,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3632,Z7390,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3979 u8 8),(R Z7629 u64 64),(R u65 Z130 65)⟩,⟨Z1203,(R Z4850 u8 8),Z1203,Z1203⟩,⟨(R Z1870 u104 104),Z5646,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2840,(R Z6798 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4186,Z7736,(R u103 (R u79 Z344 79) 103)⟩,⟨Z1359,(R Z5113 u126 126),Z1359,Z1359⟩,⟨Z2212,Z5779,Z2212,Z2212⟩,⟨(R Z3049 u124 124),Z6948,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z696,Z4470,Z696,Z696⟩,⟨(R u29 Z1477 29),(R Z5343 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),Z6188,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3390,(R Z7249 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4758 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5490 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),Z6552,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3675,Z7505,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,Z7510,(R u1 Z8 1)⟩,⟨Z1095,(R Z4764 u8 8),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5515,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),Z6573,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z180,(R Z3991 u8 8),(R Z7637 u52 52),Z180⟩,⟨Z1212,(R (R Z4857 u8 8) u126 126),Z1212,Z1212⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5657,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2861 u52 52) u64 64),Z6803,(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩⟩,⟨⟨Z385,(R Z4262 u84 84),(R (R Z7742 u52 52) u104 104),Z385⟩,⟨Z1375,Z5122,Z1375,Z1375⟩,⟨Z2218,(R Z5788 u126 126),Z2218,Z2218⟩,⟨(R u60 Z3062 60),Z6971,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4507 u126 126),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1488 93),(R Z5353 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z6220,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3458,(R Z7257 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R Z7544 u104 104),(R u65 Z31 65)⟩,⟨Z1133,(R Z4799 u8 8),Z1133,Z1133⟩,⟨(R Z1760 u106 106),Z5541,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2713 113),Z6635,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z267,(R Z4015 u8 8),Z7671,Z267⟩,⟨Z1247,(R (R Z4885 u8 8) u106 106),Z1247,Z1247⟩,⟨Z1968,(R Z5689 u106 106),Z1968,Z1968⟩,⟨(R Z2889 u104 104),(R Z6828 u64 64),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z459,(R Z4310 u84 84),(R Z7773 u104 104),Z459⟩,⟨Z1401,Z5144,Z1401,Z1401⟩,⟨(R u12 Z2246 12),(R (R Z5845 u106 106) u126 126),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3211,(R (R Z7010 u52 52) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4552,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1508 29),(R Z5384 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),(R Z6380 u52 52),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3528,(R Z7281 u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,Z7575,(R u65 Z66 65)⟩,⟨Z1158,(R Z4817 u8 8),Z1158,Z1158⟩,⟨Z1818,Z5580,Z1818,Z1818⟩,⟨Z2773,Z6696,Z2773,Z2773⟩⟩,⟨⟨Z290,(R Z4047 u8 8),Z7694,Z290⟩,⟨Z1304,(R Z5077 u84 84),Z1304,Z1304⟩,⟨Z2042,Z5721,Z2042,Z2042⟩,⟨(R u60 Z2958 60),(R Z6847 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u79 Z556 79),Z4356,(R (R Z7805 u52 52) u104 104),(R u79 Z556 79)⟩,⟨(R u60 Z1420 60),(R Z5174 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5992,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7146 u52 52) u104 104),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4616 u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1580 93),Z5432,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),Z6440,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3579,Z7357,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R (R Z7611 u64 64) u104 104),(R u1 Z103 1)⟩,⟨Z1190,(R Z4837 u8 8),Z1190,Z1190⟩,⟨Z1852,Z5616,Z1852,Z1852⟩,⟨(R u103 Z2819 103),(R Z6756 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4163 u106 106),(R (R Z7722 u52 52) u64 64),(R u79 Z328 79)⟩,⟨Z1345,Z5097,Z1345,Z1345⟩,⟨Z2156,Z5749,Z2156,Z2156⟩,⟨Z3012,(R Z6869 u52 52),Z3012,Z3012⟩⟩,⟨⟨(R u12 Z579 12),Z4435,(R (R Z7836 u52 52) u64 64),(R u12 Z579 12)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5323 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),(R Z6072 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3351,Z7227,Z3351,Z3351⟩⟩,⟨⟨Z994,(R Z4714 u126 126),Z994,Z994⟩,⟨Z1639,Z5464,Z1639,Z1639⟩,⟨(R u113 Z2554 113),Z6508,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3642,(R Z7493 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,Z7517,(R u65 Z19 65)⟩,⟨Z1111,(R (R Z4785 u8 8) u84 84),Z1111,Z1111⟩,⟨Z1723,Z5522,Z1723,Z1723⟩,⟨(R u113 Z2616 113),Z6592,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z3996 u8 8),Z7641,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1224 u8 8),(R Z4863 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1930,Z5662,Z1930,Z1930⟩,⟨(R (R Z2866 u52 52) u64 64),Z6808,(R (R Z2866 u52 52) u64 64),(R (R Z2866 u52 52) u64 64)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4276 u84 84),(R Z7748 u52 52),(R Z402 u104 104)⟩,⟨Z1383,Z5129,Z1383,Z1383⟩,⟨Z2225,(R (R Z5800 u106 106) u126 126),Z2225,Z2225⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),Z6979,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4527 u106 106),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1493 93),(R Z5363 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),Z6240,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3491,(R Z7265 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R Z7551 u64 64),(R u1 Z36 1)⟩,⟨Z1137,(R Z4803 u8 8),Z1137,Z1137⟩,⟨Z1765,Z5547,Z1765,Z1765⟩,⟨Z2734,(R Z6649 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z275,(R (R Z4024 u8 8) u106 106),(R Z7675 u52 52),Z275⟩,⟨Z1251,(R Z4890 u8 8),Z1251,Z1251⟩,⟨(R Z1973 u104 104),Z5701,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2893,Z6832,Z2893,Z2893⟩⟩,⟨⟨Z491,Z4326,(R Z7782 u52 52),Z491⟩,⟨Z1406,Z5151,Z1406,Z1406⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z5855 u126 126),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z3235 u64 64),Z7017,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4567,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5389 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z6396,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3536,(R Z7286 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,Z7583,(R u65 Z70 65)⟩,⟨Z1170,(R Z4822 u8 8),Z1170,Z1170⟩,⟨Z1823,Z5593,Z1823,Z1823⟩,⟨Z2783,(R Z6712 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z294,Z4132,(R (R Z7706 u52 52) u104 104),Z294⟩,⟨Z1316,(R Z5082 u84 84),Z1316,Z1316⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5733 u106 106),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2965,Z6851,Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4366,(R Z7809 u104 104),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1424,Z5182,Z1424,Z1424⟩,⟨(R u45 Z2297 45),Z6001,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7166 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z957,(R Z4659 u106 106),Z957,Z957⟩,⟨(R u93 Z1590 93),Z5439,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z6456,Z2522,Z2522⟩,⟨Z3613,(R Z7370 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R Z7617 u64 64),(R u65 Z117 65)⟩,⟨Z1196,(R (R Z4842 u8 8) u106 106),Z1196,Z1196⟩,⟨Z1859,Z5624,Z1859,Z1859⟩,⟨(R u103 Z2823 103),Z6761,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u79 Z334 79),Z4170,Z7727,(R u79 Z334 79)⟩,⟨Z1350,Z5103,Z1350,Z1350⟩,⟨Z2162,Z5757,Z2162,Z2162⟩,⟨Z3038,Z6876,Z3038,Z3038⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4447,(R (R Z7842 u52 52) u64 64),(R u16 (R u12 Z584 12) 16)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5331 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2329,Z6088,Z2329,Z2329⟩,⟨Z3359,(R Z7237 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z1001,(R Z4731 u126 126),Z1001,Z1001⟩,⟨Z1647,Z5472,Z1647,Z1647⟩,⟨(R u113 Z2558 113),Z6524,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3651,Z7498,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R Z7525 u52 52),(R u65 Z23 65)⟩,⟨Z1119,(R (R Z4789 u8 8) u84 84),Z1119,Z1119⟩,⟨Z1735,Z5528,Z1735,Z1735⟩,⟨(R Z2675 u124 124),(R (R Z6608 u52 52) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4003 u8 8),(R Z7651 u64 64),(R u65 Z221 65)⟩,⟨Z1230,(R (R Z4869 u8 8) u106 106),Z1230,Z1230⟩,⟨Z1943,Z5668,Z1943,Z1943⟩,⟨Z2871,(R Z6812 u52 52),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4286 u84 84) u106 106),(R Z7754 u52 52),(R u1 Z408 1)⟩,⟨Z1389,Z5134,Z1389,Z1389⟩,⟨(R Z2237 u111 111),Z5806,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6984 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4535,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1500,(R Z5372 u84 84),Z1500,Z1500⟩,⟨(R u16 Z2453 16),Z6280,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3500,(R Z7270 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,Z7559,(R u1 Z41 1)⟩,⟨Z1143,(R Z4808 u8 8),Z1143,Z1143⟩,⟨Z1789,Z5554,Z1789,Z1789⟩,⟨Z2748,(R Z6660 u52 52),Z2748,Z2748⟩⟩,⟨⟨Z282,(R Z4032 u8 8),(R Z7681 u64 64),Z282⟩,⟨(R u29 Z1255 29),(R (R Z4896 u8 8) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2019 103),Z5711,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2928 113),Z6837,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4336,Z7789,(R (R Z508 u76 76) u106 106)⟩,⟨Z1412,(R Z5158 u106 106),Z1412,Z1412⟩,⟨(R u12 Z2257 12),(R Z5868 u126 126),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3260 u111 111),Z7028,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z906,(R Z4593 u106 106),Z906,Z906⟩,⟨(R u93 Z1534 93),(R Z5404 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),Z6408,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3545,(R Z7312 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3863,Z7588,(R u1 Z89 1)⟩,⟨Z1175,(R Z4827 u8 8),Z1175,Z1175⟩,⟨Z1831,(R Z5601 u106 106),Z1831,Z1831⟩,⟨Z2787,(R Z6725 u52 52),Z2787,Z2787⟩⟩,⟨⟨Z298,Z4138,(R (R Z7711 u64 64) u104 104),Z298⟩,⟨Z1327,Z5088,Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z5738,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z6857 u52 52) u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4380,(R (R Z7817 u64 64) u104 104),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u60 Z1428 60),(R Z5192 u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2302 45),Z6016,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3325,Z7210,Z3325,Z3325⟩⟩,⟨⟨(R Z983 u84 84),Z4675,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1594 93),Z5449,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),(R Z6472 u52 52),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3617,(R Z7383 u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R (R Z7622 u52 52) u64 64),(R u65 Z127 65)⟩,⟨Z1200,(R (R Z4847 u8 8) u126 126),Z1200,Z1200⟩,⟨(R Z1866 u104 104),Z5639,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u103 Z2832 103),(R Z6778 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4182 u126 126),(R Z7733 u104 104),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1356,(R Z5108 u106 106),Z1356,Z1356⟩,⟨Z2209,(R Z5770 u106 106),Z2209,Z2209⟩,⟨(R Z3046 u124 124),Z6915,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4455,(R Z7847 u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1473 29),(R Z5340 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),(R Z6148 u52 52),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3382,Z7245,Z3382,Z3382⟩⟩,⟨⟨(R Z1013 u52 52),(R Z4755 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1656 u80 80),(R Z5479 u126 126),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2588 49),(R Z6540 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3671,Z7502,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R (R Z7540 u52 52) u104 104),(R u65 Z27 65)⟩,⟨Z1127,(R (R Z4794 u8 8) u84 84),Z1127,Z1127⟩,⟨Z1751,Z5536,Z1751,Z1751⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6624 u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4009 u8 8),(R Z7662 u104 104),(R u65 Z233 65)⟩,⟨Z1237,(R (R Z4874 u8 8) u126 126),Z1237,Z1237⟩,⟨Z1949,Z5675,Z1949,Z1949⟩,⟨Z2879,Z6818,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z441 65),(R Z4298 u84 84),(R Z7767 u64 64),(R u65 Z441 65)⟩,⟨Z1394,Z5139,Z1394,Z1394⟩,⟨Z2242,Z5813,Z2242,Z2242⟩,⟨(R Z3180 u64 64),Z6994,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R Z4547 u126 126),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u29 Z1504 29),(R Z5378 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z6364,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,⟨Z3512,Z7275,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,Z7567,(R u65 Z62 65)⟩,⟨Z1147,(R Z4813 u8 8),Z1147,Z1147⟩,⟨Z1799,(R Z5568 u106 106),Z1799,Z1799⟩,⟨Z2757,Z6676,Z2757,Z2757⟩⟩,⟨⟨Z286,(R (R Z4042 u8 8) u126 126),(R Z7689 u104 104),Z286⟩,⟨(R u93 Z1287 93),(R (R Z4903 u8 8) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z5716,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z2946,Z6841,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z522 12),Z4347,(R Z7799 u104 104),(R u12 Z522 12)⟩,⟨(R u12 Z1416 12),(R Z5163 u126 126),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5976,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3299,(R Z7087 u104 104),Z3299,Z3299⟩⟩,⟨⟨Z927,Z4606,Z927,Z927⟩,⟨(R u29 Z1557 29),(R (R Z5413 u84 84) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),Z6424,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3566,(R Z7331 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R Z7597 u104 104),(R u1 Z99 1)⟩,⟨Z1181,(R Z4832 u8 8),Z1181,Z1181⟩,⟨(R Z1843 u52 52),Z5607,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2810 u39 39),Z6752,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z4147,Z7716,(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨Z1335,Z5092,Z1335,Z1335⟩,⟨(R Z2133 u106 106),Z5743,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3000 60),(R Z6863 u52 52),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4415 u126 126),Z7825,(R u12 Z574 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5316 u84 84),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2312 45),Z6052,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3335,Z7217,Z3335,Z3335⟩⟩,⟨⟨Z988,Z4695,Z988,Z988⟩,⟨(R u16 Z1620 16),Z5459,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2550 113),Z6488,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3633,(R Z7391 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,(R Z3980 u8 8),(R Z7631 u64 64),Z141⟩,⟨Z1205,(R (R Z4852 u8 8) u106 106),Z1205,Z1205⟩,⟨(R u45 Z1879 45),(R Z5648 u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2843,Z6799,Z2843,Z2843⟩⟩,⟨⟨(R u103 Z345 103),Z4187,Z7738,(R u103 Z345 103)⟩,⟨Z1360,Z5114,Z1360,Z1360⟩,⟨Z2213,(R Z5781 u126 126),Z2213,Z2213⟩,⟨(R Z3050 u124 124),(R Z6951 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z714,Z4471,Z714,Z714⟩,⟨(R u29 Z1483 29),(R (R Z5345 u84 84) u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),Z6200,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3403,Z7250,Z3403,Z3403⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4759 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5499,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),Z6556,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3677,(R Z7506 u52 52),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3707,(R Z7511 u64 64),(R u1 Z10 1)⟩,⟨Z1101,(R (R Z4766 u8 8) u126 126),Z1101,Z1101⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5516,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6580 u52 52),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z3992 u8 8),Z7638,(R (R Z188 u76 76) u84 84)⟩,⟨Z1214,(R Z4858 u8 8),Z1214,Z1214⟩,⟨(R u109 Z1917 109),Z5658,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2862 u52 52) u64 64),Z6804,(R (R Z2862 u52 52) u64 64),(R (R Z2862 u52 52) u64 64)⟩⟩,⟨⟨Z391,(R Z4266 u84 84),(R Z7743 u104 104),Z391⟩,⟨Z1380,Z5123,Z1380,Z1380⟩,⟨Z2219,(R Z5796 u106 106),Z2219,Z2219⟩,⟨(R u60 Z3068 60),(R Z6974 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4515,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1489 93),(R Z5354 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),Z6224,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3470,(R Z7259 u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R (R Z7545 u64 64) u104 104),(R u65 Z32 65)⟩,⟨Z1134,(R Z4800 u8 8),Z1134,Z1134⟩,⟨Z1761,Z5542,Z1761,Z1761⟩,⟨(R u113 Z2714 113),Z6636,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4016 u8 8),(R Z7672 u64 64),(R Z270 u8 8)⟩,⟨(R Z1248 u84 84),(R (R (R Z4887 u8 8) u106 106) u126 126),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1969,Z5693,Z1969,Z1969⟩,⟨(R Z2890 u104 104),Z6829,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u12 Z471 12),Z4314,(R Z7774 u104 104),(R u12 Z471 12)⟩,⟨Z1402,(R Z5146 u126 126),Z1402,Z1402⟩,⟨(R u60 Z2248 60),(R Z5846 u106 106),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3232 u64 64),(R Z7011 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4555,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5385 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2493 49),Z6384,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3531,(R (R Z7282 u52 52) u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R Z7577 u64 64),(R u65 Z67 65)⟩,⟨Z1161,(R (R Z4819 u8 8) u106 106),Z1161,Z1161⟩,⟨Z1819,(R Z5586 u126 126),Z1819,Z1819⟩,⟨Z2776,(R Z6700 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z291,(R Z4048 u8 8),Z7695,Z291⟩,⟨Z1307,(R Z5078 u84 84),Z1307,Z1307⟩,⟨Z2044,(R Z5723 u126 126),Z2044,Z2044⟩,⟨(R u60 Z2959 60),(R Z6848 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4362 u126 126),(R (R Z7806 u52 52) u104 104),(R u79 Z557 79)⟩,⟨(R u12 Z1421 12),(R Z5177 u106 106),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5993,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7152 u52 52),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z934,Z4619,Z934,Z934⟩,⟨(R u93 Z1581 93),Z5434,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),Z6444,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3589,(R Z7361 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R Z7612 u52 52),(R u1 Z104 1)⟩,⟨Z1191,(R Z4838 u8 8),Z1191,Z1191⟩,⟨Z1853,(R Z5618 u106 106),Z1853,Z1853⟩,⟨Z2820,Z6757,Z2820,Z2820⟩⟩,⟨⟨(R u103 Z330 103),(R Z4164 u106 106),Z7724,(R u103 Z330 103)⟩,⟨Z1347,Z5098,Z1347,Z1347⟩,⟨Z2157,(R Z5752 u126 126),Z2157,Z2157⟩,⟨Z3018,(R Z6871 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z580 12),(R Z4442 u106 106),(R (R Z7839 u52 52) u64 64),(R u12 Z580 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5325 u84 84) u126 126),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2323 109),Z6076,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3352,Z7231,Z3352,Z3352⟩⟩,⟨⟨Z995,(R Z4715 u126 126),Z995,Z995⟩,⟨Z1641,(R Z5466 u106 106),Z1641,Z1641⟩,⟨(R u113 Z2555 113),(R Z6512 u52 52),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3644,Z7494,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,Z7519,(R u65 Z20 65)⟩,⟨Z1114,(R (R Z4786 u8 8) u84 84),Z1114,Z1114⟩,⟨Z1729,Z5523,Z1729,Z1729⟩,⟨(R u113 Z2617 113),Z6596,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z3998 u8 8),(R Z7642 u64 64),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1226 u8 8),(R Z4864 u8 8),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1936,(R Z5665 u106 106),Z1936,Z1936⟩,⟨Z2867,Z6809,Z2867,Z2867⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z4277 u84 84),Z7749,(R (R Z403 u80 80) u104 104)⟩,⟨Z1384,(R Z5131 u106 106),Z1384,Z1384⟩,⟨Z2231,(R Z5801 u106 106),Z2231,Z2231⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z6980,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4531,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1495 93),(R Z5367 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),Z6248,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3495,(R (R Z7266 u52 52) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R Z7552 u52 52),(R u1 Z37 1)⟩,⟨Z1139,(R Z4804 u8 8),Z1139,Z1139⟩,⟨(R Z1786 u39 39),(R Z5549 u126 126),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2736,(R Z6652 u64 64),Z2736,Z2736⟩⟩,⟨⟨Z276,(R Z4027 u8 8),(R Z7676 u52 52),Z276⟩,⟨(R Z1252 u84 84),(R (R Z4892 u8 8) u126 126),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R Z1974 u104 104),(R Z5703 u126 126),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2895 49),(R Z6833 u52 52),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z502,Z4327,(R Z7784 u52 52),Z502⟩,⟨Z1407,Z5152,Z1407,Z1407⟩,⟨(R u60 Z2254 60),Z5856,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3237,Z7019,Z3237,Z3237⟩⟩,⟨⟨Z894,Z4575,Z894,Z894⟩,⟨(R u93 Z1529 93),(R (R Z5398 u84 84) u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2506 113),(R Z6400 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3538,(R Z7291 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,Z7585,(R u65 Z71 65)⟩,⟨Z1171,(R (R Z4824 u8 8) u126 126),Z1171,Z1171⟩,⟨Z1825,Z5594,Z1825,Z1825⟩,⟨(R Z2784 u126 126),Z6721,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z295,Z4134,(R Z7707 u104 104),Z295⟩,⟨Z1321,(R Z5083 u84 84),Z1321,Z1321⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5734 u106 106),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6853,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u12 Z567 12),Z4368,(R Z7810 u104 104),(R u12 Z567 12)⟩,⟨(R u12 Z1425 12),Z5183,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2298 45),Z6004,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3317,(R Z7187 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z959,(R (R Z4666 u106 106) u126 126),Z959,Z959⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5441 u126 126),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2527 49),Z6460,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3614,(R (R Z7371 u52 52) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R Z7618 u52 52),(R u65 Z118 65)⟩,⟨Z1197,(R Z4843 u8 8),Z1197,Z1197⟩,⟨Z1860,(R Z5633 u106 106),Z1860,Z1860⟩,⟨(R u103 Z2827 103),Z6766,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z4171,Z7728,(R u103 (R u79 Z335 79) 103)⟩,⟨Z1353,Z5104,Z1353,Z1353⟩,⟨Z2189,Z5760,Z2189,Z2189⟩,⟨Z3042,(R Z6877 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z585 12),Z4450,Z7844,(R u12 Z585 12)⟩,⟨(R u29 Z1468 29),(R (R Z5333 u84 84) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),Z6092,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3372,Z7241,Z3372,Z3372⟩⟩,⟨⟨Z1003,(R (R Z4752 u8 8) u84 84),Z1003,Z1003⟩,⟨Z1650,(R Z5474 u106 106),Z1650,Z1650⟩,⟨Z2575,(R Z6532 u64 64),Z2575,Z2575⟩,⟨Z3653,Z7499,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R Z7531 u104 104),(R u65 Z24 65)⟩,⟨Z1122,(R (R Z4790 u8 8) u84 84),Z1122,Z1122⟩,⟨Z1736,Z5531,Z1736,Z1736⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6612 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4006 u8 8),(R Z7659 u64 64),(R u65 Z226 65)⟩,⟨Z1231,(R Z4870 u8 8),Z1231,Z1231⟩,⟨Z1945,(R Z5670 u126 126),Z1945,Z1945⟩,⟨Z2873,Z6813,Z2873,Z2873⟩⟩,⟨⟨Z429,(R (R Z4288 u84 84) u106 106),(R Z7757 u52 52),Z429⟩,⟨Z1390,(R Z5136 u126 126),Z1390,Z1390⟩,⟨(R Z2238 u111 111),Z5807,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6987,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4538,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u29 Z1501 29),(R Z5373 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2456 u64 64),(R Z6292 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3501,(R (R Z7271 u64 64) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3811,(R Z7560 u64 64),(R u1 Z42 1)⟩,⟨Z1144,(R Z4809 u8 8),Z1144,Z1144⟩,⟨(R Z1791 u39 39),Z5555,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2749,(R Z6664 u52 52),Z2749,Z2749⟩⟩,⟨⟨Z283,(R Z4034 u8 8),(R Z7684 u64 64),Z283⟩,⟨(R u29 Z1267 29),(R Z4897 u8 8),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2022 103),Z5712,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2933 113),(R Z6838 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4342 u106 106),(R Z7796 u64 64),(R (R Z509 u76 76) u106 106)⟩,⟨Z1413,Z5159,Z1413,Z1413⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z5871 u126 126),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R Z3261 u111 111),Z7029,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z907,(R Z4595 u106 106),Z907,Z907⟩,⟨Z1553,(R Z5408 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z6412,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3546,(R Z7314 u52 52),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,(R Z7589 u104 104),(R u1 Z90 1)⟩,⟨Z1177,(R Z4828 u8 8),Z1177,Z1177⟩,⟨Z1833,Z5603,Z1833,Z1833⟩,⟨Z2796,Z6726,Z2796,Z2796⟩⟩,⟨⟨Z299,Z4142,(R Z7712 u52 52),Z299⟩,⟨Z1329,Z5089,Z1329,Z1329⟩,⟨(R u109 Z2121 109),Z5739,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z6858 u104 104),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R Z4395 u106 106),(R Z7818 u52 52),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5313 u84 84),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2303 45),(R Z6028 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3326,Z7212,Z3326,Z3326⟩⟩,⟨⟨(R Z984 u84 84),Z4679,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5450,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2531 49),Z6476,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3619,(R Z7386 u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,Z7625,(R u65 Z128 65)⟩,⟨Z1201,(R Z4848 u8 8),Z1201,Z1201⟩,⟨(R Z1867 u104 104),Z5643,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u103 Z2833 103),Z6794,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4183 u126 126),Z7734,(R u103 Z342 103)⟩,⟨Z1357,Z5109,Z1357,Z1357⟩,⟨Z2210,(R (R Z5772 u106 106) u126 126),Z2210,Z2210⟩,⟨(R Z3047 u124 124),(R Z6931 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z671,(R Z4462 u126 126),(R Z7848 u64 64),Z671⟩,⟨(R u29 Z1474 29),(R Z5341 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2334 45),(R Z6168 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3384,Z7246,Z3384,Z3384⟩⟩,⟨⟨(R Z1015 u52 52),(R Z4756 u8 8),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1657 u80 80),Z5480,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2589 49),Z6541,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3672,Z7503,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7541 u104 104),(R u65 Z28 65)⟩,⟨Z1128,(R (R Z4795 u8 8) u84 84),Z1128,Z1128⟩,⟨Z1754,Z5537,Z1754,Z1754⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z6628 u64 64) u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4011 u8 8),(R Z7667 u52 52),(R u65 Z239 65)⟩,⟨Z1241,(R Z4875 u8 8),Z1241,Z1241⟩,⟨Z1956,(R Z5678 u126 126),Z1956,Z1956⟩,⟨Z2881,Z6822,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z446 65),(R Z4300 u84 84),(R Z7769 u104 104),(R u65 Z446 65)⟩,⟨Z1395,(R Z5141 u106 106),Z1395,Z1395⟩,⟨Z2243,(R Z5816 u126 126),Z2243,Z2243⟩,⟨(R Z3181 u64 64),(R Z6995 u52 52),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u15 15) 16),Z4549,(R u16 (R (R Z801 u8 8) u15 15) 16),(R u16 (R (R Z801 u8 8) u15 15) 16)⟩,⟨(R u29 Z1505 29),(R (R Z5380 u84 84) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6368,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3514,Z7276,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,Z7571,(R u65 Z63 65)⟩,⟨Z1148,(R Z4814 u8 8),Z1148,Z1148⟩,⟨(R u103 Z1808 103),Z5576,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2763,Z6680,Z2763,Z2763⟩⟩,⟨⟨Z287,(R (R Z4043 u8 8) u126 126),Z7690,Z287⟩,⟨(R u93 Z1292 93),(R Z5074 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R Z5718 u106 106),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R u60 Z2947 60),(R Z6842 u52 52),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u79 Z550 79),Z4350,(R Z7800 u104 104),(R u79 Z550 79)⟩,⟨(R u60 Z1417 60),Z5164,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2273,Z5980,Z2273,Z2273⟩,⟨Z3300,Z7105,Z3300,Z3300⟩⟩,⟨⟨(R Z930 u84 84),Z4608,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1564 29),(R Z5414 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),(R Z6428 u52 52),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3572,(R Z7342 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R Z7599 u52 52),(R u1 Z100 1)⟩,⟨Z1183,(R Z4833 u8 8),Z1183,Z1183⟩,⟨Z1846,(R Z5610 u106 106),Z1846,Z1846⟩,⟨Z2815,Z6753,Z2815,Z2815⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4151,(R Z7717 u64 64),(R (R Z323 u8 8) u39 39)⟩,⟨Z1336,Z5093,Z1336,Z1336⟩,⟨Z2150,(R Z5745 u126 126),Z2150,Z2150⟩,⟨(R u60 Z3005 60),Z6864,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4418,(R Z7832 u64 64),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5317 u84 84),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2314 109),Z6056,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,(R Z7219 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z990,(R Z4702 u126 126),Z990,Z990⟩,⟨(R u16 Z1623 16),Z5460,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2551 113),(R Z6492 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3635,(R Z7394 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z3985 u8 8) u84 84),Z7633,(R u12 Z161 12)⟩,⟨Z1206,(R Z4853 u8 8),Z1206,Z1206⟩,⟨(R u45 Z1880 45),Z5649,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2844,(R Z6800 u52 52),Z2844,Z2844⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4188,Z7739,(R u103 (R u79 Z346 79) 103)⟩,⟨Z1368,Z5116,Z1368,Z1368⟩,⟨Z2214,Z5782,Z2214,Z2214⟩,⟨Z3051,Z6956,Z3051,Z3051⟩⟩,⟨⟨Z715,(R Z4487 u106 106),Z715,Z715⟩,⟨(R u93 Z1484 93),(R Z5347 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),(R Z6204 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3451,(R Z7251 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4761 u8 8) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5501 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),Z6564,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3679,Z7507,Z3679,Z3679⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33147 ok33147)
