import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s26191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107213927071788) (lf 57349) (lf 57349)) (node (lf 61026184060943) (lf 100067235512366) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395977) (lf 107764488822852) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775440087) (lf 8560181045397803286550) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 13624270987) (lf 1144021520621748288) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669463) (lf 7896125303430559924288) (lf 135802102669463) (lf 135802102669463)) (node (lf 761883) (lf 972858892499451912) (lf 761883) (lf 761883)) (node (lf 17249067201) (lf 5369102374) (lf 17249067201) (lf 17249067201))) (node (node (lf 12147925125) (lf 783712102304301084) (lf 12147925125) (lf 12147925125)) (node (lf 8523341871) (lf 1130538755527983112) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 891789696731316236) (lf 1990885) (lf 1990885)) (node (lf 3359035) (lf 107764488208452) (lf 3359035) (lf 3359035))) (node (node (lf 303139) (lf 864777995108745246) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 137999715450916) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 140747018469390) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277173))) (node (node (node (lf 1335435) (lf 918829992434565166) (lf 1335435) (lf 1335435)) (node (lf 1071961176664260750) (lf 1116988373153202222) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832836757) (lf 107762542051396) (lf 14832836757) (lf 14832836757)) (node (lf 2039929) (lf 1062939679260983332) (lf 2039929) (lf 2039929))) (node (node (lf 13758734477) (lf 963882483530252364) (lf 13758734477) (lf 13758734477)) (node (lf 499763) (lf 918844280381472840) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 1044909887320358920) (lf 1663131) (lf 1663131)) (node (lf 3482023) (lf 140750642249766) (lf 3482023) (lf 3482023))) (node (node (lf 100615985488007) (lf 7527172387765978988572) (lf 100615985488007) (lf 100615985488007)) (node (lf 175926223028284) (lf 891797947766325260) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258181) (lf 8560181039900245147660) (lf 7047258181) (lf 7047258181)) (node (lf 3162439) (lf 127557845844072) (lf 3162439) (lf 3162439))) (node (node (lf 1026919682631049378) (lf 117658348077086) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107668906181) (lf 1071946881670430756) (lf 128107668906181) (lf 128107668906181)) (node (lf 17114718443) (lf 101165002260500) (lf 17114718443) (lf 17114718443)) (lf 3441023))) (node (node (node (lf 10000375941) (lf 107214463942708) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 109963242962996) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 1062958374113345606) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641238713) (lf 118759605174308) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11745222795) (lf 14362894422) (lf 11745222795) (lf 11745222795)) (node (lf 1564827) (lf 1144031961552699470) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 891787498379329544) (lf 6510338079) (lf 6510338079)) (node (lf 3440925) (lf 14497022000) (lf 3440925) (lf 3440925))) (node (node (lf 1286299) (lf 139648446742556) (lf 1286299) (lf 1286299)) (node (lf 1614019) (lf 891797947900542990) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 828752500919402510) (lf 1892455) (lf 1892455)) (node (lf 3293523) (lf 140751985475652) (lf 3293523) (lf 3293523))) (node (node (lf 1333122666856742920) (lf 819749695416352812) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 44535388872717) (lf 16846094374) (lf 44535388872717) (lf 44535388872717)) (node (lf 17181802728) (lf 140747421122580) (lf 17181802728) (lf 17181802728)) (lf 10469269532))) (node (node (node (lf 10134560903) (lf 12214255651) (lf 10134560903) (lf 10134560903)) (node (lf 6936804533563976614036) (lf 8265042165009354391606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 129756868862060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 118758262308900) (lf 2089087) (lf 2089087))) (node (node (lf 10134659219) (lf 9150296715071022415900) (lf 10134659219) (lf 10134659219)) (node (lf 12953559221) (lf 137997836484616) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818524) (lf 972858892767887372) (lf 193520556818524) (lf 193520556818524)) (node (lf 3326247) (lf 14496170032) (lf 3326247) (lf 3326247))) (node (node (lf 10551960965571011592206) (lf 95668115193886) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 1044920335634071572) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 118756785651726) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 140753058463824) (lf 3514795) (lf 3514795))) (node (node (lf 59926403915789) (lf 11543363628) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 10402529328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547829) (lf 140747554996246) (lf 16443547829) (lf 16443547829)) (lf 918841536971112478)))) (node (node (node (node (lf 155659) (lf 1008913530458210348) (lf 155659) (lf 155659)) (node (lf 34637770711055) (lf 7896071250339426730030) (lf 34637770711055) (lf 34637770711055)) (node (lf 1513262256791076936) (lf 16845832272) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140204310421687) (lf 140747555340310) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 42333143932939) (lf 109962102161480) (lf 42333143932939) (lf 42333143932939)) (node (lf 1107986675685277846) (lf 963875879145553984) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1810643) (lf 828752500516749320) (lf 1810643) (lf 1810643)) (node (lf 17248821441) (lf 134148203610150) (lf 17248821441) (lf 17248821441))) (node (node (lf 3691175955) (lf 9371729701549977747484) (lf 3691175955) (lf 3691175955)) (node (lf 12953575583) (lf 1130481581190922252) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 1107962482066325516) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 140750643200068) (lf 3375425) (lf 3375425))) (node (node (lf 1351843) (lf 105563719991326) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 138001058660388) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726061) (lf 1153049057485979662) (lf 15906726061) (lf 15906726061)) (lf 3375481))) (node (node (node (lf 7158066364012550996100) (lf 963865983540813870) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362477613) (lf 117659421818926) (lf 4362477613) (lf 4362477613)) (node (lf 16443482309) (lf 1044942876092203076) (lf 16443482309) (lf 16443482309)) (node (lf 141303956300021) (lf 882795691481890852) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 7527046286980775231620) (lf 13691805772) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 516147) (lf 123158724870216) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 101164197216264) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 130849266335782) (lf 3178765) (lf 3178765))) (node (node (lf 819742003734659206) (lf 7896125283639350624284) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575609) (lf 1062934733606715404) (lf 12953575609) (lf 12953575609)) (node (lf 7852564517) (lf 1044912086343876620) (lf 7852564517) (lf 7852564517)) (node (lf 3342663) (lf 1062977067757174888) (lf 3342663) (lf 3342663))) (node (node (lf 3691372583) (lf 139648580960286) (lf 3691372583) (lf 3691372583)) (node (lf 1044953874296258756) (lf 140754334023716) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 17114718383) (lf 140747420860436) (lf 17114718383) (lf 17114718383)) (lf 711654507528044572))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (node (lf 11363716799950764670996) (lf 963869282075787316) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12618104422856248672278) (lf 1130537660177088582) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956054201) (lf 7305793448880598712356) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 96217938911371) (lf 16643981379) (lf 96217938911371) (lf 96217938911371)) (node (lf 2056371) (lf 123159664394326) (lf 2056371) (lf 2056371)) (node (lf 8523604047) (lf 118756383260680) (lf 8523604047) (lf 8523604047)) (node (lf 3408159) (lf 17181376560) (lf 3408159) (lf 3408159))) (node (node (lf 1286173) (lf 7379472335485979164702) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1130531059349127182) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 972867688995258382) (lf 7449927751) (lf 7449927751)) (node (lf 3424599) (lf 140750776565830) (lf 3424599) (lf 3424599))) (node (node (lf 11745468587) (lf 7896071249239915102252) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 138004547862566) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443662547) (lf 738672804811276310) (lf 16443662547) (lf 16443662547)) (lf 1144003926019784732))) (node (node (node (lf 13355901063) (lf 1144014371850010678) (lf 13355901063) (lf 13355901063)) (node (lf 9002857884217955877012) (lf 9371864823832450269238) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 1130534363923857512) (lf 123709622509769) (lf 123709622509769)) (node (lf 115457101795695841518534718) (lf 1098968476817162276) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1220629) (lf 7084324429206577840156) (lf 1220629) (lf 1220629)) (node (lf 12685058205) (lf 1130511267736879112) (lf 12685058205) (lf 12685058205)) (node (lf 15101321433) (lf 738667307253137420) (lf 15101321433) (lf 15101321433)) (node (lf 3359023) (lf 17180524592) (lf 3359023) (lf 3359023))) (node (node (lf 10671546511) (lf 7527082316872943042590) (lf 10671546511) (lf 10671546511)) (node (lf 98531217821732469624815622) (lf 85222217793558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016103) (lf 1071957875914293262) (lf 16712016103) (lf 16712016103)) (node (lf 3178857) (lf 1071984269159415912) (lf 3178857) (lf 3178857))) (node (node (lf 130304812884133) (lf 139649520484396) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 127553751547952) (lf 44535523106831) (lf 44535523106831)) (node (lf 69827109511255) (lf 1044917583901753366) (lf 69827109511255) (lf 69827109511255)) (lf 10940039198)))) (node (node (node (node (lf 1204357) (lf 13087637548) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169870) (lf 7527172397661583638574) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1990867) (lf 138004280049768) (lf 1990867) (lf 1990867)) (node (lf 140204310192311) (lf 1153052356557783062) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 9887797121270128132100) (lf 963880284506996808) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136901614297269) (lf 9150548936441364922432) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827027) (lf 74770012225544) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 12348686374) (lf 3195139) (lf 3195139))) (node (node (lf 5838725143) (lf 100066027552796) (lf 5838725143) (lf 5838725143)) (node (lf 17114325175) (lf 85221546704908) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 101164465651724) (lf 1925315) (lf 1925315)) (node (lf 3506497) (lf 1071965575314260038) (lf 3506497) (lf 3506497))) (node (node (lf 29140078338053) (lf 7896125284738862252062) (lf 29140078338053) (lf 29140078338053)) (node (lf 12101424440460528091144) (lf 891802896575283236) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1067481769849749676) (lf 738671705970737172) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3506553))) (node (node (node (lf 4630618117) (lf 11677491246) (lf 4630618117) (lf 4630618117)) (node (lf 7717953587) (lf 139649654702126) (lf 7717953587) (lf 7717953587)) (node (lf 990910679371776148) (lf 1130534361507938372) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 141303956299961) (lf 1044925280483147812) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 43432789794823) (lf 639011) (lf 43432789794823) (lf 43432789794823)) (node (lf 94905178124558540946620442) (lf 13690847308) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 1098979473275912200) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 17181638694) (lf 3211535) (lf 3211535))) (node (node (lf 963870386419851398) (lf 963856087936253980) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 141300197728441) (lf 85221680922638) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241477) (lf 1062968268711362572) (lf 15638241477) (lf 15638241477)) (node (lf 3391821) (lf 8707755023276515573828) (lf 3391821) (lf 3391821))) (node (node (lf 7046750245) (lf 7895990184446622285868) (lf 7046750245) (lf 7046750245)) (node (lf 1044953874296242312) (lf 16845832230) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040960233) (lf 1062950677062189076) (lf 16040960233) (lf 16040960233)) (lf 810737553593761820))) (node (node (node (lf 4764803079) (lf 864791194952532022) (lf 4764803079) (lf 4764803079)) (node (lf 103916265447589) (lf 9371909858729212428340) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 14496784464) (lf 135804250415255) (lf 135804250415255)) (node (lf 9187586568371679461560) (lf 1153029267752779812) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1171597) (lf 17046683715) (lf 1171597) (lf 1171597)) (node (lf 9224227824150015983770) (lf 139653010145376) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 1062968268442927112) (lf 17114603743) (lf 17114603743)) (node (lf 3522847) (lf 1044942872669356080) (lf 3522847) (lf 3522847))) (node (node (lf 10478164980977407000588) (lf 9150359766565317345310) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940561512599404548) (lf 140754333843470) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6912794663) (lf 9002749776382260445198) (lf 6912794663) (lf 6912794663)) (node (lf 3391835) (lf 140751985492038) (lf 3391835) (lf 3391835))) (node (node (lf 15772016811) (lf 7527172396562072010796) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 17181138982) (lf 130305886871693) (lf 130305886871693)) (node (lf 1675405039932162148) (lf 972867689532129302) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 783715955963707422))) (node (node (node (lf 73733) (lf 963875884313002048) (lf 73733) (lf 73733)) (node (lf 11437260579116744491030) (lf 117659958689846) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711950553) (lf 140754334613612) (lf 16711950553) (lf 16711950553)) (node (lf 9445881521099734106302) (lf 1062968270321975332) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3557007381) (lf 7895981168451274506268) (lf 3557007381) (lf 3557007381)) (node (lf 4362592311) (lf 137997836746760) (lf 4362592311) (lf 4362592311)) (node (lf 17248821465) (lf 7305649320498383061004) (lf 17248821465) (lf 17248821465)) (node (lf 3277107) (lf 17181638704) (lf 3277107) (lf 3277107))) (node (node (lf 1302685) (lf 9371756724247253647390) (lf 1302685) (lf 1302685)) (node (lf 1035945575462789314) (lf 1130512368188047382) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16712016073) (lf 1153029266276384782) (lf 16712016073) (lf 16712016073)) (node (lf 3309933) (lf 140753998905462) (lf 3309933) (lf 3309933))) (node (node (lf 1062944631225090188) (lf 7896017207143898185774) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197523471) (lf 130852286480432) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826975031351) (lf 101165136740374) (lf 69826975031351) (lf 69826975031351)) (lf 1144021518340046878)))) (node (node (node (node (lf 1204359) (lf 819750800632234030) (lf 1204359) (lf 1204359)) (node (lf 130854635823274) (lf 918829986730311726) (lf 130854635823274) (lf 130854635823274)) (node (lf 14564352197) (lf 135252279517302) (lf 14564352197) (lf 14564352197)) (node (lf 9372063017957968232630) (lf 891802890870767652) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11610988677) (lf 1144024267454660680) (lf 11610988677) (lf 11610988677)) (node (lf 136351858475188) (lf 123158187999296) (lf 136351858475188) (lf 136351858475188)) (node (lf 1728715) (lf 140746615472136) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 107757508788262) (lf 3293443) (lf 3293443))) (node (node (lf 47832447049751) (lf 7896071240443822080028) (lf 47832447049751) (lf 47832447049751)) (node (lf 9371810785588483047582) (lf 101165472776204) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8929278100447367282850) (lf 8560172032700990390284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195205) (lf 127555697705040) (lf 3195205) (lf 3195205))) (node (node (lf 125906229502117) (lf 963857187447881758) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 1044925283906158628) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438291535) (lf 8560027921910960783380) (lf 69826438291535) (lf 69826438291535)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 878301994975412276) (lf 9463472261) (lf 9463472261)) (node (lf 16308936883) (lf 7896071253637961613364) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269854576788) (lf 118760544624710) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 141303956283625) (lf 140748494602276) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9961593105863866925062) (lf 139651063988302) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1548443) (lf 123158993305676) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 882780299124572168) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 140753863868454) (lf 3424537) (lf 3424537))) (node (node (lf 18790662152) (lf 117658213859356) (lf 18790662152) (lf 18790662152)) (node (lf 565315) (lf 101165472792590) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 675618014800035854) (lf 15906676901) (lf 15906676901)) (node (lf 3178833) (lf 1062957271447371844) (lf 3178833) (lf 3178833))) (node (node (lf 3288637449) (lf 7527082324569524437036) (lf 3288637449) (lf 3288637449)) (node (lf 15772246155) (lf 138001997414438) (lf 15772246155) (lf 15772246155)) (node (lf 140753462198504) (lf 8560172037099036901396) (lf 140753462198504) (lf 140753462198504)) (lf 918841536836894748))) (node (node (node (lf 2617434119) (lf 107214598160438) (lf 2617434119) (lf 2617434119)) (node (lf 134702591025317) (lf 7896071254737473241142) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 129752774836304) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 8707755005684329529380) (lf 1040507) (lf 1040507))) (node (node (lf 1204243) (lf 7084261378811794538524) (lf 1204243) (lf 1204243)) (node (lf 4362575901) (lf 1130493675550572552) (lf 4362575901) (lf 4362575901)) (node (lf 1144037465621446814) (lf 6051171644292049518604) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3162407) (lf 118760543928368) (lf 3162407) (lf 3162407))) (node (node (lf 14832345237) (lf 7084333437505344225310) (lf 14832345237) (lf 14832345237)) (node (lf 13490495621) (lf 101165472841748) (lf 13490495621) (lf 13490495621)) (node (lf 16577847527) (lf 140747018125326) (lf 16577847527) (lf 16577847527)) (node (lf 3408225) (lf 127557845188688) (lf 3408225) (lf 3408225))) (node (node (lf 24741897609229) (lf 112161729380396) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464516) (lf 107762541953072) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443662517) (lf 82466593619990) (lf 16443662517) (lf 16443662517)) (lf 878307491057238046))) (node (node (node (lf 109960357789828) (lf 12886237248) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957911) (lf 136351656640566) (lf 101717107957911) (lf 101717107957911)) (node (lf 778333) (lf 972854494452875272) (lf 778333) (lf 778333)) (node (lf 17249067257) (lf 8707908128071660404772) (lf 17249067257) (lf 17249067257))) (node (node (lf 12147925139) (lf 9371720694350722990108) (lf 12147925139) (lf 12147925139)) (node (lf 4228309039) (lf 1130531058946473992) (lf 4228309039) (lf 4228309039)) (node (lf 843811) (lf 1153011673955860492) (lf 843811) (lf 843811)) (node (lf 3424565) (lf 140753461166128) (lf 3424565) (lf 3424565))) (node (node (lf 1581213) (lf 9150404802561591132190) (lf 1581213) (lf 1581213)) (node (lf 1035945575395639430) (lf 140747891458070) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 1153030365788028942) (lf 16040960235) (lf 16040960235)) (lf 3285391)) (node (node (lf 1433647) (lf 7527091332868290822190) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 135250333057072) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905775538359) (lf 8560172038198548529174) (lf 136905775538359) (lf 136905775538359)) (lf 819749701120606252))))) (node (node (node (node (node (lf 90117) (lf 963864889196724268) (lf 90117) (lf 90117)) (node (lf 25841409253391) (lf 9371765740242601426990) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396644407632502292552) (lf 108864000450630) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 136905775440055) (lf 1153030366324899862) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 7453250302387237781643) (lf 918844280247222307) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855785096552530070) (lf 9150503900445091135552) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1007711) (lf 828744803935240200) (lf 1007711) (lf 1007711)) (node (lf 141304358772929) (lf 14495907878) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 810733704834072708) (lf 7895990175650529263644) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8523341855) (lf 140747891343368) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 76971183046668) (lf 1876163) (lf 1876163)) (node (lf 3391803) (lf 118760410644548) (lf 3391803) (lf 3391803))) (node (node (lf 319523) (lf 7896071241543333707806) (lf 319523) (lf 319523)) (node (lf 57729796874311) (lf 90170355744804) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 1044953870336065550) (lf 1941613) (lf 1941613)) (lf 3309941))) (node (node (node (lf 1597579) (lf 918841538044854318) (lf 1597579) (lf 1597579)) (node (lf 3288719405) (lf 11677581358) (lf 3288719405) (lf 3288719405)) (node (lf 16443449541) (lf 138001863278660) (lf 16443449541) (lf 16443449541)) (node (lf 66528440393833) (lf 1071946878649942052) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 95118293049477) (lf 1008918477656555596) (lf 95118293049477) (lf 95118293049477)) (node (lf 499755) (lf 9371864833728054919240) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 140746615554056) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3514795) (lf 1044943972181000230) (lf 3514795) (lf 3514795))) (node (node (lf 118208171532423) (lf 900805692616146972) (lf 118208171532423) (lf 118208171532423)) (node (lf 1441187619047702576) (lf 85221547048972) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693637) (lf 8707754992490189996044) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 129756869099628) (lf 3211591) (lf 3211591))) (node (node (lf 1026915284114751620) (lf 9371909846634584522782) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 1130534359360454692) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943791) (lf 882786895388868628) (lf 16040943791) (lf 16040943791)) (lf 3506559))) (node (node (node (lf 11074117765) (lf 963869287243235380) (lf 11074117765) (lf 11074117765)) (node (lf 64324987297813) (lf 918833285265195060) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 1130533262130511942) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641107641) (lf 1044936279626416164) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10671480967) (lf 15033720928) (lf 10671480967) (lf 10671480967)) (node (lf 2056383) (lf 15033172046) (lf 2056383) (lf 2056383)) (node (lf 6376054863) (lf 972886380290555912) (lf 6376054863) (lf 6376054863)) (node (lf 3473693) (lf 127555697705008) (lf 3473693) (lf 3473693))) (node (node (lf 1302683) (lf 6420241643651337650206) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 1130512367651176462) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 7231862345302922264590) (lf 7986815079) (lf 7986815079)) (node (lf 3342675) (lf 1153049061109858372) (lf 3342675) (lf 3342675))) (node (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 127553751547942) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986913395) (lf 1044953870738718740) (lf 7986913395) (lf 7986913395)) (lf 10940022812))) (node (node (node (lf 13355786375) (lf 12215148598) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759972) (lf 918834384776822838) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272279) (lf 130856380489838) (lf 15101272279) (lf 15101272279)) (node (lf 14093884496544902529118) (lf 1044925280483409956) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013707411) (lf 86871887822876) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 101165472743432) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 6051207673089068548108) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506473) (lf 127550328799280) (lf 3506473) (lf 3506473))) (node (node (lf 10551960982613777399830) (lf 9371729702649489375262) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 47834058006599) (lf 1130531059751780372) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121032805) (lf 140747018207246) (lf 8121032805) (lf 8121032805)) (node (lf 3539297) (lf 140753326932048) (lf 3539297) (lf 3539297))) (node (node (lf 90673421238059478307651620) (lf 117659287601196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097415308) (lf 16844980272) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1117027414004498612) (lf 101165136478230) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 86866653634590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987276527599660) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 9150449847353957941294) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256791060552) (lf 14497022107) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 135805995245751) (lf 140751985098774) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 42333143932933) (lf 109956397858883) (lf 42333143932933) (lf 42333143932933)) (node (lf 1107989974287310998) (lf 1116998268757852224) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1810635) (lf 738665111048454152) (lf 1810635) (lf 1810635)) (node (lf 1157564758855778496) (lf 135247849455654) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 5838659603) (lf 98966515908636) (lf 5838659603) (lf 5838659603)) (node (lf 17114341567) (lf 1130484879725854732) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 140746883989516) (lf 1892547) (lf 1892547)) (node (lf 3408193) (lf 108863999836230) (lf 3408193) (lf 3408193))) (node (node (lf 1400995) (lf 9150485867354883948574) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 882795697320525860) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676941) (lf 1153052356020912142) (lf 15906676941) (lf 15906676941)) (lf 3408249))) (node (node (node (lf 1089541) (lf 1008901984982138926) (lf 1089541) (lf 1089541)) (node (lf 1369129474381430828) (lf 9371909855430677545006) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14832672917) (lf 1130531062973005892) (lf 14832672917) (lf 14832672917)) (node (lf 136905775554793) (lf 891802890870849572) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1171471) (lf 1144026466477916236) (lf 1171471) (lf 1171471)) (node (lf 516123) (lf 139651399532616) (lf 516123) (lf 516123)) (node (lf 6241755165) (lf 1044936277747367944) (lf 6241755165) (lf 6241755165)) (node (lf 3195149) (lf 17180524582) (lf 3195149) (lf 3195149))) (node (node (lf 963857191810515078) (lf 9150503880653881835548) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 141300197744825) (lf 1130533258238197772) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778560549) (lf 1062926485121794060) (lf 6778560549) (lf 6778560549)) (node (lf 3375433) (lf 891820483728162884) (lf 3375433) (lf 3375433))) (node (node (lf 88859811120685952352403462) (lf 6641611587432091074604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972888033719779464) (lf 10402267174) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140203773485231) (lf 891813891221798932) (lf 140203773485231) (lf 140203773485231)) (lf 774708756574732316))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740197) (lf 12080234548) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248573974) (lf 1130538759688732742) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136904835801273) (lf 882795692287361060) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 96217938911367) (lf 16644595832) (lf 96217938911367) (lf 96217938911367)) (node (lf 1400987) (lf 136353804124246) (lf 1400987) (lf 1400987)) (node (lf 6375989279) (lf 1044909887320621064) (lf 6375989279) (lf 6375989279)) (node (lf 3440927) (lf 891820483057057840) (lf 3440927) (lf 3440927))) (node (node (lf 33537050976269) (lf 7527046288075924013086) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940561512800755778) (lf 1062934733740933134) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7449927719) (lf 8560027918612425900046) (lf 7449927719) (lf 7449927719)) (node (lf 3490135) (lf 1044953874094161990) (lf 3490135) (lf 3490135))) (node (node (lf 11611234443) (lf 9150449846254446313516) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 130852286480422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224480056519836713138) (lf 738672805482364950) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1144021518205829148))) (node (node (node (lf 891795199122014343) (lf 900827140743299136) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 9002857885867424645268) (lf 963870381587415094) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930391) (lf 1099005862830047336) (lf 136904298930391) (lf 136904298930391)) (node (lf 141304358953199) (lf 1107975676206120996) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1946329107) (lf 7379472334386467536924) (lf 1946329107) (lf 1946329107)) (node (lf 12684992669) (lf 891797947497889800) (lf 12684992669) (lf 12684992669)) (node (lf 17248821471) (lf 738667307924226060) (lf 17248821471) (lf 17248821471)) (node (lf 3457327) (lf 127557845188656) (lf 3457327) (lf 3457327))) (node (node (lf 14966579351) (lf 810734799580200990) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 85222217875478) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257865) (lf 7305793436785970806798) (lf 15638257865) (lf 15638257865)) (node (lf 3211625) (lf 140753059381352) (lf 3211625) (lf 3211625))) (node (node (lf 130303739076749) (lf 6715425586424339398702) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232238784527) (lf 138004279394352) (lf 52232238784527) (lf 52232238784527)) (node (lf 69827109511223) (lf 1107967979624464406) (lf 69827109511223) (lf 69827109511223)) (lf 10603749406)))) (node (node (node (node (lf 1335429) (lf 1144008874291871788) (lf 1335429) (lf 1335429)) (node (lf 91277957943849737030778894) (lf 900815588220796974) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728659) (lf 138004682702958) (lf 1728659) (lf 1728659)) (node (lf 135805189939383) (lf 90163175014436) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11610988683) (lf 1117002671837872200) (lf 11610988683) (lf 11610988683)) (node (lf 136902151184567) (lf 117660629778496) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827019) (lf 101164196872200) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 127555697704998) (lf 3219847) (lf 3219847))) (node (node (lf 5838921751) (lf 9371765730346996776988) (lf 5838921751) (lf 5838921751)) (node (lf 12819226783) (lf 137998104838156) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 1062950676525318156) (lf 1925283) (lf 1925283)) (node (lf 3522881) (lf 1107994372333289542) (lf 3522881) (lf 3522881))) (node (node (lf 55528894341157) (lf 9150503881753393463326) (lf 55528894341157) (lf 55528894341157)) (node (lf 99135754491495030974873608) (lf 891802894427799588) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1957999) (lf 828752501322055700) (lf 1957999) (lf 1957999)) (lf 3539321))) (node (node (node (lf 2483200005) (lf 13087653934) (lf 2483200005) (lf 2483200005)) (node (lf 92487031301390908245950482) (lf 7527091336166825705524) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098999269854691476) (lf 140750642962500) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 136905775456473) (lf 1062939679261065252) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 43433863667727) (lf 1335374) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564861) (lf 1144026463994495052) (lf 1564861) (lf 1564861)) (node (lf 1810637) (lf 1107986672530669576) (lf 1810637) (lf 1810637)) (node (lf 3244303) (lf 1062977062656868390) (lf 3244303) (lf 3244303))) (node (node (lf 1543675913) (lf 10469621788) (lf 1543675913) (lf 1543675913)) (node (lf 17248559293) (lf 137998239055886) (lf 17248559293) (lf 17248559293)) (node (lf 15638241445) (lf 140751985016844) (lf 15638241445) (lf 15638241445)) (node (lf 3457357) (lf 1153030369411907652) (lf 3457357) (lf 3457357))) (node (node (lf 3288653833) (lf 95669054717996) (lf 3288653833) (lf 3288653833)) (node (lf 5302231115) (lf 107762541953062) (lf 5302231115) (lf 5302231115)) (node (lf 17248936173) (lf 140749837598740) (lf 17248936173) (lf 17248936173)) (lf 819744752848519196))) (node (node (node (lf 1543626759) (lf 878307492667850806) (lf 1543626759) (lf 1543626759)) (node (lf 103916265447573) (lf 123157382692916) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976533143) (lf 16846094416) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302006923448) (lf 891802891542118436) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1171593) (lf 17047249022) (lf 1171593) (lf 1171593)) (node (lf 1548349) (lf 139654620758136) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 1071975467697684488) (lf 17114587351) (lf 17114587351)) (node (lf 3178789) (lf 1062957271447273520) (lf 3178789) (lf 3178789))) (node (node (lf 10478164998020038606868) (lf 94568603549726) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13758963909) (lf 738675560972320788) (lf 13758963909) (lf 13758963909)) (node (lf 16040927463) (lf 9076536752677232869390) (lf 16040927463) (lf 16040927463)) (node (lf 3490139) (lf 1153049061244076102) (lf 3490139) (lf 3490139))) (node (node (lf 15771984011) (lf 7896107278036934131756) (lf 15771984011) (lf 15771984011)) (node (lf 130306960629957) (lf 17181925414) (lf 130306960629957) (lf 130306960629957)) (node (lf 13724918087124272316468) (lf 8560027923010472411158) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 810737553727979550))) (node (node (node (lf 598025) (lf 963877535526600768) (lf 598025) (lf 598025)) (node (lf 11437512784544503578646) (lf 9371909859828724056118) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885001) (lf 140754334629998) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099733975230) (lf 1071975469576732708) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 29139004465157) (lf 8264916049926136627228) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362592303) (lf 118757658787848) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942040) (lf 738667310071709708) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309875) (lf 1062977062656868400) (lf 3309875) (lf 3309875))) (node (node (lf 12953313437) (lf 7527091324072197799966) (lf 12953313437) (lf 12953313437)) (node (lf 963880284776317062) (lf 138003206029334) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1117020816129425608) (lf 891790796914212878) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342701) (lf 1153056760509939822) (lf 3342701) (lf 3342701))) (node (node (lf 1062952877763674252) (lf 98967723868206) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929465414) (lf 138004682096688) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 113039213253971786519593014) (lf 118759605059606) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 783720904101576748)))) (node (node (node (node (lf 1335431) (lf 864786796906020910) (lf 1335431) (lf 1335431)) (node (lf 130853629149326) (lf 112161863598126) (lf 130853629149326) (lf 130853629149326)) (node (lf 14564352149) (lf 17181376667) (lf 14564352149) (lf 14564352149)) (node (lf 9150697582724241866934) (lf 90165322498084) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13758472325) (lf 1144024269602144328) (lf 13758472325) (lf 13758472325)) (node (lf 136352328261814) (lf 136352327729216) (lf 136352328261814) (lf 136352328261814)) (node (lf 2056403) (lf 101164196954120) (lf 2056403) (lf 2056403)) (node (lf 3326211) (lf 1044942872669356070) (lf 3326211) (lf 3326211))) (node (node (lf 100615985488019) (lf 9150449837458353291292) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581121) (lf 138001058463756) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 8707745985290935238668) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 129754720993360) (lf 3227973) (lf 3227973))) (node (node (lf 125905692565637) (lf 1116979577060179998) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906183) (lf 1130531060825522212) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826438291503) (lf 81367081992212) (lf 69826438291503) (lf 69826438291503)) (lf 3359103))) (node (node (node (lf 10000343173) (lf 864790095440904244) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 9150449850652492824628) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 138003206422598) (lf 1761367) (lf 1761367)) (node (lf 141303956283609) (lf 882806693040783396) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9961593105864873598986) (lf 1117010366271782998) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 2056381) (lf 136353133035596) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 972885280778911752) (lf 6510338135) (lf 6510338135)) (node (lf 3490073) (lf 107764488110128) (lf 3490073) (lf 3490073))) (node (node (lf 18790645768) (lf 9371909845535072895004) (lf 18790645768) (lf 18790645768)) (node (lf 581699) (lf 138001058480142) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1153003977508569102) (lf 16443547845) (lf 16443547845)) (node (lf 3211601) (lf 140750642348100) (lf 3211601) (lf 3211601))) (node (node (lf 7046832165) (lf 7896017206044386557996) (lf 7046832165) (lf 7046832165)) (node (lf 1053954476615417994) (lf 10402529318) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15973843176) (lf 8560181044298291658772) (lf 15973843176) (lf 15973843176)) (lf 107212853329948))) (node (node (node (lf 4764917767) (lf 963870381587324982) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025301) (lf 105565330604086) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 17181139024) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089211) (lf 8781541981979301953572) (lf 2089211) (lf 2089211))) (node (node (lf 1543675923) (lf 7526983236581629083676) (lf 1543675923) (lf 1543675923)) (node (lf 4094074925) (lf 85221278269448) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 1152999579327774732) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 1044943972181000240) (lf 3211559) (lf 3211559))) (node (node (lf 8117414155484147122316) (lf 783713201815928862) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15369609413) (lf 101165002874900) (lf 15369609413) (lf 15369609413)) (node (lf 16040911047) (lf 101164599607310) (lf 16040911047) (lf 16040911047)) (node (lf 3440993) (lf 129756868477008) (lf 3440993) (lf 3440993))) (node (node (lf 26941055082509) (lf 9371864818334892130348) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 138001863180336) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712114405) (lf 101165136396310) (lf 16712114405) (lf 16712114405)) (lf 900809546275553310))) (node (node (node (lf 1006739467) (lf 12885450816) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669491) (lf 139650191573046) (lf 135802102669491) (lf 135802102669491)) (node (lf 761939) (lf 7305550239107557474312) (lf 761939) (lf 761939)) (node (lf 141304358969569) (lf 1153049058962374692) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 99516339626117) (lf 6715398554930970476572) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309023) (lf 1062934733338279944) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 76969035481100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 140753863868464) (lf 3359031) (lf 3359031))) (node (node (lf 1843357) (lf 100066161770526) (lf 1843357) (lf 1843357)) (node (lf 1646665) (lf 140747555692566) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 118756785913870) (lf 15906726091) (lf 15906726091)) (lf 3309935)) (node (node (lf 26941189349415) (lf 819750794927980590) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523156041) (lf 138005219033136) (lf 44535523156041) (lf 44535523156041)) (node (lf 140204444672231) (lf 8707745990788493377558) (lf 140204444672231) (lf 140204444672231)) (lf 864785697394393132))))) (node (node (node (node (node (lf 155653) (lf 963864884029186092) (lf 155653) (lf 155653)) (node (lf 61026049810471) (lf 7527136368864564609070) (lf 61026049810471) (lf 61026049810471)) (node (lf 1513254010252525640) (lf 138001998348358) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 136905775308983) (lf 1044917583902015510) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1155085) (lf 918844288233209928) (lf 1155085) (lf 1155085)) (node (lf 1107989974287311026) (lf 112163071557696) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 104576584825608356753915930) (lf 1153003977105915912) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249018081) (lf 127550328537126) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 9150368772665060474908) (lf 1237015) (lf 1237015)) (node (lf 12953575607) (lf 140754333794312) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 118756651433996) (lf 1876131) (lf 1876131)) (node (lf 3506491) (lf 1044942878038360132) (lf 3506491) (lf 3506491))) (node (node (lf 352291) (lf 8265006123018195828766) (lf 352291) (lf 352291)) (node (lf 44535120453641) (lf 137999715532836) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429720636300764741676) (lf 1071975468100337678) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3162487))) (node (node (node (lf 1335443) (lf 95668451000366) (lf 1335443) (lf 1335443)) (node (lf 35737416622125) (lf 1144009971320078382) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564237461) (lf 118760410406980) (lf 14564237461) (lf 14564237461)) (node (lf 206716307161192) (lf 140748494520356) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 112711552835717) (lf 13691543628) (lf 112711552835717) (lf 112711552835717)) (node (lf 499739) (lf 963880277192065096) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 882806691161735176) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 127550328799270) (lf 3547567) (lf 3547567))) (node (node (lf 118209782210711) (lf 109961632350236) (lf 118209782210711) (lf 118209782210711)) (node (lf 175926223028272) (lf 1044920335097200652) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693605) (lf 1153030365653811212) (lf 7315693605) (lf 7315693605)) (node (lf 3227975) (lf 135254427238518) (lf 3227975) (lf 3227975))) (node (node (lf 1026919682161262724) (lf 123155906297886) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595131529) (lf 1130538757407031332) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718439) (lf 891794094777827348) (lf 17114718439) (lf 17114718439)) (lf 3539327))) (node (node (node (lf 13221601413) (lf 1116999922052169780) (lf 13221601413) (lf 13221601413)) (node (lf 11363464594523139899412) (lf 112162266251316) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12618104422856248672326) (lf 1071965573368102982) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303956185305) (lf 1062950678135930916) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11745222791) (lf 15033172035) (lf 11745222791) (lf 11745222791)) (node (lf 1466539) (lf 16643981390) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 8560181037701221892104) (lf 8523604055) (lf 8523604055)) (node (lf 3490077) (lf 129754720993328) (lf 3490077) (lf 3490077))) (node (node (lf 1269907) (lf 6641602572536254922782) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 118757658837006) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 7305649321597894688782) (lf 7047274567) (lf 7047274567)) (node (lf 3359063) (lf 118760544010310) (lf 3359063) (lf 3359063))) (node (node (lf 3154485291) (lf 9371765739143089799212) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 138004279394342) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896979) (lf 1062968269248233492) (lf 7986896979) (lf 7986896979)) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 12214362166) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759956) (lf 7896125297933001785398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 1062977065811017832) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902398014) (lf 1062939679261327396) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161207443) (lf 9371657643955939688476) (lf 14161207443) (lf 14161207443)) (node (lf 12953559197) (lf 138001058430984) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818512) (lf 675616913140924428) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260715) (lf 129749620490288) (lf 3260715) (lf 3260715))) (node (node (lf 10551960982613777399822) (lf 6715425577628246376478) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98530627489893313900199942) (lf 1062934734143586324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032777) (lf 891813890819145742) (lf 8121032777) (lf 8121032777)) (node (lf 3162467) (lf 140753998102608) (lf 3162467) (lf 3162467))) (node (node (lf 130303739125925) (lf 9371909854331165917228) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523139599) (lf 14496784432) (lf 44535523139599) (lf 44535523139599)) (node (lf 2023543) (lf 882787994900496406) (lf 2023543) (lf 2023543)) (lf 107212987547678)))) (node (node (node (node (lf 1106053) (lf 11544059948) (lf 1106053) (lf 1106053)) (node (lf 91276186993368266130636814) (lf 105564793733166) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12470512451469747699730) (lf 16846094520) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140204310323415) (lf 1153049058022850582) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 42334217805837) (lf 109964249645128) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974220161174) (lf 12885540928) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056413) (lf 972867688592605192) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 17180262438) (lf 3162371) (lf 3162371))) (node (node (lf 2080563207) (lf 7527091322972686172188) (lf 2080563207) (lf 2080563207)) (node (lf 12819292335) (lf 738675560435449868) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 882806691430170636) (lf 1892515) (lf 1892515)) (node (lf 3440961) (lf 118760544862278) (lf 3440961) (lf 3440961))) (node (node (lf 1466531) (lf 109961766567966) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 1130511269615927332) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 972859992816402452) (lf 15906676909) (lf 15906676909)) (lf 3424633))) (node (node (node (lf 4630585349) (lf 1116988376039227438) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 9150593962542034059310) (lf 1466419) (lf 1466419)) (node (lf 16443285653) (lf 1062957274601717828) (lf 16443285653) (lf 16443285653)) (node (lf 136905775554745) (lf 90165322580004) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 25840603750411) (lf 1144026468625399884) (lf 25840603750411) (lf 25840603750411)) (node (lf 1007679) (lf 963882476215320652) (lf 1007679) (lf 1007679)) (node (lf 1843421) (lf 1062950676256882696) (lf 1843421) (lf 1843421)) (node (lf 3244301) (lf 127557845188646) (lf 3244301) (lf 3244301))) (node (node (lf 963870386419851410) (lf 112160655638556) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17248559295) (lf 140754333827084) (lf 17248559295) (lf 17248559295)) (node (lf 15906709733) (lf 140746884251660) (lf 15906709733) (lf 15906709733)) (node (lf 3457353) (lf 972886384317087812) (lf 3457353) (lf 3457353))) (node (node (lf 3288653861) (lf 7527055302971760164908) (lf 3288653861) (lf 3288653861)) (node (lf 1044945627757707400) (lf 16844718118) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203773452463) (lf 101165002522644) (lf 140203773452463) (lf 140203773452463)) (lf 783715955829489692))) (node (node (node (lf 1105927) (lf 1144013272338382900) (lf 1105927) (lf 1105927)) (node (lf 101716973740181) (lf 1144013269854961716) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 140750777180230) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360920) (lf 972885282657959972) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 783713206178758790) (lf 1144050655733727352) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056363) (lf 139652339056726) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 140746615816200) (lf 8523603999) (lf 8523603999)) (node (lf 3473695) (lf 107757508788272) (lf 3473695) (lf 3473695))) (node (node (lf 51129237020685) (lf 774706002561171486) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681079912863791333380) (lf 1071941932995690510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 8707601871202370748430) (lf 7986798663) (lf 7986798663)) (node (lf 3539287) (lf 1062968272603676742) (lf 3539287) (lf 3539287))) (node (node (lf 15772000427) (lf 105564659515436) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 138004682096678) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007157) (lf 7305649325995941199894) (lf 2007157) (lf 2007157)) (lf 774708756708950046))) (node (node (node (lf 1122313) (lf 918841539252813888) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 12214452278) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 1130538761970434152) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304358953183) (lf 140748494864420) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 29139004465171) (lf 7527046286976412385308) (lf 29139004465171) (lf 29139004465171)) (node (lf 864795044384964764) (lf 1130512367248523272) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101305049) (lf 828752500785184780) (lf 15101305049) (lf 15101305049)) (node (lf 3506479) (lf 129756868476976) (lf 3506479) (lf 3506479))) (node (node (lf 12819095695) (lf 7896017198347805163550) (lf 12819095695) (lf 12819095695)) (node (lf 127008023060679) (lf 101165472858134) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016101) (lf 8560172033800502018062) (lf 16712016101) (lf 16712016101)) (node (lf 3195245) (lf 1071986468182671468) (lf 3195245) (lf 3195245))) (node (node (lf 846771849111306380) (lf 7527082325669036064814) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028331806735) (lf 129752774836272) (lf 61028331806735) (lf 61028331806735)) (node (lf 66528440148023) (lf 140747555078166) (lf 66528440148023) (lf 66528440148023)) (lf 13087522846)))) (node (node (node (node (lf 1597573) (lf 810743601377476654) (lf 1597573) (lf 1597573)) (node (lf 131403384971407) (lf 8265042160611307880494) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 134152767889524) (lf 16309215443) (lf 16309215443)) (node (lf 9372063017957968363734) (lf 101166075920420) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 13758472331) (lf 13422362691) (lf 13758472331) (lf 13758472331)) (node (lf 136902151184565) (lf 9371909865326282195008) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056415) (lf 74772159709192) (lf 2056415) (lf 2056415)) (node (lf 3227907) (lf 129754720993318) (lf 3227907) (lf 3227907))) (node (node (lf 47830836371475) (lf 7527136358968959959068) (lf 47830836371475) (lf 47830836371475)) (node (lf 17114325167) (lf 85221546786828) (lf 17114325167) (lf 17114325167)) (node (lf 1990851) (lf 7305793435686459179020) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 140750777417798) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044026257412) (lf 112160789856286) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 119310502125765) (lf 1130512369127571492) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438324303) (lf 7305649324896429572116) (lf 69826438324303) (lf 69826438324303)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 1144009973803499566) (lf 4630683653) (lf 4630683653)) (node (lf 12282405043) (lf 100067638165556) (lf 12282405043) (lf 12282405043)) (node (lf 1098997070428668052) (lf 140754334285892) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 136905775456441) (lf 1098968476816900132) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9961448981879698046982) (lf 639043) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1548467) (lf 117661435084876) (lf 1548467) (lf 1548467)) (node (lf 1810589) (lf 140749837500424) (lf 1810589) (lf 1810589)) (node (lf 3326223) (lf 140753058463782) (lf 3326223) (lf 3326223))) (node (node (lf 153933104447496) (lf 1144000075715428380) (lf 153933104447496) (lf 153933104447496)) (node (lf 17248559289) (lf 85221681004558) (lf 17248559289) (lf 17248559289)) (node (lf 16443613413) (lf 1153049057351761932) (lf 16443613413) (lf 16443613413)) (node (lf 3359055) (lf 118760409792580) (lf 3359055) (lf 3359055))) (node (node (lf 7046832167) (lf 6715425585324827770924) (lf 7046832167) (lf 7046832167)) (node (lf 15772262603) (lf 138001863180326) (lf 15772262603) (lf 15772262603)) (node (lf 17248936169) (lf 7305793440084505690132) (lf 17248936169) (lf 17248936169)) (lf 864780749122306076))) (node (node (node (lf 2617368583) (lf 900827140072210486) (lf 2617368583) (lf 2617368583)) (node (lf 134702859493557) (lf 139650057355316) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116066455) (lf 127553751547984) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854496202495295672) (lf 972886382169604132) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1155209) (lf 6346391615862070296604) (lf 1155209) (lf 1155209)) (node (lf 4362575925) (lf 698134917183275016) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 140751984984072) (lf 14967038111) (lf 14967038111)) (node (lf 3309861) (lf 140750642249776) (lf 3309861) (lf 3309861))) (node (node (lf 10478164998020038606860) (lf 9371720695450234617886) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125907840344261) (lf 85222083575828) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 78070694592526) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 1153052359779008582) (lf 3318163) (lf 3318163))) (node (node (lf 8633859947400709554314) (lf 8265060173910305767468) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 12349300784) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712114419) (lf 9076536757075279380502) (lf 16712114419) (lf 16712114419)) (lf 878300893987373086))) (node (node (node (lf 13490004103) (lf 1008911880586788928) (lf 13490004103) (lf 13490004103)) (node (lf 11437512780695877238806) (lf 9150593966940080570422) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930377) (lf 630578717843881992) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445881521099197104318) (lf 1108004266595762212) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99516339626131) (lf 9150359765465805717532) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362592287) (lf 138003205914632) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 972867688861040652) (lf 843877) (lf 843877)) (node (lf 3375413) (lf 1099005860212703280) (lf 3375413) (lf 3375413))) (node (node (lf 1581215) (lf 819741998834958366) (lf 1581215) (lf 1581215)) (node (lf 1035937878814244998) (lf 1044920335768289302) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449976939) (lf 972886380693209102) (lf 7449976939) (lf 7449976939)) (lf 3162479)) (node (node (lf 8707709974640019669132) (lf 9371756733043346669614) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100948774286038799349235726) (lf 134150821412912) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140204444672243) (lf 7305793441184017317910) (lf 140204444672243) (lf 140204444672243)) (lf 810742501865848876)))) (node (node (node (node (lf 1597575) (lf 878307492130979886) (lf 1597575) (lf 1597575)) (node (lf 1071961176664260750) (lf 9371864819434403758126) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443400389) (lf 891820488761327684) (lf 16443400389) (lf 16443400389)) (node (lf 9372063017957162926262) (lf 118758261964836) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11611119757) (lf 112161125417036) (lf 11611119757) (lf 11611119757)) (node (lf 136352328261812) (lf 9372062987713613070400) (lf 136352328261812) (lf 136352328261812)) (node (lf 1728667) (lf 74772159791112) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 1062957271447273510) (lf 3350935) (lf 3350935))) (node (node (lf 118208171532435) (lf 105563585773596) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702576) (lf 882790748511567884) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315726437) (lf 1153029266142167052) (lf 7315726437) (lf 7315726437)) (node (lf 3293509) (lf 130854232637520) (lf 3293509) (lf 3293509))) (node (node (lf 125906229436549) (lf 10603839518) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502125705) (lf 1062939682415673380) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438094895) (lf 101165002178580) (lf 69826438094895) (lf 69826438094895)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 900827139937992756) (lf 11074084997) (lf 11074084997)) (node (lf 16308953267) (lf 105565196386356) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003847) (lf 1044943975603830854) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283577) (lf 891813892295540772) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9961593105864873598982) (lf 14362632278) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1564851) (lf 139651667968076) (lf 1564851) (lf 1564851)) (node (lf 6510338127) (lf 8560172030501967134728) (lf 6510338127) (lf 6510338127)) (node (lf 3375389) (lf 108863999754288) (lf 3375389) (lf 3375389))) (node (node (lf 237595) (lf 123155772080156) (lf 237595) (lf 237595)) (node (lf 614467) (lf 882790748645785614) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 738668406764765198) (lf 16443547813) (lf 16443547813)) (node (lf 3244369) (lf 1044953873959944260) (lf 3244369) (lf 3244369))) (node (node (lf 7046733833) (lf 98967589650476) (lf 7046733833) (lf 7046733833)) (node (lf 1679437) (lf 16844980262) (lf 1679437) (lf 1679437)) (node (lf 17181819116) (lf 118757188567060) (lf 17181819116) (lf 17181819116)) (lf 963859940924637212))) (node (node (node (lf 4765048839) (lf 1116992774085738550) (lf 4765048839) (lf 4765048839)) (node (lf 103915996881045) (lf 9371810780636921724982) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 17181925456) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056435) (lf 9076689887159191650340) (lf 2056435) (lf 2056435))) (node (node (lf 3422724115) (lf 711654508266242076) (lf 3422724115) (lf 3422724115)) (node (lf 4094074909) (lf 137997836402696) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348688) (lf 828743704692031500) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227943) (lf 1062958370958917680) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 7895990176750040891422) (lf 1302559) (lf 1302559)) (node (lf 13758931077) (lf 138001058529300) (lf 13758931077) (lf 13758931077)) (node (lf 16577781959) (lf 891790796242944014) (lf 16577781959) (lf 16577781959)) (node (lf 3473761) (lf 130856380121168) (lf 3473761) (lf 3473761))) (node (node (lf 59926672416805) (lf 963864884029276204) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062962225558880396) (lf 108862053597232) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905641205941) (lf 882787994900414486) (lf 136905641205941) (lf 136905641205941)) (lf 900827138461597726))) (node (node (node (lf 2885787659) (lf 13087801408) (lf 2885787659) (lf 2885787659)) (node (lf 105015777091735) (lf 8265042170506912530496) (lf 105015777091735) (lf 105015777091735)) (node (lf 761931) (lf 666607514191822856) (lf 761931) (lf 761931)) (node (lf 141304358969537) (lf 1153055656032239652) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10537312389) (lf 7084333436405832597532) (lf 10537312389) (lf 10537312389)) (node (lf 8523341879) (lf 1130534357481406472) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 76971182964748) (lf 1892581) (lf 1892581)) (node (lf 3408183) (lf 140753998102576) (lf 3408183) (lf 3408183))) (node (node (lf 1843393) (lf 9371765731446508404766) (lf 1843393) (lf 1843393)) (node (lf 44535120453701) (lf 140754333909014) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 1044913185855504398) (lf 15906726059) (lf 15906726059)) (lf 3342703)) (node (node (lf 26941189316623) (lf 7896026214343152943150) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 17181138992) (lf 53331750412365) (lf 53331750412365)) (node (lf 140204444672215) (lf 1153029266813255702) (lf 140204444672215) (lf 140204444672215)) (lf 918828892922937388))))) (node (node (node (node (node (lf 90119) (lf 1008900885470511148) (lf 90119) (lf 90119)) (node (lf 61026049810447) (lf 864786791201767470) (lf 61026049810447) (lf 61026049810447)) (node (lf 1513262256791076940) (lf 12349300816) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 140204310421719) (lf 1062931982679932950) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 24740957888523) (lf 109956397858851) (lf 24740957888523) (lf 24740957888523)) (node (lf 9076653869361651925142) (lf 9371864829330008408128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 738665108900970504) (lf 1827037) (lf 1827037)) (node (lf 17249018049) (lf 129749620228134) (lf 17249018049) (lf 17249018049))) (node (node (lf 2080563219) (lf 95667980976156) (lf 2080563219) (lf 2080563219)) (node (lf 12953575599) (lf 698136016963354636) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1044912086343614476) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 1062957276547874884) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 9150449838557864919070) (lf 417827) (lf 417827)) (node (lf 57729259986953) (lf 101166076878884) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726093) (lf 140751985033230) (lf 15906726093) (lf 15906726093)) (lf 3252619))) (node (node (node (lf 1597587) (lf 107214061289518) (lf 1597587) (lf 1597587)) (node (lf 4362477615) (lf 9150548926545760272430) (lf 4362477615) (lf 4362477615)) (node (lf 16443449493) (lf 138003206406212) (lf 16443449493) (lf 16443449493)) (node (lf 206716307144808) (lf 101166076002340) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 112711552966797) (lf 13690830915) (lf 112711552966797) (lf 112711552966797)) (node (lf 1007677) (lf 117661166649416) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 891813890416492552) (lf 6510321741) (lf 6510321741)) (node (lf 3383707) (lf 129749620490278) (lf 3383707) (lf 3383707))) (node (node (lf 118209782145159) (lf 918820091125661724) (lf 118209782145159) (lf 118209782145159)) (node (lf 175926223011888) (lf 1130531059214909452) (lf 175926223011888) (lf 175926223011888)) (node (lf 7852564549) (lf 118756651696140) (lf 7852564549) (lf 7852564549)) (node (lf 3293511) (lf 17181638840) (lf 3293511) (lf 3293511))) (node (node (lf 8412526040113556504708) (lf 136350046027806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668906121) (lf 140748495478820) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911023) (lf 1044916484390125588) (lf 16040911023) (lf 16040911023)) (lf 734173611149213724))) (node (node (node (lf 11074183301) (lf 12080930868) (lf 11074183301) (lf 11074183301)) (node (lf 11363716799950764785684) (lf 9371864822732938641460) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12617996332616565440534) (lf 1130534361642156102) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303956185273) (lf 140749837729828) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11745353871) (lf 15033983072) (lf 11745353871) (lf 11745353871)) (node (lf 1466523) (lf 17046683726) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 1153030365385375752) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 130854232637488) (lf 3359007) (lf 3359007))) (node (node (lf 1269899) (lf 7084324430306089467934) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 1044920335231418382) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 738668409583337486) (lf 7047274535) (lf 7047274535)) (node (lf 3408215) (lf 1044943972181082182) (lf 3408215) (lf 3408215))) (node (node (lf 90068884478223274941366282) (lf 7379562415175108132908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947140) (lf 129752774836262) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577896691) (lf 140751985082388) (lf 16577896691) (lf 16577896691)) (lf 13087506460))) (node (node (node (lf 13355835527) (lf 13087719478) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 112162400469046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885015) (lf 1130533264412213352) (lf 16711885015) (lf 16711885015)) (node (lf 14093884496544365527102) (lf 1071946878650286116) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7748434236364146507923) (lf 6715389547731715719196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058221) (lf 882790748243132424) (lf 12685058221) (lf 12685058221)) (node (lf 193520556802128) (lf 1153003977374351372) (lf 193520556802128) (lf 193520556802128)) (node (lf 3457325) (lf 130849266335792) (lf 3457325) (lf 3457325))) (node (node (lf 86441664369572064459407374) (lf 7084360459103108497438) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98531217785703672605851654) (lf 738675561106538518) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004680) (lf 101164599869454) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309923) (lf 1062977069904658536) (lf 3309923) (lf 3309923))) (node (node (lf 130303739125901) (lf 123156845821996) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028331806791) (lf 16846094384) (lf 61028331806791) (lf 61028331806791)) (node (lf 69827109511283) (lf 82468741185558) (lf 69827109511283) (lf 69827109511283)) (lf 1116982328389730334)))) (node (node (node (node (lf 1138821) (lf 11543273516) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122169894) (lf 9371810776238875213870) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761491) (lf 127555698122856) (lf 1761491) (lf 1761491)) (node (lf 140204310323383) (lf 1153051257046138902) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 9887797112474035109892) (lf 963880277192015907) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 106115288719541) (lf 1144019866924728384) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 1153011673687425032) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 107764488110118) (lf 3187075) (lf 3187075))) (node (node (lf 3691241495) (lf 7896026204447548293148) (lf 3691241495) (lf 3691241495)) (node (lf 12819292319) (lf 1130493675819008012) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 891813890684928012) (lf 1990891) (lf 1990891)) (node (lf 3473729) (lf 1044943977549987910) (lf 3473729) (lf 3473729))) (node (node (lf 3557138469) (lf 918821190637289502) (lf 3557138469) (lf 3557138469)) (node (lf 57729796874249) (lf 891802890870751259) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906480301) (lf 738671705299648532) (lf 15906480301) (lf 15906480301)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 11678277678) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 123156980039726) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854691524) (lf 1130533261996294212) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 141303956300009) (lf 118758262046756) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 43432789794827) (lf 117660831105102) (lf 43432789794827) (lf 43432789794827)) (node (lf 417835) (lf 1117004865827618892) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 1071957875511640072) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 130856380121126) (lf 3162383) (lf 3162383))) (node (node (lf 963870385950048390) (lf 9371864809538799108124) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559225) (lf 738675560569667598) (lf 12953559225) (lf 12953559225)) (node (lf 16443580645) (lf 1044953870201847820) (lf 16443580645) (lf 16443580645)) (node (lf 3375437) (lf 8560181070686570725444) (lf 3375437) (lf 3375437))) (node (node (lf 2617548809) (lf 783720898397323308) (lf 2617548809) (lf 2617548809)) (node (lf 1044953874296258696) (lf 12349300774) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1144045712696983726) (lf 118759605043220) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 878297595318222876))) (node (node (node (lf 1006706695) (lf 1144021519816441908) (lf 1006706695) (lf 1006706695)) (node (lf 99517816152213) (lf 117659824472116) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 140754334302278) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812229816) (lf 8560172045895129923620) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 9597722761) (lf 17046986878) (lf 9597722761) (lf 9597722761)) (node (lf 2056347) (lf 136354475212896) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 1044953869933412360) (lf 15101321431) (lf 15101321431)) (node (lf 3490079) (lf 118760409694256) (lf 3490079) (lf 3490079))) (node (node (lf 10478020865789331144716) (lf 7895981169550786134046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11953940559313576148996) (lf 1130534357884059662) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798631) (lf 8781388847497343172622) (lf 7986798631) (lf 7986798631)) (node (lf 3359067) (lf 1071975471858434118) (lf 3359067) (lf 3359067))) (node (node (lf 11745452171) (lf 9371810775139363586092) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 138005219033126) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528306044981) (lf 738672807629848598) (lf 66528306044981) (lf 66528306044981)) (lf 774706001822973982))) (node (node (node (lf 73735) (lf 107215269249088) (lf 73735) (lf 73735)) (node (lf 65424633159703) (lf 1144014369366589494) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272265) (lf 1130534364192292972) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099734106334) (lf 1044953871812460580) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1946329093) (lf 774704903049543708) (lf 1946329093) (lf 1946329093)) (node (lf 1564735) (lf 85221278613512) (lf 1564735) (lf 1564735)) (node (lf 17248821469) (lf 7231862344203410636812) (lf 17248821469) (lf 17248821469)) (node (lf 3244337) (lf 130856380121136) (lf 3244337) (lf 3244337))) (node (node (lf 8191210140077751713934) (lf 98966650126366) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 118210990497927) (lf 1130511268676403222) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 8707745986390446866446) (lf 15638241481) (lf 15638241481)) (node (lf 3244397) (lf 140753462034542) (lf 3244397) (lf 3244397))) (node (node (lf 1062952877763674276) (lf 810743595673223214) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197556239) (lf 138004547862576) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826975260727) (lf 891813891356016662) (lf 69826975260727) (lf 69826975260727)) (lf 1144003926154002462)))) (node (node (node (node (lf 1138823) (lf 878300895061114926) (lf 1138823) (lf 1138823)) (node (lf 104465350082702) (lf 109962840309806) (lf 104465350082702) (lf 104465350082702)) (node (lf 14430134419) (lf 138005085356148) (lf 14430134419) (lf 14430134419)) (node (lf 9372063017957968363702) (lf 882795691481808932) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 112710479093899) (lf 13423370312) (lf 112710479093899) (lf 112710479093899)) (node (lf 105565532897460) (lf 9150593972437638709312) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826971) (lf 118756382916616) (lf 1826971) (lf 1826971)) (node (lf 3260675) (lf 17181376550) (lf 3260675) (lf 3260675))) (node (node (lf 47832446984211) (lf 864776895597117468) (lf 47832446984211) (lf 47832446984211)) (node (lf 17114325151) (lf 137998104920076) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 972885281047347212) (lf 1990819) (lf 1990819)) (node (lf 3178821) (lf 14497022032) (lf 3178821) (lf 3178821))) (node (node (lf 99517413499013) (lf 9371864810638310735902) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 138003206144036) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438324271) (lf 738671708118220820) (lf 69826438324271) (lf 69826438324271)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 819754099167117364) (lf 4630814725) (lf 4630814725)) (node (lf 12148170899) (lf 7527136372163099492404) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269451923604) (lf 138001997496390) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 136905775325369) (lf 1107975676205858852) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9961593097067773902854) (lf 1597518) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1548459) (lf 9371909871923351961676) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 7305793433487435923464) (lf 14832738461) (lf 14832738461)) (node (lf 3375385) (lf 140753461166118) (lf 3375385) (lf 3375385))) (node (node (lf 18790662164) (lf 9150548916650155622428) (lf 18790662164) (lf 18790662164)) (node (lf 1153027620231151800) (lf 137998239137806) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 6051207674188580175886) (lf 15906676933) (lf 15906676933)) (node (lf 3457359) (lf 1044942872669454404) (lf 3457359) (lf 3457359))) (node (node (lf 7046750217) (lf 7084360466799689891884) (lf 7046750217) (lf 7046750217)) (node (lf 13758980235) (lf 108862053597222) (lf 13758980235) (lf 13758980235)) (node (lf 17248919785) (lf 882786896194338836) (lf 17248919785) (lf 17248919785)) (lf 900827138327379996))) (node (node (node (lf 4764852231) (lf 918841538581725238) (lf 4764852231) (lf 4764852231)) (node (lf 101716973625493) (lf 7527136373262611120182) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 138004279394384) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 8560181053094384680996) (lf 2056315) (lf 2056315))) (node (node (lf 9530605704) (lf 6420178592157042720796) (lf 9530605704) (lf 9530605704)) (node (lf 4362575917) (lf 738675560167014408) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 1153049057083326472) (lf 17114587295) (lf 17114587295)) (node (lf 3326245) (lf 108857020432432) (lf 3326245) (lf 3326245))) (node (node (lf 10537312397) (lf 6715398556030482104350) (lf 10537312397) (lf 10537312397)) (node (lf 15369576645) (lf 85222083657748) (lf 15369576645) (lf 15369576645)) (node (lf 15638257863) (lf 118756785569806) (lf 15638257863) (lf 15638257863)) (node (lf 3375457) (lf 1153056757825585222) (lf 3375457) (lf 3375457))) (node (node (lf 1417261) (lf 9150503889449974857772) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 16845832240) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905641320629) (lf 1153011674626949142) (lf 136905641320629) (lf 136905641320629)) (lf 864780749256523806))) (node (node (node (lf 13490004101) (lf 1116998271643877440) (lf 13490004101) (lf 13490004101)) (node (lf 11437512784544503480342) (lf 123157516910646) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1117015867454570696) (lf 828739306377019400) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9408965512754617893054) (lf 140751985213476) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10537312403) (lf 94568469331996) (lf 10537312403) (lf 10537312403)) (node (lf 8523358271) (lf 1044920334828765192) (lf 8523358271) (lf 8523358271)) (node (lf 876647) (lf 8560027917512914272268) (lf 876647) (lf 876647)) (node (lf 3391797) (lf 140753058463792) (lf 3391797) (lf 3391797))) (node (node (lf 1843359) (lf 7896026205547059920926) (lf 1843359) (lf 1843359)) (node (lf 8486466154191170060422) (lf 1062934734277804054) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960491) (lf 8560181040999756775438) (lf 7449960491) (lf 7449960491)) (lf 3244399)) (node (node (lf 1062952877763625100) (lf 7084369475098456277038) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100949364644900102929465358) (lf 138005084799024) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905775538391) (lf 882787995705966614) (lf 136905775538391) (lf 136905775538391)) (lf 878300894926897196)))) (node (node (node (node (lf 1204363) (lf 900815593925050414) (lf 1204363) (lf 1204363)) (node (lf 130854635823246) (lf 963865983540903982) (lf 130854635823246) (lf 130854635823246)) (node (lf 14161584277) (lf 1130512371275055172) (lf 14161584277) (lf 14161584277)) (node (lf 9372058511608756486326) (lf 1044925280483065892) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 13758603405) (lf 112163272900684) (lf 13758603405) (lf 13758603405)) (node (lf 516157) (lf 139650862661696) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 118756382998536) (lf 2056395) (lf 2056395)) (node (lf 3449251) (lf 1107993268392067110) (lf 3449251) (lf 3449251))) (node (node (lf 118209782145171) (lf 9371810766343270563868) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047702576) (lf 1130511268005314572) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 972886380558991372) (lf 7852597349) (lf 7852597349)) (node (lf 3342661) (lf 135252279214160) (lf 3342661) (lf 3342661))) (node (node (lf 810742502000967812) (lf 1144001175227056158) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128106595147913) (lf 1130533259848810532) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503516619794991923246) (lf 882786895388786708) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3408255))) (node (node (node (lf 13221568645) (lf 918841538447507508) (lf 13221568645) (lf 13221568645)) (node (lf 8929043885775664726162) (lf 9371810779537410097204) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 47834326425623) (lf 1130531063107223622) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641238745) (lf 101166076264484) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10671480971) (lf 14362001475) (lf 10671480971) (lf 10671480971)) (node (lf 1564843) (lf 14362001486) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 1153029265873731592) (lf 8523620447) (lf 8523620447)) (node (lf 3391773) (lf 12348686384) (lf 3391773) (lf 3391773))) (node (node (lf 253979) (lf 136349911810076) (lf 253979) (lf 253979)) (node (lf 680003) (lf 1130511268139532302) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 738668407435853838) (lf 15369543845) (lf 15369543845)) (node (lf 3342673) (lf 1062968272469459012) (lf 3342673) (lf 3342673))) (node (node (lf 7046832137) (lf 9371756731943835041836) (lf 7046832137) (lf 7046832137)) (node (lf 59928820162629) (lf 14496784422) (lf 59928820162629) (lf 59928820162629)) (node (lf 17181819112) (lf 1062930883168305172) (lf 17181819112) (lf 17181819112)) (lf 1008895937198424092))) (node (node (node (lf 9597689991) (lf 1116999922186387510) (lf 9597689991) (lf 9597689991)) (node (lf 134702322458773) (lf 7896107283534492270646) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 127557845606504) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056427) (lf 1153030367264423972) (lf 2056427) (lf 2056427))) (node (node (lf 5570207763) (lf 7895918118056491204636) (lf 5570207763) (lf 5570207763)) (node (lf 4094009373) (lf 85221278351368) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348688) (lf 666609716033650700) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309863) (lf 140750776483888) (lf 3309863) (lf 3309863))) (node (node (lf 10551816850382935736334) (lf 9150368773764572102686) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412634141899923931268) (lf 118757658886164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365787996358) (lf 78070694674446) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3490145) (lf 17181638736) (lf 3490145) (lf 3490145))) (node (node (lf 59926672416781) (lf 1008900880974069804) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464460) (lf 138001997414448) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712114357) (lf 1107967979624382486) (lf 16712114357) (lf 16712114357)) (lf 918823944785068062))) (node (node (node (lf 11476770955) (lf 1144019869408149568) (lf 11476770955) (lf 11476770955)) (node (lf 135802505339063) (lf 109964048269376) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007709) (lf 828743704423596040) (lf 1007709) (lf 1007709)) (node (lf 17249067233) (lf 12348424230) (lf 17249067233) (lf 17249067233))) (node (node (lf 12147990677) (lf 7527055294175667142684) (lf 12147990677) (lf 12147990677)) (node (lf 4228243487) (lf 1130537656016338952) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 882782497342357516) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 891820490707484740) (lf 3424567) (lf 3424567))) (node (node (lf 123158188507292) (lf 7527136360068471586846) (lf 123158188507292) (lf 123158188507292)) (node (lf 57729259987013) (lf 90170355662884) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 1071934784022380558) (lf 16040943819) (lf 16040943819)) (lf 3482023)) (node (node (lf 61026184060967) (lf 8264961095818015064110) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412361) (lf 17181925424) (lf 53331750412361) (lf 53331750412361)) (node (lf 140204444672183) (lf 891795194960723990) (lf 140204444672183) (lf 140204444672183)) (lf 918841537910636588))))))
set_option maxRecDepth 524288 in
private def p26191 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11561a1806908aa0dda36dc4b308650dd603183748d6b12fc7e2451b8a3640cc731451b8a360134729833b1cc640d4645806100be373c70d8d470306154435a85530aaa399c735820b07e2110c13786da8d6b38b481a8c8b1cc60d3c729837b0ae614b4732851b00be351c70d80611b9e013481281fd0aa2060c19d83f119e61ddc3be87870e0e1c9436e86b506d606ac08c80bc99e70fc43b6c5750b3d1c763cb876c8a37398c819851a8db706ac810836a8a37394c28d8e3e8d5f1e5435746918f0e1dda28dc33b069e0dec7318e2d20ae398403c8d97005600fc01c8e4b19e6146c2a085530aaa386c7338e6b03fe1a4436d8dce8e33077c29183c520811b6e069904f1a8e09b41f890508d23060c19d805b01b609bc0d586db0f2e1a4480990468a370d3c1bd8e630ae6146c2968e6503be0f1438c871d0eaa1dc42c285752049398601d80788e3314c4725851b006a0d42380c79d0e020ac21a7c34f0e32018c82b4719869e398c7298e3f20ae40b47308e1b00be351c71681fd009a01846e785510306035467990271b2e39a438c81ab04da0a6c19a8e6ca04f036c0179026a0af40d464550558b8e18521a7d0351916398c1a790538686155c1cf8374a0a3060c06a80d319e6351c03d81fd00aa06ac807d00f017110e63028288869f398c819834e886b10d42448438a0370b8c0f6434f9ca640d46458e631c7e414c8288dcf1c3601e401f8e4b0056154402e8183209e034c1368e2d1a8e07f40d586e1069e1c1c28d87290ae63fac2a9901aa0a34144829c3a71cc1414603c802b007600e46cb8cf301b6034c7168d47204e386a827d02f2015409e2a8805d03060cec03d81fd20261a6c34c86910e0e1d543cb87290dbe1ac41b481ab023202d238cc33b0db61e5c38c9027084a00c4725504d86ce02e4825c6b30e49412624c849308ad411e0698d46a06f0e9481b503d8682011481e4e69884a109c7348e4aa08b0a0414d504384a6093416850418aea1612806c55706860e6c806503f8a1614340145021a0421c9a81ec3d706bd0f561ea83cf09450d3e19d86db0f2e1c641a74e698a4e39a281dc5f50a3140e62ab8397206f14c42b950359c3606cc7165033a05a38fa818c1ff0b3d40be0ba829aa05b191c736502b8d7e1b22814c1d105a1409e212834f1c95409673385b51cd9408e7cb8722a0431d5436f501f89260f6280ec50f0b5d406e1f88e6688bf0ce4293834e88bb1174248845ea033103c22d428b80c201e2144c289057a0a2a80bc52f0c7e15ca80ac52f0c8215ca809c05300f6002a808c0b5201f1b74359c7870d6540362278376a017004400681288f0b003409547698b8e18b430d437186860dc2135c06706e9099e13582b504cd17ce09f8659097e0c0c3328f7f02c504c651e82d505ae26f2096c131003204b22a1c5ff0851147e2a1851f0b86159c3b487950f0a17ca804c1890086067a803c0e102051b9e3bf86e6a00b071410841a78a7e069a20fc41f0945400e2e385e2a00316bc2dd427f84fe3ffe13d82d09ffb0c341414ffb81c204aa7fccaad0222263a7fbc0ff04c93fd62bc85908c3b196c34546198c32142430e4ff384e61e8437fc78f0dfd3fc620885ca9fdf062c0e580289fdb006c28c4feb8aa20d9e19d83669fd30cec02e83688f031de43c04fe7846a0b42377c7870ddd3f96390873897ef2fdc3118bfa9fc70e3c1c18aec9fc3072410b431f85e60c7a7efc2f306411e3616c83208d3f1a7c3c6434d86720d32390c7950e413f7624784a107b5172632e85c89fb70ce42908389069917262e484a29fb3135c18b86749f973f2c2704fd789660d4c1ed4fd58cb6134c30886729fa704fc17d810f02c53f4609f82ff016605927e7c5710b813f3632c85e90cc53f2e1918fc98ebe1d84388408f861619d2004c4490e921b2a002c009000a0f040474fc7831200f429e825903491a4e00586930d210de603483789f8b138c3338fc38f361d5a35cc78f0d710de61a184550aba0de27e0c3150ced10a61888670883b107421484a29f7f08f41684fbd89660f7a7ddc5df0ca13ee611a82849f6f038409746778cb619da7dac3410312012c0144fb3881e128a3bac7950ee92d365a78b4d09453ec629f804b06bd3ebe3aa871c8daf155c7d240e381c60b4234ec69d0dad020e0a3808286e70d0c1b94fa586860dd24efc4c10996277a363cfa50d8d3eb62c9821c9f570fd47d4c6a10d993e9e07081289f4b1e743ab4fa381fa03dc0144fa1839208727cfc4b308613e761a183789f3712bc1ed46ad8f0e1ab27ccc67f15711cd63ce87348edf1e1c3b74f978f2e1c623a2c79d0e891cde35f87588d431a8439b474b8ec21d2a3a4c69f0e913e561718f8e8ce3196c3384f9383920862110c28d058a08827c8c18b031a0b427c7c1c903e53e3638586bf8f321afa7c5c2e703d91bde3cc86f69f130d141a384a29f0f08d4389476585b22492389c1c905ce0b42353c6a70e8a112236cc7950db11a9635287128d1f1a3c3b284fa8dd71dfc37546e98f3a1ba27c2c40f08653e0e3848f818f3a1b1a7bfc7a30d9f1d84367479b8f3a1e6a7bec2b505093dee17381ee8d8b0c8c351c79b0f3a1c22193c6a30d890c96193829f06493de609e84a905b2054a7bbc13f09820bd40b144e7876a0f62272c4e708f213927bac2f10649) (q (ReplayFast.packedGroup 6 0x1ec1b4c0d519c5045e06e87050f1e395206fc0b90d5e1ce420240dd81ba0164002834f0f3a035406f83e91fd5037e6e980531fd6037c70f8ce91c26151403d83670e4a1acc38180b7017210140888223077a3f641e189d3007e38842c6835e81bf0cec02981831ba23e1c7f887230e52043c08381110dc206ac0fe80ad1c6233ac3498369005e38a46c884251c5d016608b8d3d000a045c69b8753069e01643a187051a8a037c2a885310d2a0ef43bf864b1c9a11dc81b8d5309b6154c221875f06d63f94203477f822e35023a1cf7d1a9e018c01f8078822f1d4c002834f0f3a045c3ca80d51bae014c3c7837d07d21d0c325847702fa0a7414d826d0efe33bc714807b1c2e1d462a881fd0ea11dfe11a84230a62109472682690eab0acc14647439c2a0d3c3a9879d022e00143ca80d51bae1e3c721834f07d20cec3ca84251c72060c02981fd19da364c03d80db005e1b766c780b88d2b00fc110c53106bd045e3ce8753000a0d3c3bf822100a633dc0c18dd101aa1d546cc8feb00f607f419d83e901721acc39286dd06d606ac08b8695005e10943a14dd18a8e154472b4cf79c320e0c70f475599ee0e0c67847539a920d3c3a980051c821e743aa8dd10a62014c06a8e2f19ea01ec7268e5507d2387473a855103fa110c05c904b06d539362aa86350ae5374e6e48dd3036a372a721ce3d06fa38ea6e6ca1f023227ea6cace431c2a06d47134d8f8d661a521b4c0310a8a1e1c81183689aa312cc6a3c431172b12641ed4b9380621e1c2a28d46971f1c0c38d47538ea6018c3a08e4d071239ba445c35f0a7610ca443c3ed07d2396a3cec06306e51c1603187408db3135c0b74527876e020a1f5cb91172a128a110cdd307063732104c30d04410536162828c800b0d3c030828b002200ac01f8039000a0534095812f02ba09b4104817507d633646a18d3f0782392c69e854f0aa21d7c2a98d41202a3544293834d0e2e1b640d582270f39153e69e8e6909eb222c39243eb87d23fc402b83e919d2385c7ec807b016e1ac43598f970e4a0f961a684f506cd0826145801100c204ac0ae812f000a1d0401c8e2b1a8a33c403d826d1c3238f402a81fd050202d472e86b30a9e3f6a0a6c061000a1d04145803f069e1d4c3ca834f1cbe0df4728414b8c7e10da06fcd4506fa350a002c28b002201847ea812b110e057401d8039007e00ac1a7800501bb352c69e81b51a7d00161f483e507d6395c5c78b9319e239246ca8e1900f60ce43c3818300aa1c5c38d868d0d5e1ab406f80dd000a02d40a6814b040608243824887869e0a2c01f80391fa200ac4438d4b19b2350c1e0878712471c6c445c7030809221e030828b002204ac0ae8fd5069e00fc01c8fd1007600ac443888b02e2248c7f580571fe233a470b8d8f1c3e01ec3c380eb0d1a1c5a7f8c0571f0e1c9435980b7017a01ec0fe8cea9fd7395c70c81b51c553f460308fd09fb71b740d54fd999d20f0470b4fd580c20dca7e8c3730eff1dfc72b83891c913f361de84049f8b15141b34fb18ab60dda7becd4b070635126ccce2b070638c26a7cd4b0712350a4e3c54506ce3f94204479d99b234fc2d881f11a9a077c4e3479982fa11da3cbcf7d066d1e56278864508ed1e3e3c784770c8a397a3c7c4f11cbd1e1e1e08fda8eff0e0c1be8e4e8ef314dc1af4767805e1a4a3b0c30d05091d7e1f483e71a9d1d5672a83831cdd1d4e72a837d1c991d4680781aa8e9f09b409647439b320e0c6ca47418aae0dda39ec311043d147e311851e8e2b13147e64153827a054a0afc13f02bd059609f8164832b06040ca4155827a05520a7c13d029d054609e815086970ce41a5435186720d420b3c13f02cd058e09f816282c304fc0b041ab830606aa1b4c33b06d119a632c86688ccb196433246638cb2198a1b2c33b06c90dae19d836a8ccf196433346d18e2a1b42379c7610de51c1e3b0875e8d771d8435d469b8e0e1a6a372c7550dc91a663aa86988e4f1d5439347338efe1cca396c77f0e591be63c786f88de31e6437842b18f320ac2398c7990e6112163ce84848df71e7437d46978ef21a5a381c7870e791aae3cb86aa8d1b1e5434644fb8ece13ea242c74f09091bce3a984848de31d44242440d8e861032372c74108190ac638182b084671bcc11946978de208ca0e3c6e5038d002e34b800a8d2b1a54005468d8d1a002a34cc69900151a6e34d800a9f0f154402e83e906cd39b62ad837084d70d0c13541a78312069a735c65d1fe139a602e8fea9ccf132c7e8408f8cb6023a073c14501cd172e32e85ca83ab062c0ea466f8cb619ba339c65b0ce519d632d867487770d141dd415b8282056a0d2c189034906860c481a0834706240d145818cbe16021bbc34306ed08fe0c6823e833f06240cf416f828605ba1afc34106bd11562ae84549ccb0c447ea4e638cb63f62729c3411f61392e02b805d1a7938fe16282bf050907de207845683e307c415b81f69c5b0e647d24705890a0ac438287529c37018c7d24dcf80c6365e2ad8fa49a8f408c1b34cf38a6e40f21a7ce2d1c3606d41a74c8b861a3e1a382c7610e091b8638386e08a37156428d477d89a63f02215cf8d0639107e215841e8a3719ac30a415782ae040a1bac4ad09e50d3e731851b0aae0d0c1a7837b206a0dd4645477780d2403220dc41b0945) (ReplayFast.packedGroup 6 0x2dfa3b9c03f035a1dcc1e28bb28ee706b4292803b0aea00ac0a088ed0b0a1dcc34e819501e22d525d0cba1035a2f2a83cc48f0942051c0a28fb507c22c7401e82b9059607cc83c8ad5210706cc5885079828e050c0ef9079078a26b40668b4ca0f32b9c0d98bb2a0ef3ebc1a85075a0ee41d4594507783b6077c5ce4b4d969a08040fe8bca969b128424b848f093a2cc40ff8b4c963b0ae416581f30942123c58e8bed162a41dc1ef8b8303c22c8c1e18be0a0ef0ae416581f3028a051c83c4b1da0ee0ae416581f3028a051c58e81dd03be2c3483cc1a30312140c0144b1d85720b2c0f9907720f2123c25083e1163a2c8a840c2f506412c8e0a281470ffa1ffc0144b1d96460f0c1df8b1c96472c8c1e28c20a0f305140a38fb520f241fe83d83a520fb41f40d681b915b541f65bf81b315ad41ee83d81bb036a2dfa83dcb99035a2f0a83cc147028a0d0401485050942123c83d5077828a051c5e390770052062483c507b87be0d7a83bc2b9059607cc5e3907720f306b45ce50778a06068a83ac1dd161941ce0888160a0e309640d0506f811a0552836c5870b161462835c5370a6a10ba834c6ff0e19419e2548e1ea0cb04740918028a0c7103c2305061881e1194218505f839e08721e5c4a70795417625f8dc920b73f0c2705059897612fc54a505787620eac2ab8f9c9b930bf46e450538e6e1382828c73709c5413e2b5836d0751412e24c849308b5411e0b2903d8d8e138281acf3719960e047a3503386fa0e2c653502d8b2216ea812c57b0775087e2fe84d30ce5086e10f82bf0435408e33f90218b520c5433a42118166167410850158912116a0b3c4cd060617c40b3501386061334333500f89a6023a124c2db031e0922806c5390345059e08c86691efe059a7d6c0ab1f591bb637682109fe314e40d04feb8bfe19ca376c6cf0dd9372625f8dc887970ecc1e54fdb8b1a162428c4e51898a39427ecc2f70cc93f563a584489fa3026404980289f9b08d41324fa989260f7a7c3c4cd1ba13df624c83de9d0b1bfc3654e758b520c5410c4e5f8f36199a72ec1af1d09396e06282168f271a943c94e518bd21992724c4cb0166059a721c40f08b10fde1d983f69c83163c05081f29c6f3ea41fb4e2986061994711cf7f02c938862ce86669c3f03c40a94e1b8d3e1e8270cc3630895385e2f886649ba7044c1394dd185fa37262f586648e971d2c3d14d998aba386a6c7c53d0341354e34f86269a9f0eec2514d4d808e067a6a5c1050bca0a1a6a4c5330341350e2998d3f807a068a382c39f0e0934f60338d969a6f408c7344cef808e33ba67bc0470a7a097c0d2445388a63e721cbc531072d33be2998ce984ae069266cc0690dad2e4e295834c954b08d414349d38aae192c1cd8572872f0e5c1af405587d201524e3c53d0349223e11a830d050d221e01e80788f1f0b9c7c7478781420f723b3c53303451d3e1f489c68e5314fc0d246e18a7e068a2bec06320a50f8e03186d687bb0f7424583e28843163c2dd441b8842106a0f3c15d02fd01fe0f3857d00fd0f96182833686d300c41e0825486631384378875884ab101439d87391f2e1c841f24115846a098206fc23d1cd502f60e88518817702f400380ba81bb0954198829c80ff01fc0ea400581ba34f40028d3f1a920e9c0da8d4a81bb00141bd834f01be0fa402b80dd1c3a0e9c1d18e1f0a8a0d9c392870301aa3f6420240dd81be015c002837b069e3e1c39486e10aa203740fe81ab07d21c9435980bd021e037c02b800506f60d3c7c387290dc2154406e81fd07d21c9435980b900f604541b440dd81be0d3c002837b0e9e372c06e83a51c5203547c387230306015c1f4833b1fe233ac03d8031020e1a4a06ec00506f6037c1a78f870e521b8439286b30aa2015c1f480dd03fa02f40d58115021e374a06ec00506f6037c1a7805707d238bc1d180d501b91d3e7c387230306015c1f4833b00c203547f88ceb02ba01ec7fd812b1b2203643b341158e9e02f206fc00506f60d3c06f8e19073e018c1cc81151c3e035470b8fd919d210145c7802e86973e5c1a540df869e001406f8787110e3fac2da8e5e81bf0d3c00287871fd60e947248e2b06f6015406a8cf080ab07f402a80de8f0f0e741cf8e6f036a38ba06fc07b0782037a2b3c02f1f2e1dac29085668eff05743a9c4db02fd1d3e0ae874f03551d0e18882d08dc714742b346bb80c23fea2a7c55b1f3907062568430822f171c314851a822b0fb47ce855b1c4503767188e29172633aa02cc0f901cd00be0188786800b01641a780dd0e0a00146a28d3f022a1d7c2a980d519b200bc6a08d490c9611dc81b85b109da35340f883e303be274208ac00501ba1c146a28059069e035466c854f005f0ef41e086951a85001606e856100b20014036834f022e0cec1f48057022a372406a8ce900f6070437186bb0e8602dc35886b30e4a0d9c1b284f902161a4c017813a8e8701ec02b83e90676041c088888f06ca1c8c39286930e0600c470b8fcd0d29045608b834f07d2001402c80dd1f0e1c8c39486e10e8603547f88753154a15440c180570676110c08a8119035607f40568ceb1c6e1a4c72680310a6238a23a9c34f000a016408b83e90e8603547f88f870e521b842a88057021e06ac0fe8e268e873e1c39286b300ae0fa46e581fd0172))) (q (q (ReplayFast.packedGroup 6 0x2c1e0558ae7810a41d23bbc385071e3104632877718c12b8e266816495b7017c04349b9971e0d324d6c46f09e524862db8bfd03662f4244ece67104b3e0c190470f87da0fa462246e78dce1c3a3a7c3830e9d20864108bab037e2f0a410c1b3036e2fa23d6c4cd1f0e3dfc7e9475f87d600343d682b9059620840f9875f15bd208657787ad95b62b7c0da8af68ebf1d9c83e40078782001a1f5cb21163a24840438b311242209416082cb042e1d7c15c8b1d03da26e40a083eb0a1a1fcc3d681db011a2e444108e2d1fb90fae490875f163a26e44d6889d06f641ec2508497091e127436b83ea935b05140a38341007e00a244ec921104a0b2c3af82b9163a07b44dc84a1092e123c24e83db20f622741cf83eb87d62eda44ed07b0942125c247849d0dae2b9c1f5c1ad07d5209658e89ad12411d7e58e8921135a0b041658b21042e128458382b9163a07b457189b91242021c247875f104a0f6c59e83c1113a2c440ed807713a12c465bf8e4b165e15441f4807b03fa413244ec145028e00a45918b111139209616082cb042e1d7c0a28147007e00a459888249623076c1f48b2e904b41fc40f475f828a051c1be8b3d007e00a458885b1169a1fcc41281db0ebd2cf65c58b3d1766076c1f481fd135d2c4615c82c707062e6462f8423084a076c6358b6104d2090c3fa4b0796420b2c58e80870942123c1a083db15c624841608217160e2c44598cb4d0b6241ea58ecae31372248404384a105960514160848f028e06247da803d07b600a458e8b21042e2c1c5888b4d0b622d045e18b3117660e0c1f4805706d12d060fe81b5168d2c46411882707820fa459e4b0796222c1c592c3e903fa209a590c0d313712c761a189b912422c8460e83c101a60d0c5db82cb0582085c5a081fd10452b8e5dd89b912420514247849d028e06d40d68c55069e301c7da89d599de3f1c21b46ab81a6085a003c37d006210141b4873b000e1aac04849b985960b040a3814313aa26e406b49d59242021c4ea85b115c52c0e1f3840495df16dc5814ae797762ecc5bf83c103b62742571caf703662f0a56ac29104c927564ea8145028e2b547da8ae3071a0e3c6104ae395de0e245734ad5924206fc56b49d5924206fc4ea49df8a1e16424eac9d5163a2b9c56a85610282050c57785bf005e0f0438d870315c6102c26d89de93ab27540434b1d924205140a38fb515af06ec56b49d58b662c0a490c92117d2275458e8ade93ab27544908be9007a2baa58ec1b717552c360cb81ec93ab24845f48145028e2754014818915d72e0c0d88baa93bf0cd40bf49d597c224845f48b150942123c1a0834317b20f6c5ee8389078222141d6802f0e361c0c1e0838901a610141f48b3493a705140a3903e93730864066494b8a0e1642490c087045716dc5fe41a18742192c2b94087963a08ac0438bd917ca012c0248b1517da2e0c0f08b5705720b2c0f984a1091e0b1c1ef8be10786108c5fa8269048626e2043c22b162a2fb458e82b9059607cc250848f0692148c1e283e1129607845c18be5008e0d24247849d010e0684441c53d086d021e01e8adf008e0ae4163819d010e0e341c08be917ba155c4e989df04c9021e0238b57007a2b7c19c802b02820d3438b89d5110624840378087211127560238b57007a2b7c0a28141028604cc5b58bd5201604ac147846902fd252e24784a106920f841158b1517da0f1458e82b9059607cc4a5804713aa2f524efc37b202e2f924eac9d516ae096484389b893ab0d2483c494b891e12841a483e104562c545f683c50a462c7415c82cb03e62e0c4a58adf035e2eaa4a5cb83028223b4015803b16ae03c4377c19520ee1b52115c22b163a1bbc57d803d173a06b45e346ef845606cc5e3422b963a08ac377849d091e1dce01f803b08611bbe115894b15e51a7603d809084570ae416581f3163a1dcc4a589d503be00ac250848f0d3a0f7c57783c301ae08ac5e58ae70dde274469e8aeb07062bdc2da8b028ddf0e840dd8af68457077c1e181430282051c29189df06f60d3438d86ef019a07e4115831b08de05fa4efc9d11a7a0df4575469d93aa1a745e5803f037601dc4ef8c288d3b123c250803f07c200ec01e81df0a460f1434e8b53035a2d5234ec07713be274401f803d007641e40a088ed005603c44dc83510bbe1c7c4eb869d0aca06545cc49df807e00ec83c8553202d275656a803f007a00ec58681bb164a154c83c89d5074e405a4eac48f093a10c24a5d08320e2423484784a1091e0f7c838806d0ee62c7415c82cb03e6035c84580ab03be050c4a5814111da01b40a385c1187a274484883b109e227544ef80cd0952411c2d4830313b530f61bd838f1a7a30f2848c35913a1423e250848f07be41c40ef806d163a0ae416581f306c24234845838513a20d641d6508d8786422e0df8c54a0e306e4838508981d61a32843c14101e223b2842c0f116b141e6247849d086d41c63b990710b6a2e9a838cb1d05720b2c0f98145091e12740a38fb5008e14cc83c9071086d41e60d98baea0eb01b406b477385960b0410c87728ee31dc47d7834c97972f2c025803f15ad2f2e573803d17152e8626090468ee71dcc83c907c8ee741e43b989ad961a06b45884773891e128458e803f07c20ae416581f320f22e8483a803f0ee62e2c1e289ad03fe) (ReplayFast.packedGroup 6 0x32867c683208013131c0044c87990e38c472e8ca0990f321c0db81bd1c2532466518e8d035e38e2643cc8703623242725c2e7032e392a7d6c2e7032e3eb25f6c1bf03663a4a5f0cbe10d95175e20a85f70bae2fb2622c303099a3114809502786fe33027d4c3031f512eae11a82828cdb186c3368baaa02f155433b4ff7858a07b266bccd719312dae25a8b6a9fdb155430b4fdd898e0c0c598811918893f0e1808e50849f093c1684fb780c204ba7d6c03903d93ea60e482171f2602ac2c98ae31efe404a7c3c5ff15bd3c06189871296cf16345b34e4b814607b2716c10f04e52e4625a8b909c5313347e94cd7991e06c466b4e2185e20c8270fc1130be209d26e6c0e91b9931866308a769c2f184433b4dcd810a053a6a5c6e104cd31ae2f285930cd131962c781f08db3398c2d086d898c306a45174c598992388262acb830f4931167bf816298832cd46a58162987b06345f24c39839239d2616c5a91cc530a68098fad15c530961e28f009843121c7d44c1d8cbe07341684c0f8b2616ea2a1c6790a85032e0a282370e25032606580c898170d4c8304bb389662eca603c2f5104a2bda601c35307b930061748ff697f33e0c0b24bf5858a0adc16580bc97e30b1415b8262819303240144bed8472172a5f4c26304ca202602381a2900f201c40485188efb17f43be4be5846e00a25bac4b306a62dd421746ed9cce0bfc3764be18d7204e25c5c60f17152f761da83b703a902f67c880bd05a12f66021876693ff0bcc17889fe97ab08e41684bd186820d0c1d44bcb8a0213f430d4bc785a23e440e68518978706640f84bbf904a3f4a5ddcf8306392ede1d883a900c63e725d9c35307b12eae2328e42973b065c0f84b9984960b425c9c4d7062e19da5c8c0ff02b516b62d685189717182428c4b838d4a0c82053c2eb014e07ca5bfc30f05a12dde08c84c702c52dd624c83d896d70b9c07f80a702b52da614286038bf2180c28c4b6785ce06640e481ee96cb168c2d3851886d30df41b4475180ba1d4235ac6590d692b562ef8ad487970ff41e54b61898e41ca0d0c53103412d5e2668e2896ab0b7470f40dd8c7a0372372c33f0dc9103619f840c8467061c1194697830e1a5a0e3c185038d2d2e16f8b4a966b133459a4b3185fa2cc25a9c0371725114e2ad84528edb0fc42a482010ed91b8602586e08d2b0e9434a41a78096069a5a6c3031f021e6c2668b3502c61794082845a969712ac8374b4789560c847c6906e968312a459ec2dd09c21cdc8334b3981fa056a56ac23501fe2b5259ac3030cc92cc62628e16965f13441888672965312bc2794b25897e1382591c5df08652c86340808e963b0b9c0a0809d191612340ad4b19821e3dda58ac4bb09521382004c00902c52c1e15981ee95ef131c088816295df13847e1866495d70c3410b4adf89ae0c5c3394adb9f92138a56bc58f03e5248618a85a90ce110f621e86f08bf717ec81d46d9862e135c73186730b4a40ea1e9c3170db109de1e683d3094509d613b82a904e920862aa86330ae50b1e0308fb6828f05140a382c68f3311b43294777987230941be8c508ebf00747f6449d81a20faa163c189008600a2043c087045708ac410822b058e1d7c56f8af703d62b5a115c22b03d60b1c490875e83d7010c0f5422b858e2bbc11585b7174d08ae0dc822a891f41f45d58b83035e2b7a0f5c53903d6068a163c2c700c22c42163cadb058e123c57583a7084a398402f806301aa1ddc6038b39175e300c600837d160d0b1e56d852d091e0ae424b82c7093a1e6457583a700f2017c03180d5162a108c13281a51632119c2308555206d2c660028bd5035a2eba58ac77716b2301c59c8baf18062c64600837d204e2db2575c48f18152b6e56d848f181d2b6e2478bd5036a2eba387c20b07e237344ad448f891e12743878b1100c22da45b581b5035a2dd45b38d4319de3f1c56d8436935f0e7c1d384568e1f1c3c3ccc00d00720faa387c9af020a125c16082c7093a2c4402f806315d614b43878b15074e192c726828d08c21e6414d4b15820a125c24e8459177e06b4002470f8b6214b4031805f0e1e01d47264b1181aa0faa387c497020a127423082c10596085c5f08b3517ba2eac5f88bf90e1e082c2218a1e95d741ec5758be8935f14e40d281a303d626bc1f580750b1e1de257dcbe1177606d462a4adb874a163c34a49af84ae3f1c83c47778942123c1ed83eb00be018c5f08b35162a2f645ee83e91621021e62c8777010e0354594477795f61ddc5ce81af178d1dde0438b29178e2fb43bb80cf16391dde0438b29028e010c0a2877717da0624014834318822f1c16582c11696085c59247778eee2ddc5908bec8eef26bc6208777178e041456d8b4b160e2fb2590cbc700c22c760d98afa960f0b2c16080ab07d207f4035821700ea284a4d7c06315f626bc5e34777963a2bec1c58777185a31845bb8425160d2c7658e837b010e2ca4021806318820e0c1be8c65185a1d9c0508694963b021c5948043031205140a38fb500520d0c616837d18812c1e0998b6495b7021c0688b28810f2f1c0438afb135f06cc5f64087810e2d2c0428ada810f02145838afb135e0fa46208063010d26be5e380ab0942123c04283df05960ae40a082c103e62fb410b81fd1202286404689ae96230f041be80751541)) (q (ReplayFast.packedGroup 6 0x1c428c6c3150ce1462e2ab8370a31313948c3cfc921d546161818e50a3070b541905181897613828bfc5e9089545f61808aee8e9f015c3a7517385b245ca62cc30118b12b561748ad4a0cf0b74833445380d2114a8bdc2cb010e160c15c81f284ab0df412a517185fa27da88dc2d922e1323664691449cbf12fc72f84e09d5f0bdc17982f11405358665d8389199d355e7578d571b0a07fc6b04eaf9d5e446c741517989521f1a8bbcb9102fd45d616f8154a2e70b7c4e6517199420552747cc9d035e3a02652ce8f036632928b7c4bf098212ec4d1516d884a40fa8b5c42304c945a617a8af6a2cf0bd43c651658eb2138a363c6c709c5458e022835ea2c30c0c35a41d383a616028afc499091610ca88ed11d0f45457625f8b2505ee397e72f8756a2b713947e48324a2b306b40dc8c94a29706248a55157990e09445f58ae122ab06dc5d6515385ee1ad2893d12717ad45462548924a29f004411b80f921392e461748b90a0c715cc410855720c501662098058a26301cc09c4239847244c28a6c38d1e692dfe0a18b7e968f0b7c5a3512795ca06fc6084bed97da449a8a5c18b03dd44968928ee49a5707740ed8d2aa29314bc2998262a1170b5c4a94f839f06422a8a3c3350d152bbe25f8aeea28b38bc74181af193d2fb65f69145036a324a8a2cbed1955277e28089de991b451464b81ad191945160dc81b31c39450e25b83d8a26f095c89b514185fe2fe289fc2f3106544f64a38b4b11b144ee04d8028a26f394c89b4059846e016281ec5391a7d252e27e894a82c3130481e8160a27300fc1af513784b210da89ac5e104c544ce25484a7125944c62ec8e6a84bf1b84218825f085d2f1e1738bc6984b309478d512f9506272c5a5891aa25b1afc5a54a0585fe28124accf451eb20e1c664494392862562895c2d905ae23da363c6c702c52fe6260903d02c52e6617a8bf884a309445cc47438cb608d43a140e782d2039a894c2c5056e09a2893ce7f193606dc76151259a060f147665123894e2652890c2d71019447e2538a8497cb3e445f282d0a23b1c1c2714eaf840207f4757511b84163bba4acc9590446251a682cd0503c238ba88cc4c105ea445e27186c702c9445641281649287089c1148942a08f130417a9046a20f1c1c27250c38ac216ea85ec4bb0889186e28a850b0c3530a63cd8f8103920c34614415f85fe04fc0af509f8baa42f27c6cb4b1f1a422a107c223038a083a122c22f01e2091484f81af220d091611782dd01e238a48618244a13f0c0c087909ea22704448448af6a13f427c714415f9f021bec380815f040609c2888c40f169938b617d8e2ca21f14f42f1510d896a10c270dc565206909ce17d82729673386c31240a3896a0bac0518b38a1370bf484d510b81aa321a884c4d52031433e18690ce87c3363c7f89009034e35341f0510785fa1334087907ba0f6058a882c605025543be18290eea207082c746510185aa091a87fc5e50c9943f62fb860120d943ee71485eb1c5b1b2c37f8e2c85b71b24158c1c505b60ac2053c58f014d38b61178e2ca03b01b409c45098a12407283ac30320ea3942834ce2120d209d287cc081077543b62fe90eca1ef03a421b46f985ba03c437c8b54a15f0c0c8574fa9861a3ea2852c2f721493fce17e909b0be2044c7f94dc1999a37040998e08a1eb3e043cd8c28a1e70b54875509b898a426a878cca116a943be1498336a1bb044c86e50ed88ce4062869d0d30e1143ae17b8320a1d31c243cd8e50a1cf044409b4e178622385a872c5570a310a1e15a8286a1c702ac81dc30f2075438633e8672a0e3173483850df860a19f42ff8796a10f421c3604f878cf23e1a86ec2fd0be23fcc59850db85ea0c72868c53921a1010e02190d98a66069286bc23d21ab175473550d39f022b8a868c03d0349433e7c0879b18820b1461450cd8ac21702865c53303e1432613384991fad176e2ed85d50b59431e834831c98530c0c6144b7785f62dda862c6bf02a53a1602587288df31b0437c824484e7046426382731d0a058a861c6f90d95391e0c78e46a18314bc2f150bf860e0cda85ec5db0a3142ee1a38341085d41ce839870883c70b5c0f145ad8b5616b285cc12107a542de132804704c542d6266830302c52b8e1818ae2a1670d740808f9e87c312cc1f08499086d42c601f83dca15f0c847c18e2885032e4c14083d2a15b12440b750ab86da0eba6e8c2f709920c843518dd0a153164c853c0ab04353ff6232840f04cf0d4c7cf419d82423ff207dc0fb033a099a852cc550ccd428e0c58218a1433ff4032821aa13f3a141384e23a0260c0c2668e22a13b098483f81a2a13717c433445dd846a17745b450298cbe40a284cc40f08ca425e2598353085d4256090811b0051424e2599070a1230c9c8094bd58cba2f527d9c4b31f65374e2f68dd2a11f1d2c222508d882e128a845c2d70645422636590878d7204da841c5df180141f62ef84b520f9310626683031f021e6c6204feb86223faa83fc2610a7a09925bfc23516fd41f607f9070a0f71b2c35c8134a0f31e8c334507797ba0b4283ac7a30d9e2bda839c79b166941c62338f84a0df13540b7504d8ae219525a9c3bf16a540fe25983d8a0771354092816e864f0c9c3d1501786161a0419b4e5d893612342184e3189ae3e22651c553202d) (ReplayFast.packedGroup 6 0xd2c3b544f595f2151c56e42558c462c0457a910f15c9017e2c18c0e806b15042a98555188e312c5dc85750b86060c347400399ee000a003cbbd000230dc8e48c57036a2f8a001c6431cb90006000800318ae2f8c0da8bbc80070004246849b177a2f8c0d98af113aa3022000c6910086197c32e8189000e000c29985530a3200543b385b1059a0aec2da81f3006a0efc5ff800116a2017c0678b04806b16d463840038d22000c1df83c1006a319c0f58b26806b001c3488003078200d40f585b3165900d63488003077e2fbc0da8bc88007010c2a2800303d62c9c27a85671611000e2a28691008600d46338beb164e00045a48bc50366033c57c40018a46015c1f4840504aa1cec39c80030e3a3e5c39086af000202e427b82230b0900d62a280430ace13d401a4567904e159c5d681bf019e2b722b3c1b7036a033c57044f587d213d47e24545800e1a442b387270b82010c32e8bef17d6148c67485450e2e18845d68721036e3fa45708bd708763f1c28d8bf68e4f159c34880071676010c2e087270c421dec01781b50e361c0c20584db0c3a0cd45d8477b8c42021416682bb03e6197432d8c670a4633a40ef871713b62f143908fe9087617a428d8c6c8e4f021416682bb03e60d842a28c6703be275c4e88ad70751159e00385b30e4d15162a285668e4f14e45e98727036e4742393cbd317fe06d457c81b518223f1c5b78b7116c50da602b83e906d100d65a48b37036a2cca003c007006a31bc5f9872718d206d45e647278b6e31ca01ac007006a2bf45f981b3179900d634883bf0b06001c59d85bb0086197c166865d057606242998d430eda0fa45a780cf03e5001e59d86910e4e1dec34883e703d62cec32f85390b22075c00380350782209e58b81b5162500d634883e703d62cec32f85390b22075c0038521008600d41a68f97104d001e0038b26806b14e40f5803500622c2c5b78b1a904f0f9c021873b08091dee59d86910b761c9e1f3865f0cba0624299877b0a32227c1df83c10e4e2fbc16682c3179208640ff88268ef70f9c29980430cbe0b3432e82c3031215ac3b683bf07821c9c5e48bef043207fc509472783d6314a348d0f718561a4461785b718691a466118bb518620f9c5da8c310a921a4487b8c2b0a66308c59d80430cbe19740c4876d15420f0c3bd8b1f0e4e0d9c0288b3e976b1a442c190f7185614cc32f82cd0cba0aec0c485530a3200540d181f3176a2f6c0d98b3f819e2ba2550d0f7185614cc0c48bdb154215042a98c31176a15d48184aa18cbe197445b85188edb2a8444f8fe28d2343dc6158c2300862cfc1f4876d0e4a1a445ed476d9cd22ed2348c6910eda30c42da8c34a1ef2ed40da8bda9f8b015c1f48fc49fc715ac28c4ce980624702629c5b716592f462b88bd0982719248e34b71891a126c87b4b6f808e33a256bc6491821052e0a5870f89361234217414b99ee397202fcbd303662ffa021c37b00be010c729814b0e1e0e141c08c228e1f2bc41be8ae88297017c1bd80431ca6472c5768c1f071630da021c0430e1e011c29981a301422b5a021c70f0a660dec15d848d0cb60b2424d814b0ae6154c56b81eb00862cec2de8b6f08660994278914696df017c8e582590846301457a838518a52cee56b81eb093e12341ec4ad7893e123456b86e107b5052e387805f2396123424d8b3b1d0a052c8df4b3b85761234164849b0bbe10cc325826495af0b3415d8ad68e1f1c3c02f91cb238a2be2387d1cb00be3f8c5788387186d017e8e5803d00be4364742870f237a30fa387c05f1d0a00f486c91cb237a475202fd1cf00be472c030801d06f6197c166865d05860b240c482171826309c8de870f186e2d0c5dc8b7117be30fc0fe8533104214641468c4b0aa609bc8dd8c468e1f473c8e58c13237a018402f801d06f6197c32e848d093606248ea8d430a66146459d913709fa46f461382c3059a085c24a816f06f60b2424d828318120df46158b6f1042154c230870e98270dec3708e5316770b3415d8e408e1f2cec5d8870f18254756615837d18ad473e1bd8886984f309c61d837d18a5472e1bd91cf239647328e7d1cf23a747245e291d183662faa8e7c1bf22a9473656e91c915f206d457051cb80c6221a8e4c1890a66439254aca950b3a28228b5c42522d5443e32e865b0c6e157422686148c87197412c8643221d471e19a861ca38b30fc1c28c56a387114430a50e58cbe19741a190e4a3830f141a651bf95ea30ec1c08c26a37b46f41c18389183d46f661b837f184546ee1f689faa373197c32e8189068214fc28c49b9877e148c4dc840a99eb077467a51b78a763e128dac687052a42fa8d9c05b08860daa000c37d077e148c1b38001069918ae3159002972b12cc5ca8436a0f313341808e670b3a1b3c83c51b1964a3f2471051af8b1e16f2870c30b21c146b608790891fa51bbe29586eea35710d420791a9085e121c72151a980c239828d3ccd51ea20e147af51a59ea23d041be8f5ea347027c1ee4fe98aa23fa23b8c3c500621dc438c51a186c62a327bcc42b1ef1315662a8fd8a33f1264245842ea33b12442794e95995a39140d78e94a33703541ee5199896610ba8cbc10f05f62fe27c2c4ad08c63e128cacb5520562bda86ec22f21b9434e8698324a327138c5c1cb830ec54646190918fa20e)))) (q (q (ReplayFast.packedGroup 6 0x208c15485030686009c00e80150046121c25284b3204219cc06688590d1e04a430d8e4308ca418c03c85c109be035c2c187570eb202147c0873109ea1f941e587e089eb005400e807910460d0c1a08fd309ea386c42f48599046137c3ab87591f021afc3f68b131fa60bfc733885915ee39944574b138f5e419c40b4b0b894e22a2582c68106162c8433884d30c35208e25e84c10fc91cde26f873720cd1ee673e8efb035a3ae2154c82304820aa42818027003a005428a8aa10f7221f43408e65020605d40958b0516130c4414985ff050e43ba582c5e306820d1c25984368f730aa4411887d15421ee43e34b0388e60ea23dcc2dd0f72219a580c1750fd9208e411886710fa1a3c42548239606208c5804b0385520d043c3c58f0f0d2c0615488a195421f1a42bc295066d208e40882a910fa0b7c3dcc1750fda12a41a2834109823f4c36486bf02aa02142b342a989b61c9c580817915fa208c3ff82a910ae05d457f87e08df3063c11786f885531a040bc87b915fa3994450868f107e419c0c786bd0df23e04154817515ee1f82347c28f0d1d208e1858681113e05e43dc84bd0cb60b8c0ba83370fc22c0c41f90670d7a3e047e98e6710ae208c81081c91242125c7ff4b038d0205d43f0830b05c60cdc0bc84db15fa0a3c57f885696031c9c340830b09b6129c1fe81790f7605d43f28b0105c60cdc581906710820a3c57f885896070c2c19b84c10d7a1b047c086b91fa62164732828f115e210408880f1026d2c063f284c10f76140c013801d002a008c054880103462d2c04686bd0d823e0435c8fd310b2399409588af0222339467181b902711c9e393886c95ff465c4634afd8952129c3dc4af9813a3e3a578c65b1c612bb60c782291c4d2ba6039813a95cb04ec35c870d06412b768b4811121112b5e0e286ed81661bb2550c345068212d404f83da9427027c5c84a118c9610d24edc5a90439275e26591ac857b0af419b49d5896e027c0ad49d185aa301a413c2f7104d222e1a0834722190f9614783e490ab02745c847dd85c21f72413c2d521d243aa3eec235051e09923bdc235051e0c1414147778e6e13923b7d18716491db6277846f112d1dae17b8aee8e7704142f2845c8e4f0ff443744f782f613dc0be887c89ef13dc33f84d106e913de46987c70e4e0bdc3b5857106860d1c16c88b71196132419087090f363f6472885e50e762302258c141096213da3b5c34306820ea4393473b899e115a393c623112d1c860dd81ad1d59116626784588e2f3b7471581e11a011c0e1838fe08ddf133c27946238c460dec00e801500f11b8e0ed8d3082e705cc09446af8a9a46ca348c4d309451a3e1709016806f00dc377462386860d043118cbb19860df4664462386860d04311838507163cb2311c34306823cd41c08f448a3b16a43f68e67106513be2778343068a0d1c28e862309e213a4276837d189a313c251451d86860d0434787770a391a3e1a18341184d14761a183410a3a4692277c343068a0d041a3868f234a13bc2758c270eee128a347c34109e213a42768c3518663e221c6c38d204d190e17091b48c4713c427484ed18b631747c44585868a0d042b3c4b307b5151e2b883a88a8b13c479d451d89d613bc7c444f78cb613447c444f58fba3f4c42a4405994a3aea001c3e700050e8624c903e869719042f143278c5214d48014051911610c2003c1bb1d7d000e1be8d3716a500060018c09000e0004742853f091a126c028400780023a1415d82c922d6010c62e800380021b8416682bb0006001c1d18e411ca500d601a8bd6800f303400180010a7e123424d8006859f0a447dd4035836a2ec2003cfc70069000e00382cf0006474c5ef81b31771000e000856100060b3e00391cd15d9052e0a58ae484ab05240bf414b97ae06cc5d8405184b200d2021c4f11825001e00091b90086052c0038beb175a154c5f983e71cd21c94381840517ce0ef41674007808600048dc814b04aa01442a9800680a3014400091b90a82010c0d98bc5179a0f9c1b387250e062c0c1de8bc1059f0e847294255859a0b0c5708add15f2154c10c8afd07ce07fc2b58a128007000c742414b8ac200047428003029507ae1938c5880bf2dbc36d403596de10ca001c06d059a0b3c1619127037e455a000c03500024724001915517d500d600091c9000606fc003c1b3178900060008007187e000c0df8bde800f000c0008c1f005a001c021805f1886148c1df834d0e361dbc01a81d72082095462340358002307c003805f18860efc001802d0086148c1a687170a660ce432f865d031235243b380150a3200d462482591809000e0038b3b0002010c32f82cd0cba0aec0c480030a66472460f8aed1a86017c62181f3077e0954623876d019e07aa12ac5b5189d017e00091c90b6e313a001c00300bd07ae1f68b4280bf000461f8bdf036a2ee2001c00300be052e57081b515b9017e0a58063007a0952001c05f0686001c59d80430cbe0b3432e82c3091a126c0c48c6718562be40f58539164e14645f583c1178a156c634821903fe28441ce8c11000610ba02fc05f0b060d0c32f865d091a126c0c485bb0ab6146429e842f00c6123424d839d1cc210da12ac39d00f1017e02f8343000e010c32f865d03122be457e8ae90a3a156c1df85190a7a2bfc12a84f50dc6) (q (ReplayFast.packedGroup 6 0x231c233801508ca05fc27b84e50ec61a9446982f709de0c8416a82d7087e1f52277c4f709ca1d8c352908105aa0b5c277843f107913de550888489df0b5416b843f108221143fb83ff0f5a139441c8b090eae16746148816887f2e4404e88108687005427b88c702fe208c44580ff087e0d0c440884f05aa2a8445684a709b342041a3cfc909c10d0e21f801509ee05fc44580ff118e208c311801d068e0d0c437886b154221b439384a7113e13842ce8757160a20745a6829d219e1ad21a1c88b01fe13dc463834309b21c243ab8aa109c2129c879883e89b33e043cd8f770e763f6221fc01509ee05fc44580ff118e208c3ec87f10faa0bdc55082d50fca1f8419084a715b5007600e87ec804f2e0c270401d918204fc263801d004e231c238846f09de224c83a889a804f131c00a84db02fe2a8458584e10eae3e048b48872803b009c00e812b002a140c28a84f7118e05fc26c8141096a222c4258f8901fe178c5508b0b17a2195c27b88c70c460d0c61d843f16e521ce00a88810fb21dc4439487d8c8a1a2a433c3010b3a397a419c8b71066234a42fc2d921d5001e00388c69067316441947af860a1eba400c28f1f711ffe25f8b408f8f358c8818ef8804702740f6401580461f1c343817d118e10f400e8015235e137403c88850d0e333477481b31d551f2e88e8dc88f8f05e40be88c7000e232c46984bf22f213843ab88b702fa231c011879b1b923164433883318522c023d7c28f15491dc61818af68d6b142c28a86170d6906f666b81af037a3ad235ac343004e0074094845d09b119c66ca86b5037606b474945858d0e15c43294345861619c21a0c7bb0f9631643d740238682008c1a28fd702fa231c00388d3116e005428181a301a21614272834f0eae3e043cd834301aa05d43f68ae320260fc476b81b9198116160be88c7000e05e400a8503034602141a180d502ea16141f383ed1a8a35740dc8c7a8b0b217c3e344dd8ae216fa1a0c023068a0d0481f889702fa231c457889709ba03542c280228a8f12fc45c44dd86860d042a385b715f5008e0be88c70046221440888a902fa231c585800711a612fc26e87590d7e2d2c0bc87c68a2307840ed8ee480471ffc0be88c7002a008c003817901522bf428887710b6e20041d380d701562c9a400c015004602a41bd843d06823cd47ad8ee11eba148c69347718a221ffc7af80150a06068c1a783a71121148e29187708fff05f446387ff0a220e9c40080ab063621f40038b2782ea1fb45d0830311a5200600a8023164e035a288c43d0a22140c81647ff8a22140c2c8834106860eac1d48d4302fa231c21e8801116e0ff43ff8b2d07ce3b640ee8e54965b3bbc0ee8e72900310f41a1801500463db47768f4d1ce20f9c40081db1a622c9e0bc80a883df0b340f74b1f87060e3c65b4b1b887a0d0c7b28f7307ce3d5a57cc34f11234564747443d887a1db4463488d800207b23b6c76d09ed214e70a8e270366322235ace7f03623b0a21ec88d15f222442c98b0b087a1ad40b8889e8d6b05e421ec59315f222344488b0b22a610f435a8303160110f64488afd111a2be425f85930d6a138c181830110a610f43ec881d1627031c81d4b09897e0bdc33391070f4521f657e817910f9227e8a991610fb122364488b0915f2164c0ba81710e4e2bf48ae4885910a227c200888c910b0ff41ff888496132be444885930fca0c0c5858e5e8fcb1f941fe87e0960b11b45e84b03977645a257fcd07036233ea213c42704c12bee79d8f490702333257cc00711a522e625e88b890a70bdc17e8852887b19642c987570eb21e6c39a86670cc60aac17b886d10e621bc1d9843d07e50f9617083e495e3077467c4a119c72276e73d81b51c491dde3bb9066914302ac711489191422244003859311a612a472f82f702ea21f2457c3ff116d224625480070b26234c3f683031cbd217e25487ed11a6404c3cf88110d7e45d242cc09d02b507be00081ee90af41445a5484b896a42ea31fc2d51c4118ce25487368c570b8442b461b85d62be22a3c3430682151c81a837f070f0e1c65c454786860d04795838d1e8d14761a183410c46151c44b443f910a224444683b3087e0cc2154c11117f1001e1548aa111522c2c154861b096a22dc1fe865b02823e2425c84e30eae001c7c0851c8c3705c415444f5862a276a003c14115e20ff425e800709c61d5c7c087ed2232399c055821b10650d2e1fe84e28553001c18d865b09b605fc0a18af1094a22dc25e87c705b22d04270884b0eb21d8c35f86a502aa0aa4042858485530b640aa88a91c42023443388110642322c89f423f862e087a003c87d09ea001c066c2e1052a405a003c87d09ea1a040ba8027003a0c2c10f812b161205e41548503002a14541a08347020608fc0d28007019a405c171834b0c7e18cc21b848721c10d2e1a0861b08690336281851506820d2c5084007869e007434081750616196c1a180150682008c2df85c115f616a40668007065e0b4403f80d7160601e2003c0071e31186e288850306820d1c2188f9f090e1644339862b0b8113d643e81790a06009c00a851506820d1c27a861b0206178c21b461b90fa05d400e80230d1e2c142d480cd0fda21f434081790552186c3dd87af0166360230dc4db09522bfc43344f590fa0c2c340817902ea) (ReplayFast.packedGroup 6 0x38f470a8ced00aa38ea196c2e1065e0ccc1238283865e0b9417081890506214c187cc9b035e39fa141c18910a600940098103031e06b40dc828518f9091e0c487f5048e32440c486710026006c03c83a71d81091e0c486710316088c40a82170432034c2d88e948457062c0c682e3229608ac1684205831a1d82101c2f505ee1fba0fdc18d061e0494302828c82db07ec0bd817702fa1a1410180f110761f4c23881d905b2210c8b48f810e1205b441d881f1c4220da101c7b10f6a1e9c23881d905aa08120fdc17b02fa05dc0fd87b10f6a1e9c23882d504060764102cc070f79080e16a84710cf613ac8408c070f921c2488887bc83f705ec0be80250026040c423887902ee1fa416e81fb0cf613ac2789081180e1c244679111117907ee0bb801b004a11c40ec88bd025604446c641d9895a1bba0e3c4ad08e213ca0b6c85f109901f644488470f8603c401280131112040c6d9822f004a004c4448103050618840c5818d0312080c16882ef07c61f0c09e80f105ba2d6c6c98d9d119e05b43d9885f08f21c24385879b0e021afc37b86650cce053c88085ef040a15dc0ec807d0a5217443c081c682db233c86e80f11b3a2d6c16e813d045e0cb4438816d0d7a1bd45aa8247094a41c20b6c32d05de3e043808e290fae0c4c0b681fb10351ece16e90f087c70c2c3d9420387c618ec60641fb840607ec6ad47b3862e19ec0bf462989a643b2141c013003600940a181411112040c14181290f6618a43e9810f16d918a6012801b02860a0c0948189175e2e1c5b68b5904de090c60c8c150c52306a3d9c0250506004c0a0888902061ecc842883685070b040a1801b004a06341414889831a06242ef82628f570d1c19242858fea03c43d542838506441414248858eda10a2440c5a90ced21f630884d31cd616b47e040a9808202a41ec842d0dc2098a389c30703921c4c437917a90e7043c17d84a917f121b66f88dad026632a2389c86d0e2521ae83a8a7a8e2721ac183871303920b840f6819710e62044060821690e70c1c0628fe090db0c1c0e4886e8193087485180c890d70b841838337006a197c32e886b10da21cc85185bb0ad61152439c0010b6a19c2437c0d1042d21b616685b3043121ae1648001226920964128162909f0bcc1128f8c909743ac5a68708908b04142c98c44863f089418f4841882e047422d483f8c1a181c22a483d85ee3944351885e907312a459241e9a112058a0f2c1e503d20b42419c1df01211c9e2838291046a13f439348238dc240f41ee481f8bfe2cba40ec1c9160e3e4a40bc06706e5193623a85710c9907de26781f68d8f13043634007800e2f1a408c00718791fde0038be48fe3001c84f47e5800e42523edc00721f9177600385dc8b5b001c2d645db800e176a064c007019102f600380bc8f2b001c5fa46d9800e1b623b6c007171517ee00385fa8e53001c7ed4727800e2da2387c00716c9180e00386028d6b001c8324657800e41b2311c0071f4518760038fd08a33001c7f74455800e1462014c0070051109e7d285070775052e0a58d8507d23d3a0a5c3e707da35d2021c2911f7100d60218035029505ce06882c282af03840ab414b808605cc0a543e380022e2460b824316b90b0e000876d170a2c5c0f08bee82e71f9431185b50c460f8c0218173084e0b2416182850c5e1c9c08f812508aa155403082cd01aa127c246865b0432034c30e85b707be1a5461387db1132207c27788888c3b001c166849f0106197c32e80290a3200fc297870e8007000c5ef4427892a126c32b84270d6a187466c845702ea04b235ac28b02ee402a213c65700c2125424d828b0022004c09784570ada43920b9c06101aa000424f82bb091a196c164849b0c8a13c4213887d0b6e098c1ef8695086e00ec07090070d6a05ca1f1c6230086125416182c909361ca43ca82830cae0f8c23047ed835a2ec232bc62f0cad1f960218c108fc300045c247d985621c2a3eac1bb035a2f123ddc7d104461f323b6c0010f761db45cf47bb83ba076c59547b7800206d40dd8b808f0b06ec1a7476d83be2c3a021c62300861ca2001cbad17c62fbc5f9800317b51cee0008bad170a06bc570472997ce2f0400081ad172d1c9e32e865b0aaa185235ac65d0586196c1648285050615548e144278002197415d82c9084e430232bc65d0cb63fb2311cbff0002151e5d481ad17a514762078463085d145616282b704c1012e02586e10f1e1ca2285c007012a44ea0a3c007028e0faa281c0110f0913de27b85031a4e0efc68b450387860f1479a44f79eb634c41e08f3e89df31647bf8e66887f0b64710443d846a31021a0c4a9003b2c9400acfc910bd001e00e8007018e10f410d4007802a13bc239801d02ee231c0b88007087e1eec1a087b70f460ffc883443f803a05dc46380070a8e12a482d843e89df147400a443f803a05dc0038832802b005400e8177118e10fc003854702e2050c21e850b0a2a22dc46991790d16232c27087570f3620cc0638313043a0b347c484d50c2a2c6c2f488c08963031c1898fa0887f00740bb8007118e12942a3843d09c21d5c3cd88330687031c10d401d803a0d0c2588006868700543b6817e803b00741a18463118e0054232817f09ee13943ab8f8111a610f421f886f0fb2399c57190a7103910fe00e834308c6))) (q (q (ReplayFast.packedGroup 6 0x20bc31086410c6a06bc77e82430a52170c2e987831f5e01e41bd83a508be3b52417c18919220b942868505103715cc1d38ef0892f05f424b88788fa321fc43b882f10e1080e40d8203085a1f4240dc87f06060c043eb842d103520ae25f8026900f300c03c46758316062480d8002892f05ec3d342c18582125c33a47bf8a261434282851710ea201c451882b109e1efa140c68b05020a6a0dec1bd19ae38940db8e7a908712b44d648418a1a006c7ce8399073a412c8a1483b8a2614342d747df881e118c22d430f8312214c3ef830e906f1b840238434906b16fc2bc85c08ddf1a14377482f8bd22ce47284811832e2042416c0db00a61a3236ec05300f61b7240fc3bf12462d4a40cc4fd06bd193e2ef864e902b124c2488fd71b9a099a409c259138d04be008800d025d017e7e3805e901712fc85247b18f62419a401c70910bd20060e484f48fff07c474283dc8a23144468147fd898a45fa2eec2910bb91fee34284dc8c9b1a1432641e5800207923fcc1431e010e361c4838c83ef118c0fb47f389aa21023f4c2e3217d1eee18a88808a3b0c144004157895a1472020c04102ad1bf615f86fc8cf719ec40f41ef857607ba3dcc00117011e560008ad88cdb19b430b45dd861a1772399c2fb21f5094600082508e630a4c86f46fd859a1e5236cc6790db11b0e269883f0ce5172e1ff84e4847b08f42e5421f861619f410f40a78392029a1e5c0a118c90a7e3f987bb053e1fe202ac0551b1607f475b429f85c6062c0c481ed013a1ccc417818b03120b8c0f680850f86028445284ab0d8605540a8829f054203a43dc828f0fd21bf439883ca8fd3218c0d48271021e05d43f447338f86211c16e818b03120b8c0f680850142229425581550d871b0c39983cb8316062417181ed01422294042914b0b060f2c0be88c287970f2c45947f98f761fd643c8227105d1eee3dd87f30316062443c82e30e071fd438147bb8fe6062c0c480230f8606240c5802305b21fe484087110e0e1eec25484c109c11fe621687e88feb03440f6402385d6008a3f9c0030ff6089c3f9842d0aed1f3639d90808f93062c3fa457780061fec19b820310261f340c587c9101615dc18687f58432085c2c988a08f931fd440184cd031a448485788250ff2041430287c88feb448460347ef95c6080480947ed8956446a172c2e50fce3a340d88ef68fcf06b40dd8eb48fbf062442981ad0372324a115c22b00051f5616c8f788fa7062406a8c908fa30bdc17988348f930c3414647bd85b212ac0a947bb8f4e230a3dcc18d03120b9c13047b18d7e1d6458a47a78f4e118c3d881770406233c3e187a705b20c843848177099e103c5a687e88f6f13247ec47b5a02a13ca3d8c7810f4f1f0c45e82d9180e05dc3f446f789a21bda3c9c61108b51e06256846309a219fc279476189a2408a39dc7090ba33e043cd85d08def19fc594426f9bda09bc77e4667894e1382332c4c11fa517be88887088ba32b8c85490128aef1fe43e687ad1025151e3ef90131155123e66a8e0b0266371a0ecc46303b11236174818d031203fc134420b84160804740442d83160c4c1f14337831639d2199c353233e3f5a184cbe121690b0e5c985b515bd05ce2d4821a80fb0c843c98624804341cc42f40038006008416182b3052a05cc0bc807c858705cc0018307060a0c2c184801b004a0b0c40987ef106a088c09483328587145c001830b060a143430b8173060e0c2400d802502520b0c3dd8189066e17ac0878dd5035a377a19bc80b044620b2161c2c30bd61f9c41683338352043c6ec42c39d1637ac0d4810f0fa105ce001830510c5059e2ce80b302cd02a60c782231c7100860018307060a0c2c18482ef101a233c42387e910c6008441740558b261f1c10081ff1ab10086117813f0cb20ac43648e28800705f400180550cb605e446188cf108e1ffc3e1400380aa0aec0c681890666000c14a83370c72098a001c33300aa127c15d848d031a06240108173066e098c13085b7085a03fc00180a907b21fb41618b0f0ffa2e7c1e28b8c82e70ccc28685050ae6015424a865b0936145c14786170a8e123c40588cd10ba17c445d8173135e1cea0b9c18b044620b410b82190b6205ca2a3c18917f62e940d68bce891f0154247865b10d2204c0c5801b004a000c1118835042e086406385b502521fbc0878b7c891f145c32d850d0c2e06240018547031606242da85b70432123c5d18b81174a07fc2f58818891f06b45e78bc90bd607743fc40038a1a14142b98189170a1cec5ff9037073e16d42db800286670154141c18905062fac5c281b117590a0e0c487b70faa2e6a0d7c1890f71015640681af00aa062c00d818d16220b4202ac333035e015406a818905062bc46858283831207840ef8e38835f0154247857705c20cbc406818b0ba206bc0688283042e20541118ec88ba306240f08852835f06240d781dd10a506be0c48cfb18ea06bc6754577891e01540c5818d05a206245fe8ba703ba2032247c18b031a0ccc1688189091d015604380551f210f8e0638216865b38740da8e6e85cb06245084285831239e475981ad1de5091e7228ec503b6344a02ac2e505c2004c00d8189065e0ccc3388247065a034c06a807906f60e941cf80250026040c02a818f050a36840d68d9c80ab06241a78d411c4e) (ReplayFast.packedGroup 6 0x14143e2817910f509d60d482748413082428b4511a0260fb45714375876a0092104c1770fd622d4288837505b2082446887610cfe14143c084cb05ea057419d833d1052399c05986cd1f021a8438483f9063a164c11291af0bdd082626582f50ba6147c27788031f021e6c0b2816320262cd405581050b2617942ed85e5105208242bb45db899e1f7a1bac375114d174e4648375114e05dc2ee84af08d5143601a84a2888b0dc41b984fd001a0d7a1c9c35f02ad0dd61c984d10cfe174c1ba43c985aa212a1e3c4ab0f650e4e0bb88d1088a22541c983fb11690e4e28685db0e5e1cac2fd8339067a0f1c1e48583010a05ec1c9813d027e1ea2286c4cd0a190e4e32c833f067a1bcc37887a30d921fac57180ab06720cec80985930b76035c2b0806d0725176e32c85fb067e0cf42ed87ea8bf712ac28845ef900a14143e745d388c622fc28285d28bbb22fc28287ea8bb704fc26684848aef15dc2f5885a8ba705dc3f5442b85b210ac5aa45ad89a219fc421444582ee11143f5457785ee147a2a3c2a11ba5147e19f833b098a17a48478e508a1b13243f144458a1a11140ec88be8a2713343344445888a2344268850d1085111632c84451192044462285930ff5143628688d10cb2144c45f84450d0a2322289c5130a2f05f443d45138a1a2344267846f0a2217bc42f450d8d0621ec282850d117d141626391690d961d24282450d8a1a14460bd87c48a1b103c341887b09a211bc16c850d099622d2286d0810e123e0417a88251fa604143c98864888b0cec222813f067e0cf426386f10e8e1412222c4450e964612285c74d0da21dc2282c33f06760444223449785c23f9a196c7210659123625a8033086d11ae23586ee88bb3e043cd87ee888b11ec23c85e908891156650814e885b15c41d843479a56144219bc58f1f290cce29685728657011c86c43198cfa0d12187c5350af60092001c0030d850b96001887c853f000c4424285800620fa141c0030e4d0a06001850a84fb000c3f8425380061f92115c0030fb5081600185dc8407000c2d641fb8006176a0d7c0030db10686001876c831b000c2fd418b80061ca20c4c0030e1d05b6001860282b3000c35a40dd8006195a019c0030c4500a6001861c804b000c22a401b800600a2009c1e50345000e0c68003045600cc28680130c8e16d424b801b02fe0a0406985d3034222cc0198003002616d4323822b092e006c0bf829d031a16dc0c4818b1ef60a04068842d07ba21e43df8325226612f41a3401b800608ac01980130c8e0a7417480130066000c323818b04560a740ac84970282080a009c0030456004c012829d00360ba43d388788037004c019867f000608ac012829d03120634643828302b2062c00d8b7f01ba1e9c43f88770fae13c406a84eb20ea0fac4388f9104fe09f480c40dd82f6004a012c15900060a440b64013800608ac01980dd035e063431e832b02b20a440c48c870026062c01280d3101a008c423810302fe0b940fd8243000906be001822b053a06240c68c8701aa06bc40642038e861a2a0d7c18b03123e2a06ec189031a321c001822b035e0a7406980d522ee06240c68c870036000c141822b053a0354009807906f60564136803303162dfc81d80dd000a0cac34582810cc219ac2d9828503c2341c28f8d08835f06240c68c870036000c06a80330cf218f432481d7035e004c03c85130a0a20ec18c85ba835f06240c68c8702b2062c18686aa831b0564001822b035e1fd41868337085a21fc3e487d682b3000c115829b00661a1431e829702b21fd4216830e82b3000c115829b006619e432382970a2614340c58189190e034c06a81590566094c10b9001000608ac14d80330c8e0624643801b002601e414f86490a261414864859082b30624019800304560a6c33c82030c7a0a5c0c6826901d20564102431986661642102c29f000608ac14d80330f8645cc34288c31ef221e20acc01b031200cc001822b0536191c64380d507d60a0c7c8818d0c7a0a5c13480d30c82004c03c829f0cf218c4324802502e20564094820506320c9410d85770e12164c2d9879b050a11741ef8841209200140f08afe88bb000c115829b006619e4342854711860ff4459429f800608ac14d80330c8e0a5c0c5818903ae0b9c14f910b03d90c3e246817e850b06241428e3303623a1a102c00304562144019829b0c8e006c012818902521f5c0878dcb1bb206c46f440038066062433885b5061e000c0c48671006608143228ec0861f086c069830e840b145c0c486710ac200cc2868505003600942b987d30b6e16d419b8205214620741778307062604a42bb830f0f0608a41cf83a708ba1f4228bc1890ce200cc28685170c5e16d43e9833721460c3430b47d38f06000e14f87f503ae000a3c1c30f031219c428685050ae60e7c1d2837b006616d42db8e271d8a3afc7638ebb1d7a0f9c40f422b8066000c171822b229616dc141432b831238d474481b11de908ae019832b045519d65d9849904cd19060c48ee3069e06c474045d3831245122e1c1b91931117e0d98c8e85cb06246c88d9b0362369a019c0330006075c33a829f0fa500ce43c8033035f08a414f40338a1a14140c4803305ca206c648403385ca00cc00d81890ae2398464840338026006c0c48da91c720b947648c910066)) (q (ReplayFast.packedGroup 6 0x5c489946e587ee1b9450d478d847e27e2372c3f70dca1e344ec822522b51e361fb86e502e2024c17991330f1a12f449387b3109e290a3c6d13310e2138a1fbc6e502e20fda2e9c7590d7e21da1fbc3f7094e174c4328907094e12f41a587630d4a217c51845d38ba624cc17984a705b22b1c25f91928ba70bcc25384bd0ba60d2c3b186a50f1a25021fbc3f710ea288c25384bd06961d6435f890710ef2d2c4d94875a25621d21fbc4a701260fdc43b8901047e1f743d9884f13dd21de49982d910eb463c7ef43f7894e12f41a587570e6a0fdc3b186a50eb21afc43a890716aa024c21f884f13d521d625384bd069621c63b186a5064921a616b90ea90cb24045128015897e0054271485b85ae3882372c17110b513ee37284fa90b72a345428a0d10b612f488f84df10c71d6435f891d10bb2d2c4e6485b897a447c42d834b0eae1e6c62c8a9e90b7447c25e84df0eb21afc428891d16aa28f2428c84f01270c5c04c809301a20cea427c2e70b121f2c0f981970332072c0e6851687ef135470b903b0b260fda18fc2d7063d1f2e2c481f087ef02ac1fb43b9897e1f2a0e9c3b903a52136250903e9097119480c4849905e1702423c03d007614547d648419de23ac40d68e76906f3b2474b81b319691f1e2d0883680ab01543e3483f8aca18921fbc4bd07ed20ee28c81ec86d715441b548378616000a402c55b100920c6269866b08c1094612881ec8d23196c348482f8a5a432a416c487203d20a62698e16903f265c8cb8a68882b105413b481d8102409240dc06100c6390a11ec4150c1608f2407ca79232e269a196c001094506c61968e2f1d0606c4775480d9d1a3bdc0d88e38828b336422b40e3828a038a402c5bf106a16ba401c6350b811fd664e8c95036a332a3f8c1f30a7207b221cc12708711fbe2538a1a8fd70b7448e47a981661ea23f2c4d320411f8e2df85bd0ad2062a394c5e10e5101a6207845700d240623efc2f705e225f23eec2f105e627ea282c4d30a091f6e254891c8f4f11343d347d78b3a245a3e9c2d912811f4601f87788f9f051484647c999521f1674881b31d7d1f0e05990468f7f07cc0f880470a311ea626091168f4f2e4c69e83d28aff15fc87c4793824e047c00d4783829a07ca2c4c3170b12163414280030edb16cc5c94325844e0c923afc23505191d76309860b0ebd1d2e1db80328c7718ec3248264849f00041274387a06a0e341c38f2a8e8f0bdc18091708e5f048c0ac851901051cb621384a28e573c2465a83811e291ca61ad91988e4f007c20b8d4e8e432b146e48a6c84e306a4138470f8b521df2379c36f0755170e2e18e248de31a4c0c482188d8b0684490418d831a169418c4193831216f20c8c19103261b1211dc23b0035099e20982668ddf0b740aa46dd9f02399c544423785ee08da36cc68120411ad626086b48d8b191c27d46c3897a2a2235ac4bd133108ce11987008d5711bc5ba469b8992429234cc2f705e229ca349c65d1f7d1a3617b82f513451a0e0d08ade82930524416467d82921b72005c1490015198e0a4869a8caf052434644fb829213ea323c1490d3116660a4869283df11d482640cb85c60cf2064cfd314d5029618981430b1e0b9c0e48b670f1e2f540f780a50312032c064455d875215745db442d86a611cc216449b8b1e300a1f9c3130b523e4a11bc2f3145503d62cc86630a9a0fca073c1c905d60c4c0a18b6717aa392c0c4821d019203d406582370936039a322c6870c55190625489388c7b40ac83346238352089c73f461d897e0ff41d98e670166167471b46179c5a3f4a2fbc59d2149177617b82d718b2089436245d387fa16748a9451f85ea08947c18e66887b067c6c7883684cf03dc133433f8bca04143d7433d8d0e43ba156c305051e10f2153c4b305020d746a342a58aba17da0a4c149054a1774254813d067e0cf428f8331055a0a9c013887a8a3f174c2ee4517850a180a11fc611024a145a104c679047d05260a481750fd5052615285dd09521304104851f09c20ab43ab875917f23e0435f8105029221ec0888b551fa622fc42488650c221eba104c61711a1052618d815d054a0524104817e8c2f177425f82a509520cfc19e8659027a0cc2300c56f0b8117ee2ef87dc8bef3e741bc806707a517be30085f7004915de14787128a2f2e4c20784d707a617ec22d45058c221eea1fac4c521490e461758858867713540ac816e867307340e58d4e845715c4329822b1f9d0a9628288bf0f8a05e42bb85dd097e1f1443d8339114e129c152433985ee12fc19c80ff10920b548c187090e2242947c0870709ca145c57183ed11690ce625b833906760cf46058895116a0ffc27287570eba1cd439683f5072202ac036809f01ad177610488c48aef082446287c50aee17bc2ee460389a6103c18b8159172605bc88485fb88c2119469e45ef894e11e446888a702f221ec45a84d306760cf42f788650c22385c3dd859310620bcc509884923061c247c087351cce0fe487187ea8bdf0bc42f791830642212416b8b6b101d17be3848f811fa6145a2eec7c502f221ec15285d3897a22d22bbc505117d147e19f833d027e130419842ab81d2275205fc0c3017e006a152c33f067a13841558757054e0a9424242ab867e0cf401382ab055a0cc2282c7c50a0a145e0b887ea8a0b) (ReplayFast.packedGroup 6 0x2d541a58a4a8b9f130425388cd1176137a2b1cb4112dd03d646788e3119e00543f889410982233c25384e109821d5c7c08fd3122200543ab90cf051e10ec3ad869f094e242c49f87c112660ecc1fe80f50b9e158c31348cf802a1fc446789a9097e203c33387590d7e2d2c4a948dd96aa2d2c4a2480f897e129c33387570eb21e6c35f8b5511ba25ec6e4880e91bb15dc4b748cf802a1fc426088cf11ba199c3ac89238d7e244e5a589e891bb00543f888cf0982244c7c088dd1fa6129c27087590d7e2d2c4e149138982129c47fc75709c1237600a87f1119e1304867828f094e1384253875911a71afc468cb55169626f2467c4c1060e129c0e486670eae43d4466c7590d7e2d543ab8f811fa629ec2bb8a5491971d5c3ac8f810d7e3f4c5aa89bf115226d2464c7210ccd1fc626986d88de307248bd87f10de1083e17c81a9041d1c7e331871e8b2b11b42ca48bb87fa2b1a143c105021e299c182860505260a1c19e45958c0a165240fc8bb132e130440f88c307ca05e45238b41125d23065a088da8663299c49687af119100561988a1b002a22ec0ba88c091932d0452248c38d022af2460c331156222144ca48b3897e2abc4c787ad14c60f940bc88b2917f27b45aa88fe917705e489948b3924e2d0452145958526161219fc17911b90cc619f833107fa288a19fc01506620ff4253833f02ea2674563859510eb1a04732433f82ea05e425f899d12662d042ca914122fa0cfc5254721897a12fc4cf46c7894e1652198c331002a1c8436388d08e43005419886c70e42233c4594721802a0cc427287570f3622fc363c6c70e4228c43408e6510e91c8636384a7118e129c26084e30eae1e6c59a85e51f0242d408286c70f5e2322363c6c708da1a1c7af46c7894e1c843408e650d8d1c8639084a70982138c3ab88b59f02399c56347218982129c27187571f020bfc0b181051cce1e6c3908b350bca05e43d788c086630054198868708ce3d7a454c305052643bc15a8c40907f25ac83388dc86630054198883f02ea258443ac4a7118d20fe19884e50eb61a7c3ac86bf1152005445a88cb117605d44d484d30616023c0bc86730f4e179443a88bd107e2d2c471483f929220fc4a848bd8b1a2f0a43ac0d110e922ee45a8179118522d625386c6866322a400a83e502f21cd40ba8e6509ca1d5c3cd8331117a26a2198c1751cca13943ab8f81094e399c45a84e506621d5a454c8a9002a1a0445d88cd11a605d44b148d3894e05d44ab83b912bd23460ba8960919b005445488cd1176233e0ba86811351233645d88cb89ca1d5c3cd84a718b205d44ba83b9133522ee25388bb118d23260bc8734918f465c50048bb8d02129c39088ba918b465c48948bba32e29ea390c4e50eae3e04733879b0e4122a600a8179115213943ab879b002a05d434088bb117e26a2461c17509f522ee454801509ca1d5c45d8f811cce23064998777149522ee7c08e67060a1a0414788ba917f05d445ecc59133922ee11a8c41158d22a600a81750d0205e400a8335146225842728757002a0c1462082350e6b241c3bb89f288bb13943ac86bf08b9082e454820b1abe07fc6aa46c789ca1d5c7c08e670b2b465c53644fb92de1ddc471445d8eee2d2c4d5433188ba3ba207ac4e50eae1cd43cd84bf01ea196409f830320262cd436383310b2a171408384fa9173244c5a589c4916f15ac2df48b5933e13048cb84e114de1d641f286bf02f229345aa8934916711947af48af897a0d2a100cf5d1dc208046bd48ad9406465c4b148a99dce3aa40fe8d7e8f97460c18f88a88f8f0b5c4ec453981261f2a009c53900250d2e253834a8f4f1a043e3444f889e1e9a127c25d049d0636283818c83df1a140f74497860a125a3f5c2d50fd51f7e17a87de915707245754283861a0a0a412c2f5104921de46d8341132d1e3617982f705ea258a00ac015156221dc3c68015132a286c17a8e671f021c248c1831f2102228c454ca4510aa276200ac01510ee1e341fe889f0982129c51188a790e2138244fc3fd13392146253802690570b5c013478d90a221dc3c6889f02e244cc45188a710562aca453c8a32266227c452c4bd004d228e16c892c8f1b2144558885110ee05c445182f305e21e32451d133125a12f444a48a185b2429244fc2f305ee287244dc4a9004d226617988978952225616c802690a305c400a83fd10ee214449983fd06822b1a428c3fd12660ff4428823f0fb9214625383fd0f662d1c525885113c1224e4c4919714b5221617f888181662e8243bc015150a21961fe8a8c87ef2d2c4e74015910a220443b83f70fde00544b082f50982138c3b186a5230627cc17a885510ca26ca00ac7ef11261fbc4b1801511ad224e26084e30ec61a948b3890691233164546488b81662b1a442c877110a130417a88810fde138c3ab87631f021a940b1810516320bd48c18a0113e61844188875e91131d8c3528fde910b0fdc4b0888190ee089c8ad487f8cee16cc339487d839607341dd487790ee283243dc7571f023f4c52d4877a23e0fdc43b84e30eae3e044c48e67151921e646c8b5512cd21de25e84c113011ea617f87a890af447c5428a9f123a273425f885690eb360475581fd1dd1219616b91908dcb2d2c5aa89b687ef0fdc3728a1b156212f443284e30eae1e6c62c8abc90cb))))) (q (q (q (ReplayFast.packedGroup 6 0xa0c25a82e4872f45bc1cb84e10eae1e6c2d588c511c916ae82e88fb1f86243a1cbc905126e03f447040a3802a00742538397014609e425ac4bf20ba13843ab879b096a3f0c0ba89f6896b05d452c4397894e45bc1cb8457915a10e407e89a8887329cc8cb89a2872f129c1cb905d09c21d5c3cd8a7120ea3f0c4ab439795962c543ab8f810f362cc43b8897883f72d2c4f1401d802a07ec00e42e582ea247a141c175123507ee0fd827982ea2a7a127c4bb040b12f456041fb894e028c0fd830102ea28320fdc4bf09c21d5c3cd8e5f1ca205d454a8a88814705d454d401d894e005400e80a31276059648480fd11c9028e05188df11ae2384094c5e922f9028e18182a91271007600a916f003a028c4d440fd85fe0aa2051c01522de00742538a3105fe0aa4566401d894e007427087570f36269c4d08fc312c10076253830305522d045778bf90bca041452787af1525005630d801d002a05c4051877d0b5603f42fe84d30cb6050425a8467025103f62fe877d09a6103c25a84670c5207ec219845700d210bc07e8d97072e0d5c328827905c9028e10280a302ca00740b8870f0f8e1cea102c015003a186c43980fb8c0a0c340a082e905220a0c11a85d7111e10e48148025023e081483f80fb0036098c0e7824e90e7028c0b28015003a2af40b88a4521e61c242e8899482b7073c15b84b502b6086c06280328e1f005400e81710c361c3c00a801d0c36059405180230e760b5483e8a448e77299c4ca90af1579186e00e81710146059439d801d002a21cc55e84d311821eec303860d0c361f1c45948c185e20bd44b948b386421c247c08a671632265243bc2f5177d21ce55d8a670f5a265239dc165003a028c00a80230a0a1f1c55e876f21d61cec891416582ca028c542481fa23e465c52b44d985b212a426084d8850f2d5451b401d802a0a1c38780a302ca2af48998a85003a24b2198c92712910a1e00a80a302ca0cc41438313018e219481d906f150e24bc534810509520bc421f911b0e1a021435c901d01ad1a8e497899710e629a2198c015014605941988287018e40ec40f84a9122a24ac48688ed05ae372435190ea903f12fc27087630d4a207c82e8a5710be243240fc7630d4a1d6435f912f10be24aa2cac87712fd0cc600a889f050f1d4c0b2c17902ea00543f880a3050e24bc0b291330c86291c5aa86bd1f020cc44cb84c11fa629a42ca8aa307fe2aca143c175002a059432180a3050d05960ba80a302ca00543f8881e82cb05d446081650662028c4598951095224ac46d87ad1219254639b863c918305941f28331014622cc25f88b722661cde1818e5f07da2e820b2c175002a028c0b291330c7a2aec3d68a668c7b264c82e897282cb44cc25f8165118213820b2c4bf116e44cc25f84e102ca1d5a143c92d132a0a1c522863d21690cc60bc8331002a028c89986870c861fc40ba8951132e24bc52384c10e6d254625f84e30eae1d647c086bf077222a47e988b99466419c48643b991b62d544b44331814600543f881751172207c0ba84bf02f244cc27287571f020ee425f84e50eae1e6c7c0817902ea09b41f28951216a2cd408285e5066122e60ba8179014600543f8881f097e44cc27187571f0222e41dcc3b91fa6299a1dcc993077225ca45cc4bf2266138c3ac86bf0eae230445c495191b61ddc4b448c18eae0a3c8678994917344cc4968b5502ca25a245bc8c112d11a7e2c985a30cd209f487f45a78d3e1892051c5a701460054432c5a90685215e25e84bf151d169e2d383fd10ae0054051889f158e028c0b882f710ca2d1c4994865814600540b8912b018e40ec25391b11381169e42b80150146031c81d8171113e169a42bc0a302ea219400a80a302ea05c442b889f818e0c4c7f0487b8eb222ba415c2f122351c9e17b80268b4f44ac8c4919109ca0bc43ac86bf117107962d3821a82cb0cd486740f58b4e22da051c1650146227c27240a381ea07940b28951002a1d8c35280a309a61eec303860d0c3608ee4bd908b1c41028e11d87210fbe129c051423b8ec61a943ef9183013a2e444b741298c5201a4393812883cb03d40b28951002a129c0118505135212fc17b80a39056254a011c30d02820bac0e4809d00463e3c45580a303c903d60b280f5131103de07e80f70182031400d414d829a2baa051c0a30182031411d416590f61304253801512be13842d482f509821d5c7c090a702c9257e43d84c1002a257c4b586670eae3e047e98a7a92bf0bd426084a712ce199c3ab8f8102ca02ac455802705ae27a243dc4c101ea00544c0850510f6257a30dc18b0c35260607a896b153d25d658e824f004525ae00a896792be17443ab495f8982199a4a8c0f50ea5223e148888e92931d8c4c486a50fbe0c8449ac2d911c5249e26087570ec63e043528fd314b6459c48843f787ee247a07ac17901e9233e3ab87591f021afc7e98b55169626d2466c7570eb23e0435f8fd316aa28d2122c6bf11b903d607a821f002a091447187210c8625bc83386bf0eb20d2c4ce424581ea087c00a82451282190c25384c1043e232e59e8a54848b03d400a8245094e232c8cb89109197130434388a90eae0d2c499424589821a1c321821f094e1f0415b81c9067a22ec1a58a6d048a292a45dc759225a232a3e0c4c1060e129c87a86bd0eae) (q (ReplayFast.packedGroup 6 0x30e40ba801d002a1a040cc84a7232e25744cc83fd03523aaa0ccc4a713fa29ac4bb83fd0f51032e0b280150332032c25381711125032e2fe80ca8333066461c801c833305e40b280150332129c25d84e10eb61ae43ac86bf02ea115c07e919721ce23ec07889ea833305e425381750d6a13743ab87591f021afc14182051cce07ea0b2c16510aa09fc0b2801d0ea6001e0cb865b05ce2dfc0e58311046a050c60e819904d217642f08007034216945c94199820203e412980bf07a5065e32d82e716fe072c1888235028630740cc81970342094c3af427f82ca1a3c00e416582ca008c0b2801d002a09fc06584a7097613843ac86bf0eae3e0440080ab018e2d8443c42c18d7e21ec544427f82ca00740e482e30cb616a43409017231a0b0413f4237839a06820b2c015046e05e40b28171094e12d64c480fd1419059650481650982199c36e8756846f005411b84b5046e05d42fec4a7097613843ac86bf147a419c48e44b582ea032e48c80cb1471091633c8fea8197032c3bb4237846e129c25d84e10eb21afc122845788ae13ea122c4a7097613843ad86b901fa439c25a83fd048912d625380fd0e6909164f780f1120108de11b86b50ccd08de3ab87591f021afc11b896d20ce237a11bc4a7046e0ff410242378982129c1228e67040b24c45aa8a4881cf1e348c1401d840a039c00e84a7002a08dc25a85fd097613843ab87631f021a948b4817112aa216c4be45fd93ca0b5c34c8a7306421c247c08b1902e2268a25ac855096a05c43ef44b5894e12d425d82a9004e0b5430d44b594a217f425a4237802a00740738205094e08dc25d84e10eae3e048b48171135108de11b89e50c3a05c4346461d8bfa0b5c4284237894e08dc25d84e10eae1d8c7c086a522d205c4011832512c5186e0b88970846f02742fe8237096a2e445284237846e1a3406388aa8bfb05c48b744b5a3061c44383834b15810816073894101ce007400a84b5040a129c25d84e10eb21afc07389128b9f12ec2714205927627941028b4b0d7e1d6433344b5894e12d456684bb09c21d5c7c091690ac6173c472889f1211173e16c802705e229ea2b1c4bb114d138e44484e0896b12d4566894105b2129c25d84e10eb21afc0aa80850eae3e048b484e3046a26a451882e7039222343fc44e385e622544a044b5896a250425384bb119512d62538a5112762d5435f8759115e2b02073c01d094e2c943b186a510d2007407384b509c6129c177817112a5138e2538b250ec61a9489590ea896b039c00e8015094e12d443489e2896b1c443838b2487ef0a4432740e787ee007400a84b50b9e129c3b585f105de158c2718a0101ce25ea2b1c4a7164a1d8c35282f71cbe164c17783250ac5173e25384b5164a1d8c35282ef0b9e008c192817112c1173e2538b250ec61a9417b8e5f0b26138c2b1c85f120e12c447144e3894e21c459244b5897e12d4388870709bb0d2c55f44b590aa217c49c43f7803a129c00a83f7164a1d8c35290f305de12d40b8896e896b129c59287630d4a43cc200c34112150fde1fb83fd157d0fde25f84a709c61d8c35290f3149d0e5e1e18c78866317c47ea428393fa3f4c4ae424593e218cc48141fb91be2d544b6416582e2260a065c3fd1511028e03a80d6803b00740b88015003a05e45498a9f094e0bbc4c4401d802a007405180cb123a00540b240cb819641640fd8245162a1d6435f885c83f707ec06383130286129c0e48fa115262c543ac86bf16aa137451e41fb83f60a0c58a87570eb23e0435f913d0ee20fda141d059048b129c4e49053169507ee2538a93162a1d5c3ac8331096a30a454f40cb82ea1a1c32184a722de032c0fd8b150eb222ec12286bf050507ee566916f0d0e190c25381fb048a138c20088d3072e2322122c759119e09120fdc643067a0adc0fd40cba2de190c25381c9019607ec58a8759119a13ec35f845787fa20fa0fdcacd0f822682051c015014624740b2c1751282129c22b89388147007425380150146050c18980c702ca416427087590d7e2d540fd83f7147e072426e8fa083f7129c82c84e10eb21afc5a58b550eae1e6c0638313028607ec2b1912f0e2a16ae2c9821a8ac707247d085930e2a28ec26ecb6705ce10e65ea818883f72a4451c89c920ba2d9c17381c91f422964349818882cb05d4051c01d09b605fc0518b1502ca1d6435f8b4b13d2173c4d44165962a1d6435f8b4b094e0bbc4078952814700548b784a701462d04270843914a21d642bb8922814700548b784a7014613843ac86bf03f5028e183916f094e07240518acb09c241743ab90f512ed028e8b785770cce1d5c6148562803b129c00a801d014605d448f88fd06021f5c72f40a3894e028c0b284a708af238c177c3030551028e46f893b12061874498401d802a00740518175153e0bbc58a87570f3605d4506817511210bbe0ba8a92814745bc25380a308ae129c5668b150eb21afc25a8b55055203f41778a0f0c8a27d2051c4a701462c543ab87591f021e6c3b88b3112f612d635f898905071a1c06583e511b9028e0518282872f1e7c36490131fa6164c26e8a5e85cb3f4c53842839342129c27087571f023f4c4fe84a709c21d5c3cd8c5901933e0406440a3894e13843ab87590d7e2d2c5498687019622a44a7401d894e005400e80a3072e) (ReplayFast.packedGroup 6 0xafc0e68002894f15640124103801a040a09bc443026d084e059821288bb030482f445786063e043cd8ae3216a02ac082821b18d60532180c28103c507ee07881fb026d08461808210855f0edc30141fb82ca07ec35b41e387ba0f7c1ae83b70035061e0e2831f0dce078a0a6c30d029906160c281870e01002e34b800a84270abc109433392960cca1b8c02903e1032e0658b7685d30ba41b843f385e608bc3ec831e869708d413442e9902e156c10d42878762155c1d5427f844e431c13a416582ca2d52102c5ed022612ec7ba87ab0e1207ee23d86a6803b09fc1a5801d002a07ec10282e902e22ad425d845d1182299c4ca9197177e2b7425287c701d22162102c205226607ec00e91810ec61a94271892d087e2a120fdc1fb04fe033411d41fb8696007400a81fb08ae2ad4533817102260fcc23d9123050e2aea22bc17903f70d2c00e801509ba115c271913323021d8c35287570df612ec25381fb1509129e54184a71255138e00e834b14cd115e532892915020bc422b889689bb05d4899801d0696299c8cb8994894f0bc444b43b9850e11ec8cb428389822d0213fc3b902e244cc1dc834b003a08148c087590d7e05d4141827e87730ee41a58015003a2ad4522817908ba230425344b5822604444b944a78976274416a9123004d117640f897e87730d2c00e801522662ad48c087590d7e0ee48cb88b8869711740b8834a87fb13f41fe445d803a265400e84a70476005422e834b156a12d42d48b9101a2086a25ac4b51f021c243ab9181223e1fbc17a87ca851b0c4414644b5a2d2281457b44a7803a005422e8ab507e6448c88f89d114890fce8c087571f020fca22ec1790695115e25e8aac87fb169414f434b803a24b41fe8015003a08ec1a58ab509762a1444b82f310ca286a1fec34b0ea50fce4ca916915090d2e0ba8015003a08ec55a834b051e0b8489989950d0242fc07e8a1a869744cc00a801d04762ad48c087590d7e1d5c7c083b901fa2d8445f833181560c962d4873c85fb12fc17e85f1064a11ec57742e589520bba11dc01d04762af2143c2fb0bda002211dc01d050e11ec11d82e502e22652192cb3102260cc2172c015003a2ad4088877106063e0400487090bd217c455d8a6715aa2914879817915090b0616a876e850f007400a828705822adc8c087571f0245a44cb817104750b0611d8171003a00541608ab4850f007455e823b003a005414382ef02e205e44bf428782f22a0211dd1330476007400a88a3050e24a449784bb0e4d0a1e1a08abc8477007411d8175150909fe14389148477081400e823b2266460413f87570eb23e0435f8b5505ca26548c087571f021dc407e8a870c862872172c3b90ee2291a11dc205003a44cc192823b0d460bbc31e423b803a00548b7913304760b941f24325950e0bbc2ca42e589b61a2c46182c185de265213fc92f05de236a11dd1810eb21afc3ab8f81116e1dc44978b55148d081600a801d156905ce16a831c82cb03c484340cb8d9e1e8c84d401d82ca032c00e801502e608140b884a704fe12ec27087570ec63e043529169063e08ec4b083110b52086c10c80d102b509fe16b84a70d6a009c17a89a0840b05cc0b280cb002a05c425389e3097613843ab8f8122d2254a0b9c16502e205cc06584a7003a12ec27087571f0245a42b18c3912c105ce0b280cb003a00540b884a702e630e4514417393421f0c55f416582ca032c00e801502e6081413f82c110ca241a160c0cb02ca005400e8173040a09fc43284a70976174c270427fa256129c2e74205957e12f410288651451081689584a709c507ee17885471c41059600a801d019605941028c3903f609fa141c7630d4a0a0c488863f12150a0e3b186a50eb21afc16c8b551c4228d213fc4a7097613843ab8f8122d21d8c352832512c109c6179918282e705cc0654205803a30e42538015003a032c0b284bb09c21d8c35287590d7e05cc102890716aa10fc4f980071401081625384bb09c21d8c35287570df60bcc8c18205127e242c01382a11ba6001c4884205894e12ec44a417386361d4a0b2c165094e0fcc0b981a1897a2afa0b9c173112a24e20b9c2f3145105964d084d91271032e065801502ca05cc0d08171094e12ec43184e0834327240b8891905822d2a0b9c165002a00740b98a9282cb05d40b281a1003a0054340868f025a08141fe8e09022604444bd41a182ca032c00e801502f21a3c35a8abf06961d5c3ac8f810d7e0b9446f8b4b129d05960b28171034205940bc801d02e712ec4c484a709c21d5c7c08b61015605cc25a41a182ca05e400a8a9282cb032c00a816502ea129c54984bb09c21d6435f86e512390596065801d002a06840b242058d8e26720d0c4a7097613843ac86bf0eae3e040d085a9040a0ff427d90a716c1081625388d11265068625381a107fa13ec07e845d120d0686253899d01fa288a0b2c6b5094e199c3ac86bf11a224e2065c0cb10aa05920ccc2f904e105960b28199003a1d4c00a81a103f719e40d7856d0b1a17020d0c4a7152612ec270875b0d72296c0898a8d07fa0a6c3e28138833305d400e8c39094e066425d84e10eb61ae400e868103f6044c0d041fb802a04b40fd41a1802a04b425384bb09c21d6c35c81a112ae04440fdcded1bc206cc09c41a1894e03f44bd4199803a))) (q (q (ReplayFast.packedGroup 6 0xed40cb40f988ca3ff404b80f90035033600e82410006031c26d8171014a083c32088650d1603fc25e893922e613843ac86bf02a60554074808501ae09e46c38f5f0396018c066427988ee0e8c07a8c03172a176406e420f818e0c4c837903b02460474140809b01ae0cec01e803b0536145410b40cd81fe03347ce41e9a02206aa0eac1c905ce2c320e5cd871ea20fa47af412997e2085a07fca8912620d0456040cd87da0fa47b7855b1ea1026e0e78526812f103c859408f8a0213f430f40038006026c1158043012e03fc066808f0bf5033607e84a9012e03340e5891105fa250207fc09b008608ac001809701fe1a1c1f240ff8136010c115800301fe04a20e5c687052a0b8415e9082825325ec17e89a881ff033404bc01d087603fc07e84a902521a3c04b894120ea24fa04bcb6b012d04a607f82ff022203f423d80090bca007421d84db025a04a40e5863d15a5072e102886a82530b84185868116f2382c1a2867308ee16942498bb31fae037403f8bd481ff007407f8b6b03d204a207fc1cb003a10ec3478129012f1a3c147823505c205045c880ff1802025c08a8001092e075428390550a3907a62c78681014246bc00a85c1117a16942b94129860a04a20e5c2af060a46043ab86fb12f6072c4d34129935204a44d340c990aa05fa047c0e905fe12ec08881e8802b028424d40038456010c04d8003011e268400a86410d1e0bfc26084e117421d5c05980c8811f05e404d40038456026c04781790006005600a84a9126613bc4a0401585fe13045d084e1232e02cc3ab8a6d055a2b1a001c01505c2196c185868109a62c8480b80030f4e162c2e08531109a09e208dc22315ad023e04d822b0086023c3438015043e0a541f2862b056626a400a811b041d0ee62de85bf067f15a406e420f897e0cfc4a9897b131a26742ce83ff09be1d5c374820e867f41f4182408f813608ac021808f02f20c144d488671339023e00a8179060a0c2c34084d30006023c33987a70bca162c30085c10ac214cc29883dd010a035419f899b13160ffc57c433f8c4a1e2c3c886bf0e0e138425e833f22ea2532001c2e71c82028445e8002864713bc54e42b3857e0acc720430f8b4200942b685c0860b12a4471422b845627ca157ca13003908ae021809b02f208ac48384a912c213048cb84e10eae28041828235051e3104518422b82f21a3c48384a9118e2582102c1110771026e021801d14261d4a021c1750136010c506409b82ea026c0218a3c82b30d8c7a2411b88da08aa04dc11b0086026c092801d017f104c1408204813702fc0b8801d02ea026c48e81590eae1bec54d8a5b1526072e2f6811304e905662548b150d86138204dc4b309ae0c5c32d81431f66072c1db83b508ca113c0ac8011001a026c080835d06022e542c585d9061e0a1465185a50abd05660ac863307a502fe05f801c854f044c2f6844884f312cc7d9840f0bc20d6c5ee9043086d046e021811b02ea05c448e411b8236010c13c428d893e41da13cc4a910ce09e208dc04302ea2a32021c11b008627ca08dc04302360bcc25482d9114a010c525419786ba0d6c28b411b82e2242a021c043003a05c408d8906824b030c85c411b832e049416c84a902361d643b186bf0d4a055421f8085140208163048adf172616942d983750bb2037a092c197024a0b645008a2305e210820cbc3411461046e25484e1162a12f450f4043808600741538621055e0c8c0b88933063624e408d83cb032e0a6c3118910823712f4179912b11ee46440138321044a0714252847f08f6120438482050e021ba43a28911045a046c2f290bd07d20f9c802411b95be2e4c14685b302360484180432385e605c400a841722560c8c00a8421897a05c48c8802707fe454423281ca864705c449942af855e0b6425482f3114a0b6425482f3004e12ec55f42af854e0bcc00a82af1cc6169456f860701ba179416c90cd00f90abe15382af0bca18343358607002a037416c82f3218601f2157c2a7172616cc00a84a909ae196c1798143223602141ee8fb306ba0aba153c6210636136c34582a704760b9c2c791af1c8217040e685530b5d0a9e0b8912b054e0c8c11288f686470bcc19187090f3624cc62c8940854f44ac15384bf097a2b1a153c2f31135010e1538042882f028442742a7803a02fc1538171127d104e08d8058824b0c5c30881250ebd0a9e44c84bd1589072e26b865b02863ecc1db83b5081e1ca4142860300d21fcc0d7c101054d02fe0d786790ada162c2e04043803a177405082e70636136c2c78e411842137445e82c5057e07340e584210b5e15642ad85530b821a2c20b8043082602fc06b8fb702dd104e2ef841301f218ec36d4417867605642308417017d10868d784210d1615a431786391cd60092319c059017d17760b8863311ee25042ee89328c6744ac00e863313d2202c2ce89e08c67193c569831f0e221c1c58a82f3044a1f5425480e90c660bcc56084bd1f95193e18f87110e0e20e2322c4a9121518f617e8a788bf317e486b46338bbe424a314c0a10b1e1ffa307c2f51605182630786090c3b03741ba461b85fe39222fec6fd0431174e2d485be8b733fc46a485b886eb0f747de835b06e9165615a87548ac73584664454780920d7a27dc07700ea006a271c5530ae5137604c8b9c8007) (ReplayFast.packedGroup 6 0x10ec0e1807f0f62238c4e8891d12661a0400e80f90012241c490832501a21822004c6810616044400e84bb05fe03f430d847b0d96002435c87490bca04e422383450ce601b41b08363092645441a983ad0b622eca03fc175038621940e187b10fd6247400e8933062e050c32d8241120e0bcc2e79191230611fc24083ff0e1645441eb82ed11ee0ac411681bd05a23f5c03f8bb283870cf40bc817107d6007419e81c302e2029c0bc8241097609144c489cd02220c0c15487710742311423d86cb031e1d241a7844707ce2a32122c01d067a070c0b880a7048a09044e8895307420adc11482e883870cf40bc83b907d60ee419e8179081a28340e18988881b0ee425d82d513a242944b083fd8b3a26721dcc171067b1ec4122801d07fa2474343894105fa24440ba833d11c60ad408885f3188a17942c990d507710ff63d884bb05aa27444a088e3214a164c499859d0686241a122c7b1048a05e449f894120ea0fbe0ba88e2848b09140b8835d07d72a7c4e889a886bb0d744c4907515350d764e88827134d09163d8891d127e209c4a040df8cf2150c12285ff06ba1684610827d01be0372174caed1c5e192471c415b82b613d20acca7f151a0ba40ac8a9287b326344ce82e902b2268217cc747141e0be452e432386462a2a058c4c105ea4452057c67d07de02c405784850cc611042e2840c87af005489943cb8b1e0f2c1d080a10f1d061e112818683c712cc0f1430189660c021e8c4c31c31097e12f843c807300e485843a18c520f82156c2f50559075604c81d486bb141c1fe418d89fa0632001c24100050d1e08e872e85b70d1c1a742c792ca08ac0d482231d190b161628d0503be33d2162ce710dc63bb2125c4c104961382126c97b049a258215ec2f312c10ade0c7896e855f0ac41178a5a855b0c0c17f8a0e851b19e42d489210bea0ee213cc6bd0d7e094c8b2425b845e0b6a12bc1890435094e7c0879b0a2105661ff815884a311fc24083f2849f1db456f424d83523a5a102ca9f1fba296a0e1c4ef151906f6250828c835f2a4c54d820514b50466549811914b505564bd89a916622682097c4a911ed04a620c82768193130439040c589ae1eea027c30d039205044ba400b89b60904001804f0016007406482e703920c1c38980a122f60942005c01d142606bc0bc812f0982090400182e10c86002c2d486810db21fc480b868f231a124424384931796174c2aa8e4d0ed20d4c7eb8437010a03a406280f9927e24441028938801704bc1208003060e0b84321800b046a0a3c0418129095224fc4a09075188219048a7875709ca24cc1ff915106a6119407c4129851e08d426082e109c21d5c3ac90cf0d7e25044f4827901d23f3483f85d903121dec10d810501560582005c12f0482000c3218155095204a412080030c86055425483070015055649f89410f5a244207cc0f909f61bca005c4c1027e465c2708a79122229ec53688610eae1d6416f90f50cb20c0c35f81c317f22e84577827901d61c0408680af0bce03bc005412f82f2013c12080030c86269c1828155135216a434087f1025e463427085e50ba61d6c2b085a682ab013c4a988e305be0c1412080030c86269c18382e1097e4174270897b0eb208d414786bf04f2055407480851f9a045483f85d90002062485083eb017a14743bd8613017506be0278752818b12a48298150812b031424e4083839e03041db8095010505ae49c8b77122104be25d86b48253465c4e140bb8a064272052d09904b63ff204dc80d02d6276a027c01d0482000c052804e812f11cc84b404f803a090400184b3009e177c189814301360a440638097025e06f405d816f092212540f2812908660334394824d20861bf486a86310c6a06bc1eb80d7000a05ae3f3880c8253192431b864b0b8208e406e40bb82860c4c2ef8291018e025c09781bd042e0b3489482c703ca035c0b580bb019a0f3c20f40cd896646648cf824f07b102ee324864b08360f442e0409b8482000c259804f0bbe0c4c063809b02de124405d825f025102ee1208003009e031c18985df019a026c0b780bb201a04a205dc493105a45b46a5409b8482000c02783130bbe031c066809b012e085c15b80bb229e3edc5f6424f88220372125d0c50eb1083e1a983a8837b12cc125825700261b841d08436825f12cc1ae8101025e42b421b419d897e093a04dc0c7046a104c0ce809b003503360668216812f119c04b8120835f18c44014193870a3d2a0aec4891ef90486063831320de048c08e833b01370a0404d40bb858a0adc05d40cd858a0adc85b40bba2922fa2027c04f003901ae189814303922d9c17384390961013e1208003018e013c25980a5055a0c4c03580bb02de124412f88408177104c06381210502026c0d7825280d70904001804f055a033421d84db08ee12cc1a981930822176421b82390a02104c0528175018e0c4c40480bb02de124c7eb80d5050201ac1cd81bc81774114094404f855a090400180c7185a033421d815d03f2136c30c8239032611dc1748f711b0e083c0e5812f01761acc392828b009d064e07a80dd0c02064a156c4db0482000c43281750d1509e616f84a902a5013e6c38cd5009e3d440e591a70a9a0d9a107c43b09b611dc7058f5108863dc20cbc2e91e8903360ba80cc81ff103c0a184b30d22)) (q (ReplayFast.packedGroup 6 0x2c0048a54806705c4004823b0066028c87987110e0e020c03f899d1342009c2e5898c8147029c03fc03305aa000c3e68009047600cc16a90810e221c1c03f80270012139456383ff155501fe004803313a22b32019c1790065010e7fe909901d20562019c009047600cc0518a7f151a0ffc27287571f0205c402189890cca296a019c171153600cc004823b13120d743998a9314b62a3402180270eae172c53f4043800600cc25f817108ae2622019c00902f22a7a001c0ad0152000c021807f016200cc879870b0d7e419c4834033816212fc03f80a9006502c603f80a90006010c0048909144a12a483384bd20a502a60018175015212fc001804300fe02c416a90f3214a1c2c2ce86bf20ce24ca062c6d70b7502c605884bf0fb61382058c7570eb21d8c3cd86bf0d4a316483390f3122d02b60ba80028153000c0ba80090006010c03f80a904e21c2c35f9067128102a600480030086247c42b8b4080ff05c4001c07f12c201fc001896f015a02a403f88e3133a07ac83340ad800601fc4b780a9097e01fc0568179131102b616a83fd214902a603f80a7801226a203fc07f045613045a0807f120e01fc115801d0012020c5148027014e039c38487111f021c1c51180ff09c9029e0bc8a0c80ff000c03f84a9014e13bc52582dd01e2092a053c07f0006002452a9067116a1af203fc07f014e13bc49940a780fe027e004894080ff0bfc260813f000600740048179013e01fc32c84ef01062a3455f8a4b1162103c16a80e7215e1c2441290a5222a29b43cd8105021a041c2cd8597015a081c59a87010bca08c405389e10322061c2c191a318422d34212859513a9029e3cd8b350bca007404f858f05d60acc3c1407f82f20bfc260800300122a7c52a82d511164452013c09f004d00ce1158b4111f900260058009006621940214033801225bc04180b1003a02a4260800900fe00cc52780a70a0a04c443b8a3481630024115896f015200740048a4b0a3e18a44de40a9801201fc51e403392de136448540279fae0edc0194009804e05c40548009004e0074058809f09a61eec30686070c3902c606291830e123e0416a9191003a027c26981410cb6103c7d983b7006603fc4ce84c1016221dc41280ab14da04144148e65106216947d2806301ad03fe1ff8a171cce2632019cffd08ca0d4c13384fb0de600ca062c2f5057902a601381710012009c06280ff015103de1c880f7115503fe00e809f05aa02c405585a902b50316004811b018a03fa08dca2913a22582062c2f323061c247c080c481ff26744e88abe818b399c054c0831341002603f8027001202a40b889888153134c03f84c10152283428281610bca1eea054c027003a134c0a0807f0cb63ecc54683b71cce3e043ab84e507fe29fc7fe846506a600cc40d86f2801301fc0048a92804f0074041812d0152050c269865b1f66009c1db80ff0f0e0072013c0a90286046c041812d09a601fc3f5801d0cb612cc207823f1f660ed401380c5018e048414283d300220034228906b0601009e0c688f71266241c48884bd05e60944013418d89521ecc5a084bd0fb904b649c81a11681046e03f891d168203f625e8a8c81531d4c03fc17902ea01fc10f818d00161a0400e80830e620a34314864101fa0f842fa83190b2602a411581af1376046c52440a9825a240c05488f0825b04b44d886f913f901fe00581750d0201fc3f281a90106293a0d4c6810b52408425c89210bca1f9400e80830b7a162c2c386c513422d0430b890e80ff01fc32281a9035f1a0400e8629010625144b68e65058d06a600e808304561a040d48e65201e1e9c14c858b0b8220dc298919a83530bfc4408a4880ff020c03f89a10d02399414c824c80ff1a0400e862901060c2c26082830352399426986730742179430b807e8353240c3208885126105ae35f86ee82c3185c52d41598b9a0922002c0d3000904b64f181c5031e088c70981a912ee1bb453540fd81ba0c3c2de40f9854a2b7a06fc8f7031e242a051c571013e10b41a984731fae083c031874b1aa1020e05180090106002c00e896f01be242c0bc8a3d180e2b7416982aa81bf044400584a9232e03f40b08a35066208aa051c0090016028c0bc8a3d0012020c00584bb12de2954088916905de31143658f8108f61d243ab844709ca0f9c52540a38012020c005896f12160b9452a40838012010c4328009001605c40ba8a3d0802295203fc8fb0152239a004c241003a070c004809f02f205c403f828d0c52020c5068989151a273417f80fd027e399c23f86c901be0aba041c4bb05aa27444b0895305e6009c23f848107e6037c4bd407f8876070c0048179003a027c26d807f010627440d786090f76124c7eb847702b1020e00e81c300fe16a40418315087600240b8809f048203e41a98c031fae126424990210cee0c9c5ca848d01ee028a07cc4db08ee0f6203fc00902f200740b884b7097601fc506898905fe03f40888af7222611ec3658f8101d21d243ab8391151a111c27289cd07ce046a03fc1c3001200740b8809f09760b544e889a712c20bcc2e79191230611ec3848745054e25ec1888609133a0ffc4c68c031fae124c43f40098876070c120801d00fe1ec4471813f0222274448e868100120a343988629120e04b4488816b11ee0bfc5bd825a8013) (ReplayFast.packedGroup 6 0x5460018f98827b000c51741378006100a09ac003159d04c60018ab8825f000c49e412d8006102a090c0030811046e0018a608233000c53a40ff800629da07ec003159103ce001898481df000c54c40ed800629f2073c003152d037e0018a528193000c4f340c1800623ca058c003080d02be0018ac2815b000c51640a980062692053c0031551028e0018ad08143000c50a409fa00e10d2034d0331e0500760018a99003a01a42318a9280d3000c54c809f0142081400180a114b60bec21d8119098e00740538a7f153219fc57b86cb0e92468403440a1814e29fc8d080031532131c00e80a10d0a19ec54f81110a1601a2050ca8d00060444263801d1532028454f867f0ec201a4506874d0da2186a050ca9b0a16028a034c0031532112c2f28471153617a42f68a9f165e296a00ec0030152262454c801d150a1bdc54f830300d22a4c54684c3014e29fc1b1817b123a2bdc08886cb0e92111c3fe844b08f62a6c2f285f1232a1a1452d83f714790076054898900d22a4c0538a7f151a0d8c1fd801d032e2832034c003015a2a640bd891d014e29fc256840f02ae10c42e680e903b201a404280d50012158431c8a9b01422a1425581511aa61b02050c003153202b40ec80a714fe01a406a80090b6a0214256840f086203a40bd891d02ee262426780a1151a45cc265814f0d7a3e045a68fd3153e20a452d406980062a6405684ad081e10c40bb8989099e029c53f80af07b60f7454683b7076a41ac03480b108b607dc66c8fa7001200ec3c940af80062a640ec80ad095a103c21884cf014e29fc54284f70b6e002440d8e60815b000c2078a99095a05ec48e81771312133c05380ad010a03440228035015e0d6c1e783d5151a1f3c6288b4505020fb4059806918c6168c50640af80062a640ec840f099e2a141af84ab0a763e1407481510d7a2d3433f8a9e815b000c2078a9902ee262426780a7006a02bc0248a8d015a0d7c06080690162116c0fb80e11f4a0c044e982768163000c54c81771312179414285ef153e2a6c27787ad16ae283452d80ab061a184c30580c880d3000c54c84cf016201a2060c50f0a0e161c1ba40b1850a17bc3ae8a9f15361eb452d40ad80062a64256906b0a7e02b2057c00315323e140bd891d015e03c451e85df153614ec2e680a703b200d40bb8989099e29fc54680b118a2349c20e80c1150a394c1af808d001e27341dd887d05ce15ec0fa40c18006029c53f8a9902ee26240ec8f850b9a05ec48e80af01e228f42ef8a9b0162314401a840f099e09dc0018a99095a19fc54f84ef141a1e3c12f80ac8163000c54c867f153e094c3c485650c4d02be0018a991f0a14ec05381d9006a103c25681771312133c5af8dbd19c202bc13b8a8d08d619fc54d8a9f09de1eb45068a5b1f5202b46d78259034d02be0018a99095a29fc542835f07861dcc6e28c810b6e0e3c6e140ad858a07c44e640a780062a6404f80a7152602c40578a9e814f000c0568a9908d6029a058c00306062a342658a99014e11d42b8817b15ee247436486cd0d961b3c35f86a10d721e8c0588a0d0166167483c81670bca296c1678a3d16aa03c423e813707f102c623786850ae21fec07a869e814f000c54c846f015e2a7c0568a8d1536029c48e80b11526133c0ec840f169a13bc3d686b70d7a1bd45068a5b01ce03b405580d101a603045ab85e510961e4c1ac83b1085e10c42db85cd01d2011c08080de81db095c0018a99099e182c4258239020a28f416e80f1029e2b9c09a40e780062a6423780ad0ade0d5c83583b1085e10c403b80d50b9a17844e380e901bf28f40f88249139903260c486fd043902c654d80af20ea2a7a057c0030b5a2a62056c003095a2a62054c00302ee2a62053c00302f62a62051c1110ff9027e0bb89888107197432f802480ff376c6f181b3190500ce12381dd03be33b2013c6630e7d00762638e6707660d8c1fd80b31f55002e33581d3050900262b180091eb20e2c79e4009871e4532001c00b010605d4001801d010601fc01384a9027a00cc0fc800912de29544de84c105be292c13c815322ea03bc07580a311fd020e00180a7113e009c2548033001229540418b13147a04c48d88a348107020c1a08a38804f00cc013890a80ff028419b40438b0e139a019c033097e2d0403f802707de01fc01984bf004e000c3f580a9018e010c3ed85ab2149010e01980270fd61dbc48e40338086002401984a920ce1afc385875909c212f4537863f01fa05d4064407f8086007401384c100fe027c48882fd235a199449c80e91f023ff43ab89330b96249204fc4c1027e000c0fc84a905ba092c27080f301da1d5c3ac80a302d501fe0138283013d010e03f84bf1682010a051c79b1f0219641818ae3216a404c59a8185015d010e051804302ea02a601388e2808701fc0418003003a009c49c89331f520e84054812f01be0d3c12983ff0dea010c49240a9803a000c03f802712660e847d4873701be0d3a051c07f004e000c05680a916260c1405140ad810601fc013864105822462054c0270efd029e013875281470b0446c407f80660b7425480030012419c07886bf04961d6427084bd00fe2c4c4cf407f80120672019c09f004f05c4019800b12de000c004823b010601fc019800b149e292c01385d114821d5c2e5407f8066)))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc13a85eb026a15c408a409d8176007407f80bd02020bc404e80fd15ee1b2c7c086ff0e1202cc113822901c604f2059c10f05e202cc18e813d0542066204ec7e5027a02740574101820203fc00e81230145045608a80a6824738a47c08709021e0bc41908fdd188a0b5c07e85930192175c3f1410181fe04d408087ad0145040600e8101187202cc08ec2290191040600e813d02ce1c2418f810101920b6442a812e813b089c04e4101803a04f407f82f1022d02f600e80df05aa03fc117810f05e204048c18825017a1c24241815f0279040600e80df05aa03fc85780a2817702ec00e80ff020204d433c80a3215e3f7416c82d501fa04bc83e80de820303fc05d801d0c421a2c05e813d020205840644101803a03fc310868b017a04f41788101022f2274057410185b20b54097885501bd02f605e82d701c730e406440bd90ee132c05740bb8d021a1c05180ff0f5a04d2055c315040617f204ac959023a048c661404781c612d4532403382fa05e4097804701be03c401980bb0192025405540bb85c6045a055c1d71fe235246a69009033e02f466e81df1b4100ce01980c905c607243814033808e037c0c780950ce2214c71380d301aa00cc2d8821a812b011c06f818f02f204bc078817501520b74055809504360c942c9855901464244181814f1696444c042813101fa182c30e4095865e0cd4055827b008e037c0bc812f01e205d4054830701a6025481480bb05a208542de85bf0a5a155414f86fd0146182c181911301f902ee3dc87e103661e52055c17d0176011c0ba8179066a02a409781410192248405181470156034c57186c90d7e2d2c09883a10201051e0a68845043505061978117860e072443786f0822b01cc184403981aa00e4403410182d632440d6845e817705f40bc812f01761a040be80a302ea05f405d8687020202a416e90cf0d7a03c45aa814f095602140988337219e1adc35e86f5019204d45a5907501e204c407e82490b9a2ba484c80a6820305f402380de817705f405d80470fd216e406f8e47019102ee18680bb0f2d03de1868e5a817b3b1479481bb037e391401e8cac81770c3471f821701a616d45f640478a3a011c0ba83e5051e08d41708577061a2eac05d80bd01ee045c28182630cd61a1c30a8501034503de1868bab0b6a2fb4069803b042e073c3c940bd846a0a3c0ba804701ee02ee2ac861321423fea023c175051e0b842bb830d0a3a02ec17082350a3a0a3c13285c720fe011c18680bd0dfa025410b40bb846a184c05d8baa81ef08d414790a105c20c3407b8235051e42840ba830d08ba3fec080879281ef011c08a826520fe051c2ec80bc816740843f28921090e03f42f2860f05420b6416b8273025e032407b80fe813b0bd409e80b31cce147c3668f8101921bac384817321b6037c15182d305b20844376820d025e028c2c9815b028202742148743117a08da096c5930b52028c34d80ae805f0f040178b8f025901261c9815700923e120b5c5c31d19024e16c809282b307645654143930e0c8c50541238706333a08ec38f0325046e173834a823309a411a829a81db140c14540c7818e0e1c1c68b1e81cf3c1c78d83c11a25038e25a810f1321031e1c380c707160df466240c7997a0e1479740c385960ce2060c2d9180d02b62f480a185ee315204fc1fb08f2059204cc709081e118c5a6409382e204ba034c06911aa05dc0604069818201a40be88e880d3024c47a809911f241d447880c108c601a204cc0c10cfe0304034809308c623d447788f105ea030408891690d961b3c3a487a31ca223e423788eb07a217942f68b2f11cd024e0348471018101a603488e905ea03048958c07064223c438484cf081e2d343c088f880d305f4060404785920004130400b82e205d4104800b0586011c0348071853619c2034c29b17da035441180ac808f1354005824f062e01c40b7811d024605c429c809301ae00f428c834703e6126424582e7200e069429f888280170c5c26a807102de0474091817108a201a473180a10a72162404980c3001622f40cd853d013d002e05085890a7201a4731831709aa01c40b784510c0e048c104865b02860a1400581cd067602642c080470bc6457a061cfb50a7e002a050c31709aa01c40b78123023a0284306860702620a0406e81e2814305d40b880a0815b04c4050c12f019212ac04680ef105603fa034c17504120a6c2d082850cd60c5c26a807102de11441bc806900fe02841d485c10a6a46aa050c52f0ade46aa034c5a1050a16a4335831709aa01c40b7845106f205d403f83ab014201a47af407f8a6214dc2e0407182ea082418b84d5018e034c0768ca3058640bc0388e630b420a142b78531014209ac3954071841203b4161902f0c0e0c5c26a8ca3018e030c0b480d101a605d40b8866b0b6e02b403f811b00e214c4336857280e31f242f285610cb610148198119014204cc038856f0006039c1428db11d2a0734195825d01c61efa08dc7c904d640e4226837b080a046403880031e45046664d8c77195e148c65640ed81a608248178bec81cf00740ac912b00f902b607381190c4602b204cc2e705a21fdc408809902d5028607680a10c46046a0b5c2b51fed059e7c08e67015d058628f80ae80070e2c00189b882b7000c6304159800627fa0a9c0030e9d) (ReplayFast.packedGroup 6 0x11a40034177895a001a09ec67f000d04d62688006825f1a1400341298d12001a08bc4f3000d037e2768006819313ac00340c7895e001a05dc4e9000d02be01a81288153001c26781d90c5e0502053c17d000d028e0bb8006809f05ec003403389e2001a011cdf71bfe056c702400b800e13c404a40078016031c00380230066013a003c023000e031c43a80ba809f02a4051813d09de02ba011c01d000f0c6c02780c701520bd4005800701920b5c05381170a0a04f2003c31b0016001c06380a905ea008c42a813d01be073408b40ff80fe44e207ec74101f70034110404f8016007405180af039e04bc0d280ff01fa031c05484ef027a013c07d80c90d160b5c1148ee90d360fb486940ff818e02a483a8fdd026a2b5407f41a5815e028c06380a9034a037c0e680a3018e02a43e6801c839f031c12a41a589de04f2063c0c7001506360d2818c837b2084144419d9e42058478641798b7605342d7415182a22bca0bac131037905c625783a5074e13cc06a84931f3503be41a819c818f05d40638171000d031e0ba8171018e028c077812f05b202bc34d859d027902ee07e80a9001603bc347803302f2037c09e80bb025d073616a80ee83933d6c79f814f1e9907161e281c383c227620dec1c31e75067e2ba81ff0a96167a02ec05d06d5057e79a8cc902be3d120c9ced509e23b3a0c8c191029e064a0bfc983021e2962092c547083e005e27e8125002e3e920b7c0090b6e0f7208cc11905390546628814718bd04ee16a860e826304c40a78167197d04c666381731e6504b6292852b1e71039e78f8cb302ce3c4a05ec0e7025a02f2092c4ff06b60eea08ec395084a01f41bb40f99a5e3d9c1e18f5881e733241cb8cd0813f3d7c7a0817302d6053c66a8f6b0afa3d42003c09f000d02fe5cc9166814f02a460380fc813f031c0bf4007862204bc003817f09ae3e1c077813d01be0bcc05f8e651cc62b7c07c80af01fa06f42f2809f020a05bc06980d10c1201fc09880a70ade03ca05fc12501e23e1c8c1819f078e1c3404281510d7208fc3048b93049e04ec601806d08ee0472003c12f000e00740bf8125019204f411282f31f1a02fc09840f38132048c23b8f44800f07140f3800701e5071609e812f05b20bcc00381170151070e666815f1e9106fe1f383e91ad106f62d08682824315241f38120836701fc8b141af9af635d40b08d82835339b40534121824206320c3c05707d206940c341a781561162090cfe5024106967f2813681770bfc05d41a39be63c342218f24834303a45914013846a0b9c8bd81c903aa1e3c186801303d9067e16c8454833b195432981990b7d066e34387fb08ea07bc7e785790b0a06662e384a680a312b4028419785ce07ca0c9cedb1d4606b472b41919d363b440d68e4e826f0dec09b412186f604820c7c37b069906361bd8366830f0dec1b2409987f602620b9c38b013105ae1c4809882cf0e1404c4161870602620afc3810131056e1bf8098829f0df404c4147871e0262061c565013100be16680c2805b0e240174003805a000a0a2ceaf05f102766df809d19bd040e3ce918b0011006600c810282834064207814480b3047c02c4139847a182c2e4904b076e1e4a008c011003201e2099c0291075002600483b1013104b61e18c2482470d8c04c40c59b2e031208ec5b50a9e025208acca71bde04cc6d541018e2e040467881dd1a4504060ed81df1cb1038e20a80dc80e701cc04c4095875e025404c40c782ee05c40ba831306860f8c0e480ef225604b205ec0e71a1a0efc68840a7875a031c04cc099014e29fa05dc0f12225029e0be80a6813302ec053817b0eca05dc04c867f03b226343078aa6817702ec1138a168177029c3b0809981322aaa056c58f0b81026605d80ad014e05ec05384cf124a026442f40ad815a02ee0538177131902ce1378e8c815b2a9c0538c0702f61d92055c4892339029626787b4813b0f141e18db681271314056407da36e0d7a035c0670a9d002e07f80a501de0274054807d001603f40898171025e024c05185f100d6027c06f406b825e0b640358593068604f42ce80ae80d703fc178909b0f421e9437f86a51c3e0c740ad806b0239024e16c80ff01fa044c1788adf185a179413f813c801702740548171013a02a4052812f0016024c07782d9025a0d0a049c0af0146132407782d90bee04f203ec0a5013a02a405580a30016029404e80a90156028c33c813501fe03bc17880fd0126044c2f68e2120d201f438686b9036e04e2055c171015e1324077812f05b242942c9859d068604f2052c09d02ea02a204ec0bb013a03fc05280df02f204bc05780f113ad029607f810f05f6029405580a3015e132c7e986cd0d961bac37f85bf0b2616a409e815b04260662055c10f05f6133471486cf0f4602ac2f285eb0be204d407e82950f320452055c6690b2616fa052c0b3052a04d407f810f0652029405180af09963f4c36586b92262029c2b5856f015617942f683450f4e03f2055c10f015e132c7e986cb0d7244c405386ff04ea04f42d48c39204202ac10d85bd0926277c0688fd6814b04d407f810f05f619842668e290bd61b2c36786b90dfe1e8c89882750cd2029c09e859301ea15bc7c982190b7a074437e85910472029430c40b381fe0b8408790bf202e04f40518e290d96)) (q (ReplayFast.packedGroup 6 0x18c02680a90a5a16c42b9820b0a823aac0f78e091b0234b403d807c815338146be8d291e6e3d1c752855100f607f403ec0310169014605390d1053a014400281ad1d21018e031807c80e7140c6e04061835216fa011c56102fa01cc3fa856100c205f406180330b8216fc05181a50fa2008c4d3811102b1008e0be8dcf004501860be8073039a03b43fa403f80c60472006c17d084a00cc05181cd02460034281803f10da02a407e8060815f02bc05d803306b610640d2817d02ee15cc2a985bd0b060f34043850c8153109421181a5039a05f472980a3009e00cc0d9807f024600ac281803f022a05840b38cab190631fc6588c8918ee06f4054805b088614a412181130092011a057c17d006602ec2e08583010e02ba046c08d029e05ac78740a98a6240e441080e6811b3c140b08efe80fb1c14030cfb10b7d017e76e814f1da5014614e8ebe80930604075808d0112191c36a8194801f11140e7812500fa003c0068fa5084e13f420e80488097018c01f80fa808b01140b0816b1b6901166dd814f1b71006e6d1814f1b49005e03d80c48017002c00b804500961f442e080170096006c3ce80f28097005c00580d50096308429b849100c2017c06480450135012e051804b002e034c053801b0f3a086c06080510152355c50340c1802e006c3ce804502e206bc060821b1aae287a060c3ed07e23d12054c01701a6086c027801b0f3a01446ab89010182256a025c04b03a2005c06a85b3025e077c2c9804f014e028c00d888703e20382030c01700361e74022819d1e2d012e2c981d1002e035402780a70146006c3ce800b00c2077c2d9812f02060a6c30c81a31be6044c08483cb009645cc16280a88213164c0a2810902fd044e0af890e82130b6419087090f3605548098acc8207005c06a80c70b660f7c1da815d03be034c022810302f20a2427e805f0361040e09785b303be164c00b80d5009e029c051801b0016146c28483cb00960386162806922e602a407089cb128e41d44e740e187ea301c4aa40a993ba272434d89e4813f0b644124067853a1d7c14d4045802e01140058695018e16c42da809f022d011600b80d30436029c02280e90146006c382806700a2355c4ad8add140d019e00b800b0d2a034c10d80a703be028c00d804501d201b40278d571206257450482ad05b22b92022c00b002e1a5402284910db602a4033812f0baa0cfc2de4067802e034c05380450152038400d81350e0a040c02780668207032402a40e1802e034c10d40a9808a002c00b86950b62027e06a8c20808b002c00b869503a2035402285b702b9011600580170d2a1b6c06981d10c7216d410d80a7009e006c382809e8037073c0058017007e206c03c4017802e011400d918b025e02a200dc00b0036035c00b8cf301c1011600b800b0036035c679804501c3025473685ba808b005c8c5804501533d7c66a81671ea1011600d85b50436002c00d80d7008a08842da80172316013c053809f9aae077c033c067144e01445104067945201444808a25107a281a00bc00b0036035c0e7840f002e14c40a080a90aaa15ca00bc035012a05441ea80168037019c00d80f300e6335200dc067012a01cc068809f012a006c2db8cd480370ef400d409f8b6a16c461081d080cf019c1b980671a7a01cc0058017039e2bd4579800b0dae16ec20782768037332464f8cd119a6330c1f380b10e721dd40cf8c968017006c00580f3013d02d605a8107021207a205ac1830c8e166436f86b10356043c05a40c587d2015c0fe87510172044c359872500b9002e00581f901aa1e1c5ec8c8c8037055c005c00902b6018c00d80c51b2e002c2df401b82b6002403180d50ace040c6cc849909260edc22d80c71f3e1dcc070801a82af155c0bb918b03c6055c297857282bf044c08788de829737f40a78e08824701fc1af411d83b20dca07dc819023903e67668ed102c23b2a005c0f90b6e002a07cc0fb0b6e00cc07c80c900661f446cc81f52352406207dc5b700661e7407cc0170011002e019815b0fa2002a079c03301f2057c04a8e53044216dc02282c503e2276403980f281f300cc06a80fb0246056c729803f0ef20b140f889d901f2058468f83c31e99048e07d80d301aa00cc34a85b5029616dc27b821b1aae286207dc0d301aa00cc7708f451a4e35ec02b807b01f61a542da8f3504023d741f880b90d621c7438c85b7039103ee770815b1eb2394c3c240518296048a00bc01701f61b5a00bc445006a103c0e7817702a2128c00b835f0a8e0034028412382463d120fcc0c707ba0f6c2db8493022d03b605180ec82bf057c0fc8cbb029e330a0fcc15f02ce05cc79641f7829237da028c17700a20544007872c81df14d407741f5881e07020b8cf691eba05847a7415b82b63cd479681611e79056e0b88f4502b63d620b8c14f02d63d2a003c171000d07ce3558006823b047400341938326001a0d3c1a7000d066e0cd800680a3014400341c18382001a055c0ab000d01f603e80068093012400340a5814a001a0acc159000d071e0e3800683df151400341ed83de001a0f5c5db000d079e421800683c711ac00341e18ff6001a0efc6f7000d07660ec800683ab1934003415782ae001a0e9cf85000d07465948006839f133c00341cd88c6001a0d2c471000d05f6237800682f7) (ReplayFast.packedGroup 6 0x12655f8ac720ea2672023c0490066011c005404982522a32023c02b158e0324019840f009e24cc42f8709169a028c4ce404587da359201fc3e707e2359a01dc9e3157e268428f8a28805704f409a81e6803704bc00d8135038d006e00d812f1f9e15c40d280ef03d9006e09781d9003600ec00e8049008a00fc316812f1f9e14d400d829103c2028c16c804701462b344d484c705ea00aa024c045003607842c980a30076007402489a1099a2282024c01b01460784148812f1f9e00fc29a803b008a007416c804705ee18b40d284c5005601244b0822704e210ac38584ab0d7e071c40a8994809315c4097883501ea09f2015c0f103c2006c2b8812f034a04448ca907b094a01b408b8095005601ac229814c808f293c4b7860f0bf2089c0c489f2808b04bc7e7803f0a6a006c14881e1009e028c01d85f903120074471890b1272241c113813a807f006c0978571106a06940ea860502da01fc2ae403b825e0a4c7e781ed0a6a066a00dc12f03b2006a01bc9a909962b1a00dc1a5025e02ac2b8803b011e028c02781e1106a066404b801b006d00ee01d803d814e007201dc1d50ae204bc18d81a50ca6177c14b401b834a04bc0558571014e07840568593003600f400e803f159a2af44d48941022245a425581650d9200ec52a403f808e00fc02280cb09562ad2023c9390196238a022c1a5007e043c71480cb02ca1b2455a8a4f00771afc01d87bc807f06944ca89a121363fcc3cf822f02ee1afc4b781a10f79006e0978571015a07842c980a70036299a01dc0e9007500f609781d880370694055801d12f6244453d87df0956006c35e87bd16aa03a451a803b82ee2c8a00dc4cd1f021e6c3b881630a26006c5384037825e3f3c0f0894b13be3fd430f853503a900ae2b8812f100a0782011c2d9127d006e08285e50149005e704816b1c1900460a58e02801b073c0bd8116800b00140578033002e0044002800d015a208c04d4011802e034c0be81cd01da001400683dd002200cc05180a70176069429685b10f0e2084337821b0046006c4a180550286283c83a8a088047013400dcee9016601e476f4017802200cc0244011801a00cc0e6817d102e00fc06b400d839a05f40068033231639b42df400d81aa00cc0be8175015e00160be80330022003406a80ff0046053c68e817d0066004400681cd01da03fc00b803d000a008c0a7801b1bca06b46ee401b82fa06940538033002200340e680d301aa018c07f8017005600ec01e8005004600dc0a78d7102fa053c0c0807b008a006c0628d9e808b01ec1f4805b029e036c0a485990e721ac439180b1016e1abc1e1811100ba3a7474f852d104100de0a7816100be03e468c8d6d04da01cc74d4023839a003400b803d000a060401d802b02fa00cc07f806301aa034c07680110046011401b816b0a5635dc6908e01078201ec02980db0e3e0d4201bc0f903763cba011c1cd001a005c01e8005030200ec015817d006603fc03180d501a603b400880a7034a008c01b8ecb1bea35ac68a8db500a601ec06d86570b321aa43588091013202e4113801c806f05f40d28033001a03540e68063002e00f405380a3002203b40118005008e0184028803704820a72011c1d7020214b40114061834a029c0e680a3002205f400680ed01aa00cc031804700a20a7407f8017077e0f04033806080a3003400b803d02fa00cc07f81cd00c6035407681bd105e14b408080bd13b1011e14d8def1a1e0f040234017801a05f401980ff039a018c06a80d301da004405381a500a201a400b85730aa6079403e814f00f209b414d8f0880fb023403e8d78811b01547998d250782286203ec3ed1ea901e60a78d7103263474750807387d201ec3a8401780e63d4c0a780f91d3637e468c80171ad901ce0b581611e6501a62c6884880bf0a6c046405182fa06940198023001a03fc0e6806300220144296805f01f2053c0b58eda80bf0734006817d034a00cc0088051201a0014011852d01fe018c0dd819080a303fc03180d501a603b402785c10ece0014028805f00c207744ec809913c1018668d814f1a45017e0ed806113b201a41e080891d3a37ec79880c51add0146028805f00c30f0c0e1405199fe053c680402380463fd427185c0804716fc19985bc801b00cc05380bb034a05f40bb8023084610642128e53001a06cc03f829d0536046406b811b05720aec251857f0b7a15ec2c84023802200cc0be80230261013611382291365008e0be8033039a462c030401180660044011817d039a01848c580330022008c024c17d02e9008e0088033014607340be842500e6048a008c03302fa03fc0be81cd0066018c06a80d301da0044027804d00f23984015803d000a0604011837105b604b44ec8069013a03c40ca86d31a5a01240288d7300b634e2028c08903ee0f1404481491c0d008e0be804d00f20734019806301aa034c0768023014e069402880671afa3d1c02b80a91dc5019e0d2817d0a5a20842b9894b1f5a211c15f8066809b00cc0d281cd02fa013406a85c10b7a154c2b98533105e001416d89d9224a01f40d68e9880fb01f40e281ad19f901f60d68ea6809b01340be81cd0066018c06a80d301da008c03e8ee31bce357c6818ecd1d023b5c2d8807b0062154410580b480fb0694011817d039a03b406980d50066))) (q (q (ReplayFast.packedGroup 5 0x5ec005858f0b1634fc00e85b7003601dc0e78583010e031c053904f01ba04e4038400f8016160c0438005001242ac01a80e2801b00141a9817d018e013c001800d002e006482b400b809e00140be8c03001607cc1a98675001200942ec85c7008200640f590568017001403a8038800f011c0038f0b007e3c72003c1bf008a3c42001c003001600441d280ab0146003c001800700063d7a008c0031ebe0124001c011009600141d380111ec20e8c79d8c5d18b6000c0bd807700ea028c06a80df017604ac696801f01ca01441e284a3077a40947b1401181aa000c0218005074605ec1d380750146034c095802d01b2015c1f481531e8634d401883c100f6004401381368007034c0218003000a0e8c1d380d5009a3d8477481b51d55014603d80310a423ba40c7871b0d5a1a7441981bb03ae3d8c806834e809b016c01683e902a63d0c69a8031078201ec0c38011026e042c013c4f9004d00b66c48cdb005a35c2021c005073a0e8c1d38f491e663d4c01680428097034c6c0400f8382076435d4007800a01241d28f41001e069c00180d501a6028c0038d3303960f047fc404981a6003c0248d891ea60fa402340499b0e003c0a98f5080870354692400f800a0e7c1cc80d51ebe3d047b5802d1a65000e704800302fa382a001c043000637f40078e0d028e05846428e030096382a007c043000637f45bc8b7d0d2a003c64281671c05010e0018dfd009201340288e0302ce010c6424051809a01240ec918a809b0124706814702c232147018dcf0b7d004602b80108093000c1a98dfc802f05f40558f9e80230fa40c640038006004400580d519ce005c1cf802d1c19005e00180d519ce034c69d83691c05004600183490092005c2be801080930e741d38e031c1a054c69d802d019e339a001cc8502e6000c707804900a20e6c701806f02420132028cc851c1a06dc6f0404d8b623842024cded190a0d24004848f1e4e33bc0dc8dd6803b073c0bd81d0802b029c00e804f0092013417b800b126a024c19089a10e121e6c00a80470d3631642c9821b12c10136005802b1351012602689a6802b013c05181cf02f6006c4d388e310be1c24207879b002a116c2f287b7008d00560bd8169009e24d417b83210e161afc06980d1039e019424e88e302ee07640248015132a0f1c3de896f01d20b9c830835900a225ec08f87930266020419640519ba2011a024c953169626541a9816e804b15ac0124043874a0012012c0c70092010c01240498a5e14b40f94005800a002a01ac08306aa00d2023c005008e0764051800b00560124562804d834a006c0054047825e2b1409e80470146) (ReplayFast.packedGroup 4 0x2af2003c0070022278a003c04f007a44ac002817d005600240e7840f21021c245a689e8800300f4001800502fa05dc00482f50056003c0e7840f00160b648b387090e162d3435f8abd0fda1ef404280e920c2074c1ac800714f60164000836f024e390a003c03d000a00ac00480a3006e21da000c5d922f6103c0ec81cf05ce000c0bb8005026614640008813032e128c2d9818b103a0db4003400b801e103c0e78003001605dc002802b0012013c4a087ad1222011c017805909de241c00980f70051003e027800f12720046005803d000a00ac004804f180e41d43e9400f807a002416c8c0704820034002802b1599003601e82d90006002c00482f5027e1964266885f20ea1eb44508021017e027c38485e7021a041c0c28ab514e21fb4614808b011228a432382070465002e002801b009e24fc01e82d900160024002801b180e2b2a005c00502fa002401e82f5003600ac02781cf081e008c1908709169a2b4a004c0a3000a05f400a4003807a028c002817d002a013c005858f225600ac001800502fa013c60390810e1224e44a081cf2221000e001800b000a05f41a98009050e00942db80cd0bb20032001c00f05b2002c051800301a600cc2c780150b66301c10d803a801f0044002801d02f6073c00585b7001d00460028353000a)) (q (ReplayFast.packedGroup 2 0x489590810e123e0426680a1216a179408281eb00220004003803d0006002417a804f12722d1c55a4001807a000c00482f50002004400584cd001e008404f85e5020a07ac00683c71569003e008800b000a05f401e8009009e24e448581cf081e0f22005c009007a0bd4002802b0006013c4a08a55078e) (ReplayFast.packedGroup 1 0x2001c01e804f0006002417a80050056002c4a08b471579002e004803d009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26191 : (runProg 6 (evenMask 217) (s26191,get4 s26191 0) p26191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h62 h64 h72 h76 h80 h83 h88 h103 h104 h106 h120 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s26191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4340 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1158,(R (R Z5530 u62 62) u126 126),Z1158,Z1158⟩,⟨Z2041,(R Z6494 u28 28),Z2041,Z2041⟩,⟨Z3033,Z7364,Z3033,Z3033⟩⟩,⟨⟨(R u65 Z233 65),Z4552,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1396,Z5719,Z1396,Z1396⟩,⟨(R u45 Z2301 45),(R Z6757 u44 44),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u120 Z3299 120),(R (R (R Z7570 u83 83) u88 88) u104 104),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u106 Z505 106),(R Z5107 u103 103),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1568 29),Z6024,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),(R Z6973 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3589,(R (R Z7689 u28 28) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5260 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,(R Z6352 u83 83),Z1822,Z1822⟩,⟨Z2731,(R (R Z7151 u64 64) u104 104),Z2731,Z2731⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4386,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1200 u83 83),(R Z5563 u103 103),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u106 Z2175 106),(R Z6538 u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3052,(R Z7496 u83 83),Z3052,Z3052⟩⟩,⟨⟨(R u72 Z289 72),Z4600,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1469 29),(R Z5753 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),(R Z6823 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3335,(R (R Z7596 u64 64) u83 83),Z3335,Z3335⟩⟩,⟨⟨Z555,Z5148,Z555,Z555⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6066,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2525 49),Z7003,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3642,(R (R Z7712 u28 28) u44 44),Z3642,Z3642⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5301 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1858,Z6386,Z1858,Z1858⟩,⟨(R u120 Z2815 120),(R (R Z7227 u28 28) u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4440 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,(R (R Z5615 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2205,Z6582,Z2205,Z2205⟩,⟨Z3093,(R (R Z7515 u28 28) u44 44),Z3093,Z3093⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4688 u62 62) u126 126),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1491 93),(R Z5827 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),(R Z6848 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3454,(R (R (R Z7636 u28 28) u44 44) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5192 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6134,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,(R Z7084 u28 28),Z2575,Z2575⟩,⟨Z3704,(R (R Z7753 u44 44) u64 64),Z3704,Z3704⟩⟩,⟨⟨(R (R u20 Z1013 20) u28 28),(R Z5446 u103 103),(R (R u20 Z1013 20) u28 28),(R (R u20 Z1013 20) u28 28)⟩,⟨Z1937,(R (R Z6424 u44 44) u83 83),Z1937,Z1937⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R (R Z7271 u64 64) u104 104),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩,(R (R Z4181 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4505 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1354,Z5667,Z1354,Z1354⟩,⟨Z2241,(R Z6634 u44 44),Z2241,Z2241⟩,⟨Z3211,(R (R Z7539 u44 44) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z434 65),Z5070,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1527 93),(R Z5984 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6910 u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3506,(R (R (R Z7660 u44 44) u88 88) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5233 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1765,Z6210,Z1765,Z1765⟩,⟨Z2628,(R (R Z7111 u44 44) u88 88),Z2628,Z2628⟩,⟨Z3763,(R (R Z7807 u64 64) u104 104),Z3763,Z3763⟩⟩,⟨⟨Z1114,(R (R (R Z5486 u62 62) u103 103) u126 126),Z1114,Z1114⟩,⟨Z1975,(R (R Z6462 u88 88) u104 104),Z1975,Z1975⟩,⟨(R u106 Z2992 106),(R (R Z7331 u64 64) u83 83),(R u106 Z2992 106),(R u106 Z2992 106)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4352,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1165,Z5536,Z1165,Z1165⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z6504 u28 28) u104 104),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3038,(R (R Z7376 u64 64) u104 104),Z3038,Z3038⟩⟩,⟨⟨Z256,(R Z4558 u103 103),Z256,Z256⟩,⟨(R Z1410 u83 83),(R Z5726 u103 103),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u109 Z2314 109),(R Z6795 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u120 Z3310 120),(R (R Z7575 u83 83) u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u12 Z515 12),Z5114,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1582 93),Z6032,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),(R Z6980 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3614,(R (R Z7696 u28 28) u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5266 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1830,(R Z6360 u28 28),Z1830,Z1830⟩,⟨(R u120 Z2764 120),(R Z7162 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4399,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1212 20),(R (R Z5575 u62 62) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u106 Z2179 106),Z6546,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3079,(R Z7502 u88 88),Z3079,Z3079⟩⟩,⟨⟨Z298,(R (R Z4616 u62 62) u126 126),Z298,Z298⟩,⟨(R u29 Z1473 29),(R (R Z5781 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),(R (R Z6831 u28 28) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3372,(R (R Z7608 u83 83) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z559 u76 76),Z5159,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u80 Z1638 80),Z6082,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2531 49),(R Z7010 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3651,(R Z7718 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z5312 u62 62) u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1865 u104 104),(R Z6400 u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2822 120),(R (R Z7237 u64 64) u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4463 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1333 u28 28),(R Z5626 u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2212 u44 44),Z6592,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3097,Z7522,Z3097,Z3097⟩⟩,⟨⟨Z340,(R (R Z4723 u62 62) u126 126),Z340,Z340⟩,⟨(R u93 Z1495 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2396 45),(R (R Z6856 u44 44) u104 104),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3462,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z671,Z5212,Z671,Z671⟩,⟨Z1712,Z6148,Z1712,Z1712⟩,⟨(R u49 Z2587 49),(R Z7088 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3719,(R (R Z7775 u64 64) u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u93 Z1070 93),Z5458,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,(R Z6432 u83 83),Z1946,Z1946⟩,⟨(R u113 Z2927 113),(R Z7307 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4510,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1358,Z5679,Z1358,Z1358⟩,⟨Z2273,Z6660,Z2273,Z2273⟩,⟨Z3237,(R Z7543 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z459,Z5091,Z459,Z459⟩,⟨(R u93 Z1532 93),Z5992,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2468 80),(R Z6946 u83 83),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3536,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u80 Z755 80),Z5238,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1789,(R Z6242 u83 83),Z1789,Z1789⟩,⟨(R u120 Z2659 120),(R Z7124 u28 28),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3793,(R Z7819 u44 44),Z3793,Z3793⟩⟩,⟨⟨Z1139,(R (R Z5508 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1984,(R Z6470 u88 88),Z1984,Z1984⟩,⟨Z3005,(R Z7337 u88 88),Z3005,Z3005⟩,(R (R Z4246 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4364 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1172,Z5542,Z1172,Z1172⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6512 u28 28),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3044,(R Z7394 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R Z270 u8 8),Z4568,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1443,Z5740,Z1443,Z1443⟩,⟨(R u109 Z2318 109),(R (R Z6806 u83 83) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,(R (R (R Z7580 u28 28) u83 83) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z5136 u62 62) u126 126),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1592 93),(R Z6050 u83 83),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),(R (R Z6984 u28 28) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3618,(R Z7701 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z900,Z5279,Z900,Z900⟩,⟨(R Z1840 u44 44),Z6366,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2785 u126 126),(R Z7203 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4415 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1261 29),(R (R Z5586 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2184 106),Z6556,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3085,(R Z7506 u88 88),Z3085,Z3085⟩⟩,⟨⟨Z318,(R (R (R Z4641 u62 62) u103 103) u126 126),Z318,Z318⟩,⟨(R u29 Z1483 29),(R (R (R Z5794 u62 62) u103 103) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),(R Z6836 u28 28),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3384,(R (R (R Z7617 u44 44) u64 64) u83 83),Z3384,Z3384⟩⟩,⟨⟨(R Z563 u76 76),(R Z5166 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1645,(R Z6118 u83 83),Z1645,Z1645⟩,⟨(R u113 Z2551 113),(R Z7017 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3672,Z7736,Z3672,Z3672⟩⟩,⟨⟨(R u20 Z993 20),Z5425,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1870 u104 104),(R (R Z6408 u28 28) u83 83),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u120 Z2867 120),(R Z7243 u28 28),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4470,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1344,Z5642,Z1344,Z1344⟩,⟨Z2225,(R (R Z6602 u44 44) u104 104),Z2225,Z2225⟩,⟨Z3102,(R Z7530 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4731 u62 62) u126 126),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1499 93),(R (R Z5868 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),(R Z6864 u44 44),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3467,(R Z7646 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R Z693 u16 16),Z5219,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1737 u42 42),(R Z6168 u64 64),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2591 49),Z7092,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3735,(R (R Z7781 u44 44) u64 64),Z3735,Z3735⟩⟩,⟨⟨(R u93 Z1083 93),Z5464,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1960,(R (R Z6446 u64 64) u83 83),Z1960,Z1960⟩,⟨(R (R Z2967 u42 42) u62 62),(R Z7313 u44 44),(R (R Z2967 u42 42) u62 62),(R (R Z2967 u42 42) u62 62)⟩,Z4198⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4530,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R Z1381 u28 28),(R (R Z5696 u62 62) u126 126),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u106 Z2280 106),(R Z6688 u64 64),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3259,(R Z7547 u44 44),Z3259,Z3259⟩⟩,⟨⟨(R u12 Z471 12),Z5096,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1554 29),(R Z6000 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2480 80),Z6950,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3559,(R (R (R Z7672 u44 44) u64 64) u88 88),Z3559,Z3559⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5246,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1812 u103 103),Z6260,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2671 120),(R Z7136 u64 64),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3816,(R (R Z7832 u44 44) u64 64),Z3816,Z3816⟩⟩,⟨⟨(R Z1144 u88 88),Z5515,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1996,(R Z6478 u88 88),Z1996,Z1996⟩,⟨Z3018,(R (R Z7345 u28 28) u104 104),Z3018,Z3018⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4374,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1196 u83 83) u88 88),(R Z5551 u103 103),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R u106 Z2164 106),(R Z6526 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3048,(R Z7492 u83 83),Z3048,Z3048⟩⟩,⟨⟨(R u72 Z285 72),Z4586,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5745 u62 62) u126 126),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2322 109),(R (R Z6817 u64 64) u83 83),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,(R (R Z7589 u83 83) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z531,Z5142,Z531,Z531⟩,⟨Z1604,(R Z6058 u28 28),Z1604,Z1604⟩,⟨(R u113 Z2521 113),Z6995,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3633,(R (R Z7706 u28 28) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z927,(R Z5286 u103 103),Z927,Z927⟩,⟨Z1848,Z6378,Z1848,Z1848⟩,⟨Z2804,Z7209,Z2804,Z2804⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4424,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1287 93),Z5602,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2188 106),(R Z6574 u44 44),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3089,(R (R Z7511 u64 64) u88 88),Z3089,Z3089⟩⟩,⟨⟨(R Z323 u8 8),(R Z4648 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1487 93),(R (R Z5809 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,(R Z6840 u104 104),Z2382,Z2382⟩,⟨Z3434,(R (R Z7631 u64 64) u83 83),Z3434,Z3434⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z5181 u62 62) u126 126),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6126 u28 28),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7060 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3689,(R Z7743 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u20 Z1001 20),Z5434,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u109 Z1917 109),(R Z6416 u83 83),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7251,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4484 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1348,Z5657,Z1348,Z1348⟩,⟨Z2237,(R Z6610 u104 104),Z2237,Z2237⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7534,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z406,Z5062,Z406,Z406⟩,⟨(R u29 Z1503 29),Z5976,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2433 u103 103),Z6887,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3498,(R (R Z7653 u44 44) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u80 Z710 80),Z5224,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u106 Z1753 106),(R Z6190 u28 28),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2612 113),(R (R Z7106 u64 64) u83 83),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3759,(R (R Z7797 u44 44) u104 104),Z3759,Z3759⟩⟩,⟨⟨Z1101,(R (R Z5479 u62 62) u126 126),Z1101,Z1101⟩,⟨(R Z1971 u104 104),(R Z6454 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u106 Z2982 106),(R (R Z7320 u83 83) u88 88),(R u106 Z2982 106),(R u106 Z2982 106)⟩,Z4212⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4546 u62 62) u126 126),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1389,(R (R Z5705 u62 62) u126 126),Z1389,Z1389⟩,⟨(R u45 Z2297 45),(R Z6724 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u120 Z3295 120),Z7552,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u106 Z495 106),Z5101,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1564 29),Z6008,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2498 49),(R Z6958 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3566,(R (R Z7684 u64 64) u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5255,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1817 u103 103),(R Z6290 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2708 113),(R Z7144 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3823⟩,⟨⟨Z1148,Z5523,Z1148,Z1148⟩,⟨Z2003,(R Z6486 u88 88),Z2003,Z2003⟩,⟨Z3029,Z7356,Z3029,Z3029⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4346,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1160,Z5531,Z1160,Z1160⟩,⟨(R Z2052 u8 8),(R Z6498 u28 28),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3034,(R Z7369 u64 64),Z3034,Z3034⟩⟩,⟨⟨Z244,Z4553,Z244,Z244⟩,⟨(R Z1407 u83 83),Z5722,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u45 Z2304 45),(R Z6768 u28 28),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3300,(R (R (R Z7571 u44 44) u83 83) u88 88),Z3300,Z3300⟩⟩,⟨⟨(R Z506 u76 76),Z5109,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1569 29),(R Z6026 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2509 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3591,(R (R Z7690 u28 28) u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5262,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1824,(R Z6354 u88 88),Z1824,Z1824⟩,⟨Z2734,(R Z7152 u44 44),Z2734,Z2734⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4388,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1202 20),(R (R (R Z5564 u62 62) u103 103) u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u106 Z2176 106),(R Z6540 u104 104),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3054,(R Z7497 u83 83),Z3054,Z3054⟩⟩,⟨⟨Z290,Z4602,Z290,Z290⟩,⟨(R u29 Z1470 29),Z5760,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3337,(R Z7599 u83 83),Z3337,Z3337⟩⟩,⟨⟨Z556,(R Z5149 u103 103),Z556,Z556⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6070 u104 104),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z7004,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3644,(R (R Z7713 u28 28) u44 44),Z3644,Z3644⟩⟩,⟨⟨(R Z932 u84 84),Z5302,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1859,Z6388,Z1859,Z1859⟩,⟨(R u120 Z2817 120),(R Z7228 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4446,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1327,(R Z5617 u103 103),Z1327,Z1327⟩,⟨Z2209,Z6584,Z2209,Z2209⟩,⟨Z3094,(R Z7516 u28 28),Z3094,Z3094⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4702 u62 62) u126 126),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1492 93),(R (R (R Z5830 u62 62) u103 103) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2393 45),(R Z6849 u44 44),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3455,(R (R Z7637 u28 28) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5208,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6136,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z7085,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3706,(R Z7758 u64 64),Z3706,Z3706⟩⟩,⟨⟨Z1042,(R (R Z5452 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1940,(R Z6426 u83 83),Z1940,Z1940⟩,⟨(R u49 Z2895 49),(R Z7272 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4182 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4506 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1355,(R Z5672 u103 103),Z1355,Z1355⟩,⟨(R u106 Z2269 106),(R Z6638 u44 44),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3232 u64 64),(R Z7540 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5071 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1528 93),(R Z5986 u28 28),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6918,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3514,(R (R Z7661 u88 88) u104 104),Z3514,Z3514⟩⟩,⟨⟨(R Z747 u16 16),Z5234,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1770,Z6212,Z1770,Z1770⟩,⟨(R u20 Z2643 20),(R (R Z7117 u64 64) u88 88),(R u20 Z2643 20),(R u20 Z2643 20)⟩,⟨Z3764,(R (R Z7811 u64 64) u104 104),Z3764,Z3764⟩⟩,⟨⟨Z1117,(R (R Z5497 u62 62) u126 126),Z1117,Z1117⟩,⟨(R Z1976 u104 104),(R (R Z6464 u88 88) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2994 u126 126),(R (R Z7332 u28 28) u88 88),(R Z2994 u126 126),(R Z2994 u126 126)⟩,(R Z4223 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4358,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1167,Z5539,Z1167,Z1167⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z6506 u28 28) u44 44),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3041,(R (R Z7382 u44 44) u64 64),Z3041,Z3041⟩⟩,⟨⟨Z265,(R Z4559 u103 103),Z265,Z265⟩,⟨(R Z1411 u83 83),(R Z5729 u103 103),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u109 Z2315 109),(R Z6798 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3313 u126 126),(R (R Z7576 u83 83) u88 88),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z5125 u62 62) u126 126),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1583 93),Z6036,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3615,(R (R Z7697 u28 28) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5274,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1831,Z6362,Z1831,Z1831⟩,⟨(R u120 Z2772 120),(R Z7169 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3859⟩⟩,⟨⟨⟨Z35,Z4402,Z35,Z35⟩,⟨(R (R Z1225 u8 8) u56 56),Z5576,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u106 Z2180 106),Z6548,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3080,(R Z7503 u88 88),Z3080,Z3080⟩⟩,⟨⟨Z300,Z4618,Z300,Z300⟩,⟨(R u29 Z1475 29),(R (R Z5788 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2338 45),(R Z6833 u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3373,(R (R (R Z7611 u64 64) u83 83) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z560 u76 76),Z5162,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1639,Z6084,Z1639,Z1639⟩,⟨(R u49 Z2532 49),(R Z7011 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3652,(R Z7733 u104 104),Z3652,Z3652⟩⟩,⟨⟨Z962,Z5418,Z962,Z962⟩,⟨(R Z1866 u104 104),(R (R Z6402 u83 83) u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2828,(R Z7239 u28 28),Z2828,Z2828⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4464 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1335,(R (R (R Z5630 u62 62) u103 103) u126 126),Z1335,Z1335⟩,⟨(R Z2214 u44 44),Z6596,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3098,(R Z7523 u104 104),Z3098,Z3098⟩⟩,⟨⟨Z343,(R (R Z4724 u62 62) u126 126),Z343,Z343⟩,⟨(R u93 Z1496 93),(R (R Z5860 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2397 45),(R Z6857 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3463,(R Z7643 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z688,Z5213,Z688,Z688⟩,⟨(R Z1733 u42 42),Z6150,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2588 49),Z7089,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3722,(R Z7776 u44 44),Z3722,Z3722⟩⟩,⟨⟨(R u93 Z1076 93),Z5461,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,(R Z6434 u83 83),Z1948,Z1948⟩,⟨Z2942,(R Z7308 u88 88),Z2942,Z2942⟩,Z4188⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4516,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1359,(R Z5681 u103 103),Z1359,Z1359⟩,⟨Z2274,Z6662,Z2274,Z2274⟩,⟨Z3242,(R Z7544 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u12 Z460 12),Z5092,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1534 93),Z5994,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2471 80),(R Z6947 u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3540,(R (R Z7667 u44 44) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u80 Z757 80),(R Z5239 u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1791,(R Z6246 u88 88),Z1791,Z1791⟩,⟨(R u120 Z2660 120),Z7128,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3794,(R (R Z7822 u44 44) u64 64),Z3794,Z3794⟩⟩,⟨⟨Z1140,Z5509,Z1140,Z1140⟩,⟨Z1986,(R Z6472 u88 88),Z1986,Z1986⟩,⟨Z3006,(R Z7341 u88 88),Z3006,Z3006⟩,(R (R Z4247 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4366,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1174,(R Z5543 u103 103),Z1174,Z1174⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6520 u28 28),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3045,(R (R Z7489 u83 83) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u72 Z276 72),Z4580,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1446,(R (R Z5741 u62 62) u126 126),Z1446,Z1446⟩,⟨(R u109 Z2319 109),(R (R Z6807 u28 28) u83 83),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,(R (R Z7582 u28 28) u83 83),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z522 12),Z5137,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1593 93),(R Z6052 u83 83),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),(R Z6987 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3619,(R Z7703 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z901,Z5282,Z901,Z901⟩,⟨Z1841,Z6367,Z1841,Z1841⟩,⟨Z2787,(R Z7204 u28 28),Z2787,Z2787⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4416 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1278,Z5589,Z1278,Z1278⟩,⟨(R u106 Z2185 106),(R Z6566 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3086,(R Z7507 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z320,(R (R (R Z4642 u62 62) u103 103) u126 126),Z320,Z320⟩,⟨(R u93 Z1484 93),(R Z5795 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6837 u28 28),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3385,(R Z7618 u83 83),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R Z5170 u62 62) u103 103) u126 126),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u80 Z1648 80),(R Z6120 u83 83),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2552 113),(R (R Z7021 u44 44) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3675,(R Z7740 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z5429 u62 62) u126 126),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u45 Z1873 45),(R Z6410 u83 83),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2868 120),(R (R Z7247 u28 28) u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4472,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1345,(R (R Z5645 u62 62) u126 126),Z1345,Z1345⟩,⟨Z2233,(R (R Z6604 u44 44) u104 104),Z2233,Z2233⟩,⟨Z3103,(R Z7531 u104 104),Z3103,Z3103⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4732 u62 62) u126 126),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1500,(R (R Z5872 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u109 Z2420 109),(R Z6865 u44 44),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3488,(R Z7647 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5220 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u106 Z1749 106),Z6178,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2602 113),Z7093,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3739,(R Z7786 u64 64),Z3739,Z3739⟩⟩,⟨⟨(R u93 Z1088 93),Z5467,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1967,(R (R Z6448 u64 64) u83 83),Z1967,Z1967⟩,⟨(R Z2970 u42 42),Z7314,(R Z2970 u42 42),(R Z2970 u42 42)⟩,Z4202⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4532,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R Z1383 u28 28),Z5697,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u106 Z2282 106),(R Z6700 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3260,(R Z7548 u44 44),Z3260,Z3260⟩⟩,⟨⟨Z476,Z5097,Z476,Z476⟩,⟨(R u29 Z1555 29),(R Z6002 u44 44),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2482 u104 104),(R Z6951 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3560,(R Z7673 u88 88),Z3560,Z3560⟩⟩,⟨⟨(R u80 Z806 80),Z5249,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1813 u103 103),(R Z6268 u44 44),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2678 u84 84),(R Z7137 u104 104),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3817,(R Z7851 u64 64),Z3817,Z3817⟩⟩,⟨⟨(R Z1145 u88 88),(R (R Z5519 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1998,(R Z6480 u88 88),Z1998,Z1998⟩,⟨Z3021,(R (R Z7346 u28 28) u44 44),Z3021,Z3021⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1197 u83 83) u88 88),(R (R Z5557 u62 62) u126 126),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R u106 Z2166 106),(R (R Z6530 u28 28) u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3049,(R (R Z7493 u83 83) u104 104),Z3049,Z3049⟩⟩,⟨⟨(R u72 Z286 72),Z4588,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5750 u62 62) u126 126),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2323 109),(R (R Z6818 u28 28) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3327,(R Z7591 u83 83),Z3327,Z3327⟩⟩,⟨⟨Z550,Z5145,Z550,Z550⟩,⟨Z1606,(R Z6060 u28 28),Z1606,Z1606⟩,⟨Z2522,Z6996,Z2522,Z2522⟩,⟨Z3635,(R (R Z7707 u28 28) u104 104),Z3635,Z3635⟩⟩,⟨⟨Z928,(R Z5289 u103 103),Z928,Z928⟩,⟨Z1852,Z6380,Z1852,Z1852⟩,⟨Z2805,(R (R Z7215 u83 83) u88 88),Z2805,Z2805⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4426,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1292 93),Z5605,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,(R Z6576 u44 44),Z2189,Z2189⟩,⟨Z3090,(R Z7512 u28 28),Z3090,Z3090⟩⟩,⟨⟨(R Z324 u8 8),Z4682,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u93 Z1488 93),(R (R Z5814 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),(R Z6841 u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3437,(R (R Z7633 u28 28) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z5182,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6128 u28 28),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7067 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3690,(R (R Z7747 u64 64) u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u20 Z1002 20),Z5437,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1920 u103 103),(R (R Z6418 u83 83) u104 104),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z7259,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,(R Z4160 u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4491,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1349,(R (R Z5661 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2238,(R (R Z6626 u64 64) u104 104),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7535,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),Z5064,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1505 29),(R Z5978 u83 83),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R Z6900 u64 64),Z2435,Z2435⟩,⟨Z3500,(R Z7654 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z722,(R Z5227 u103 103),Z722,Z722⟩,⟨(R u106 Z1755 106),(R Z6191 u28 28),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2613 113),(R (R Z7107 u28 28) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3760,(R (R Z7798 u44 44) u104 104),Z3760,Z3760⟩⟩,⟨⟨Z1107,Z5480,Z1107,Z1107⟩,⟨(R Z1972 u104 104),(R Z6456 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u106 Z2986 106),(R (R Z7321 u28 28) u83 83),(R u106 Z2986 106),(R u106 Z2986 106)⟩,Z4214⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4547 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1390,(R (R Z5707 u62 62) u126 126),Z1390,Z1390⟩,⟨(R u45 Z2298 45),Z6739,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3296,(R Z7556 u64 64),Z3296,Z3296⟩⟩,⟨⟨Z502,Z5103,Z502,Z502⟩,⟨(R u29 Z1565 29),Z6010,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),(R (R Z6959 u83 83) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,(R (R Z7686 u64 64) u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5256 u62 62) u126 126),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1818,(R Z6291 u64 64),Z1818,Z1818⟩,⟨(R u113 Z2713 113),(R (R Z7145 u44 44) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3824⟩,⟨⟨Z1149,(R Z5524 u103 103),Z1149,Z1149⟩,⟨Z2031,(R Z6488 u88 88),Z2031,Z2031⟩,⟨Z3030,Z7357,Z3030,Z3030⟩,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4347,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1161,Z5533,Z1161,Z1161⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6500 u28 28),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3035,(R Z7371 u104 104),Z3035,Z3035⟩⟩,⟨⟨Z247,Z4556,Z247,Z247⟩,⟨(R Z1408 u83 83),(R (R Z5723 u62 62) u126 126),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u45 Z2312 45),(R Z6778 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u120 Z3307 120),(R (R Z7572 u83 83) u88 88),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z512,Z5112,Z512,Z512⟩,⟨(R u93 Z1580 93),(R Z6028 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),(R (R Z6975 u44 44) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3595,(R Z7691 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5263,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1825,(R Z6356 u88 88),Z1825,Z1825⟩,⟨(R Z2757 u56 56),(R Z7154 u44 44),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4390 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1203,(R Z5565 u103 103),Z1203,Z1203⟩,⟨(R u106 Z2177 106),(R Z6542 u44 44),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R Z7500 u64 64) u83 83),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z292,(R (R Z4614 u62 62) u126 126),Z292,Z292⟩,⟨(R u29 Z1471 29),(R Z5762 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2329,(R Z6829 u28 28),Z2329,Z2329⟩,⟨Z3339,(R (R Z7606 u83 83) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z557,(R (R Z5155 u62 62) u126 126),Z557,Z557⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6078,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),(R Z7008 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3645,(R (R Z7716 u28 28) u44 44),Z3645,Z3645⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5305 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1860,Z6396,Z1860,Z1860⟩,⟨(R u120 Z2818 120),(R Z7229 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4460,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1328 u28 28),(R (R Z5623 u62 62) u126 126),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2210 u44 44),Z6586,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3095,(R Z7517 u28 28),Z3095,Z3095⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4703 u62 62) u126 126),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1493 93),(R (R (R Z5835 u62 62) u103 103) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z6850,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3456,(R (R Z7638 u28 28) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5209,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6142 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z7086,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3716,(R (R Z7769 u44 44) u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u29 Z1044 29),Z5453,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,(R Z6428 u83 83),Z1943,Z1943⟩,⟨(R u49 Z2907 49),(R Z7273 u44 44),(R u49 Z2907 49),(R u49 Z2907 49)⟩,(R (R Z4183 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4507 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1356,Z5674,Z1356,Z1356⟩,⟨(R u106 Z2270 106),Z6654,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3234 u64 64),(R Z7541 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z5072,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1529 93),(R Z5988 u28 28),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6920 u88 88),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3522,(R (R Z7662 u88 88) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R Z748 u16 16),Z5235,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1787,Z6214,Z1787,Z1787⟩,⟨(R u20 Z2648 20),(R Z7119 u28 28),(R u20 Z2648 20),(R u20 Z2648 20)⟩,⟨Z3765,(R (R Z7817 u64 64) u104 104),Z3765,Z3765⟩⟩,⟨⟨Z1128,Z5498,Z1128,Z1128⟩,⟨Z1981,(R (R Z6466 u44 44) u88 88),Z1981,Z1981⟩,⟨Z2999,(R Z7333 u88 88),Z2999,Z2999⟩,(R Z4224 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4362 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1169,(R (R Z5540 u62 62) u126 126),Z1169,Z1169⟩,⟨(R Z2107 u42 42),(R (R Z6508 u28 28) u44 44),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3042,(R Z7387 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z267,(R Z4560 u103 103),Z267,Z267⟩,⟨(R Z1412 u83 83),(R (R (R Z5730 u62 62) u103 103) u126 126),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u109 Z2316 109),(R Z6799 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,(R (R (R Z7577 u64 64) u83 83) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z517 12),Z5129,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1590 93),Z6046,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),(R Z6982 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3616,(R (R Z7698 u28 28) u44 44),Z3616,Z3616⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5275 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1834,Z6364,Z1834,Z1834⟩,⟨(R u120 Z2773 120),(R Z7181 u44 44),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4410,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,Z5578,Z1254,Z1254⟩,⟨(R u106 Z2182 106),Z6550,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3082,(R (R Z7504 u88 88) u104 104),Z3082,Z3082⟩⟩,⟨⟨Z314,Z4620,Z314,Z314⟩,⟨(R u29 Z1476 29),(R Z5790 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6834 u28 28),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3375,(R (R Z7612 u44 44) u83 83),Z3375,Z3375⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5163 u62 62) u126 126),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u80 Z1642 80),(R Z6100 u64 64),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2549 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3656,(R Z7734 u44 44),Z3656,Z3656⟩⟩,⟨⟨(R u20 Z990 20),Z5422,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1867 u104 104),(R (R Z6404 u83 83) u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2831,(R (R Z7240 u28 28) u104 104),Z2831,Z2831⟩,Z4134⟩⟩,⟨⟨⟨Z88,Z4466,Z88,Z88⟩,⟨Z1336,(R Z5631 u103 103),Z1336,Z1336⟩,⟨Z2223,(R Z6598 u64 64),Z2223,Z2223⟩,⟨Z3099,(R Z7524 u44 44),Z3099,Z3099⟩⟩,⟨⟨(R Z352 u103 103),Z4726,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1497 93),(R (R Z5862 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),(R (R Z6862 u64 64) u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3464,(R (R Z7644 u88 88) u104 104),Z3464,Z3464⟩⟩,⟨⟨Z689,(R Z5214 u103 103),Z689,Z689⟩,⟨Z1735,Z6154,Z1735,Z1735⟩,⟨(R u49 Z2589 49),Z7090,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3724,(R Z7777 u44 44),Z3724,Z3724⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1956,(R Z6436 u83 83),Z1956,Z1956⟩,⟨Z2946,Z7311,Z2946,Z2946⟩,Z4194⟩⟩,⟨⟨⟨Z141,Z4520,Z141,Z141⟩,⟨Z1360,(R (R (R Z5685 u62 62) u103 103) u126 126),Z1360,Z1360⟩,⟨Z2276,Z6668,Z2276,Z2276⟩,⟨Z3243,(R (R Z7545 u64 64) u104 104),Z3243,Z3243⟩⟩,⟨⟨Z465,Z5093,Z465,Z465⟩,⟨(R Z1552 u126 126),Z5996,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u80 Z2474 80),(R Z6948 u28 28),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3542,(R (R Z7668 u44 44) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u80 Z758 80),Z5241,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1799,(R Z6250 u28 28),Z1799,Z1799⟩,⟨(R u120 Z2665 120),Z7131,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3811,(R Z7823 u44 44),Z3811,Z3811⟩⟩,⟨⟨(R Z1142 u88 88),Z5512,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1987,(R Z6474 u88 88),Z1987,Z1987⟩,⟨Z3009,(R (R Z7342 u64 64) u88 88),Z3009,Z3009⟩,(R (R Z4248 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4370,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1190,Z5546,Z1190,Z1190⟩,⟨(R u109 Z2121 109),(R Z6522 u28 28),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3046,(R (R Z7490 u28 28) u83 83),Z3046,Z3046⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4583 u62 62) u126 126),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1452,Z5742,Z1452,Z1452⟩,⟨(R u109 Z2320 109),(R (R Z6810 u83 83) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3321,(R (R Z7583 u28 28) u83 83),Z3321,Z3321⟩⟩,⟨⟨Z525,Z5139,Z525,Z525⟩,⟨(R u93 Z1594 93),(R Z6054 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2518 113),Z6992,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3620,(R (R Z7704 u28 28) u64 64),Z3620,Z3620⟩⟩,⟨⟨Z908,(R (R Z5283 u62 62) u126 126),Z908,Z908⟩,⟨Z1846,Z6368,Z1846,Z1846⟩,⟨Z2801,Z7206,Z2801,Z2801⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4418,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1281 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2186 106),(R Z6568 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3087,(R Z7509 u88 88),Z3087,Z3087⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4643 u62 62) u103 103) u126 126),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1485 93),(R (R Z5805 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6838 u28 28) u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3390,(R (R Z7622 u64 64) u83 83),Z3390,Z3390⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5171 u103 103),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u80 Z1651 80),(R Z6122 u88 88),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2553 113),(R Z7026 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3680,(R (R Z7741 u44 44) u104 104),Z3680,Z3680⟩⟩,⟨⟨(R u20 Z996 20),Z5431,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u109 Z1905 109),(R Z6412 u83 83),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2871 120),Z7248,(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4476,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1346,(R (R Z5652 u62 62) u126 126),Z1346,Z1346⟩,⟨Z2235,(R Z6606 u104 104),Z2235,Z2235⟩,⟨Z3104,(R Z7532 u44 44),Z3104,Z3104⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5058,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1501 29),Z5954,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R (R Z6868 u44 44) u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3495,(R (R Z7651 u64 64) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R Z695 u16 16),Z5221,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1750,(R Z6182 u83 83),Z1750,Z1750⟩,⟨(R u113 Z2603 113),(R (R Z7099 u83 83) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3756,(R Z7793 u64 64),Z3756,Z3756⟩⟩,⟨⟨Z1091,Z5476,Z1091,Z1091⟩,⟨Z1968,(R (R Z6450 u28 28) u88 88),Z1968,Z1968⟩,⟨(R u106 Z2975 106),Z7318,(R u106 Z2975 106),(R u106 Z2975 106)⟩,Z4204⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4534,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1384 u28 28),Z5699,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2285,(R Z6719 u88 88),Z2285,Z2285⟩,⟨Z3261,(R Z7550 u44 44),Z3261,Z3261⟩⟩,⟨⟨Z491,Z5099,Z491,Z491⟩,⟨(R u29 Z1556 29),(R Z6004 u44 44),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),(R Z6952 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3563,(R Z7675 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5250 u103 103),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1814 u103 103),Z6270,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2682 49),(R Z7138 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3818⟩,⟨⟨Z1146,Z5520,Z1146,Z1146⟩,⟨Z1999,(R Z6482 u88 88),Z1999,Z1999⟩,⟨Z3026,Z7353,Z3026,Z3026⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1198 u88 88),Z5558,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2170 106),Z6534,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3050,(R (R Z7494 u44 44) u83 83),Z3050,Z3050⟩⟩,⟨⟨(R u72 Z287 72),(R Z4590 u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5751,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2324 109),(R (R Z6821 u88 88) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,(R Z7592 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z551,(R (R Z5146 u62 62) u126 126),Z551,Z551⟩,⟨(R (R Z1627 u16 16) u28 28),Z6062,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2523 49),(R Z7000 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3639,(R (R Z7708 u28 28) u104 104),Z3639,Z3639⟩⟩,⟨⟨Z929,(R (R (R Z5290 u62 62) u103 103) u126 126),Z929,Z929⟩,⟨Z1853,Z6382,Z1853,Z1853⟩,⟨Z2807,(R (R Z7216 u28 28) u83 83),Z2807,Z2807⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4432,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1293 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2203,Z6578,Z2203,Z2203⟩,⟨Z3091,(R Z7513 u28 28),Z3091,Z3091⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4686 u62 62) u126 126),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1489 93),(R (R Z5816 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2384 45),Z6842,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3451,(R (R Z7634 u28 28) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5185 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6130,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7082 u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3691,(R Z7748 u44 44),Z3691,Z3691⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z5441 u62 62) u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1924,(R (R Z6420 u83 83) u104 104),Z1924,Z1924⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R Z7265 u44 44) u104 104),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,Z4166⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4502,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1350,Z5662,Z1350,Z1350⟩,⟨Z2239,(R (R Z6628 u64 64) u104 104),Z2239,Z2239⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7537,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5065 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1506 29),(R Z5980 u83 83),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6906 u28 28),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3501,(R Z7655 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z724,Z5229,Z724,Z724⟩,⟨(R u106 Z1756 106),(R Z6192 u28 28),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2615 113),(R Z7109 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3761,(R (R Z7799 u44 44) u104 104),Z3761,Z3761⟩⟩,⟨⟨Z1108,(R Z5482 u103 103),Z1108,Z1108⟩,⟨(R Z1973 u104 104),(R Z6458 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2987,(R Z7322 u83 83),Z2987,Z2987⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4548 u62 62) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1392,Z5712,Z1392,Z1392⟩,⟨(R u45 Z2299 45),(R Z6751 u83 83),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3297,(R Z7565 u64 64),Z3297,Z3297⟩⟩,⟨⟨(R u106 Z503 106),Z5104,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1566 29),Z6016,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R (R Z6963 u83 83) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3574,(R (R Z7687 u64 64) u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5257,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1819,(R Z6292 u64 64),Z1819,Z1819⟩,⟨(R u113 Z2714 113),(R Z7146 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3825⟩,⟨⟨Z1154,Z5526,Z1154,Z1154⟩,⟨Z2032,(R (R Z6490 u64 64) u88 88),Z2032,Z2032⟩,⟨Z3031,(R Z7361 u64 64),Z3031,Z3031⟩,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4350,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1164,(R Z5534 u103 103),Z1164,Z1164⟩,⟨(R (R Z2054 u8 8) u56 56),(R (R Z6502 u28 28) u104 104),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z3037,(R Z7372 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z255,(R Z4557 u103 103),Z255,Z255⟩,⟨Z1409,Z5724,Z1409,Z1409⟩,⟨(R u109 Z2313 109),(R Z6794 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u120 Z3308 120),(R (R Z7573 u83 83) u88 88),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5113 u62 62) u126 126),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1581 93),Z6030,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),(R Z6976 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,(R Z7692 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5265,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1828,(R Z6358 u28 28),Z1828,Z1828⟩,⟨(R u120 Z2763 120),(R (R Z7157 u44 44) u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4392 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1206 20),Z5574,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u106 Z2178 106),(R Z6544 u44 44),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R Z7501 u28 28) u88 88),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z293,(R (R Z4615 u62 62) u126 126),Z293,Z293⟩,⟨(R u29 Z1472 29),(R (R Z5777 u62 62) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),(R Z6830 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3341,(R (R Z7607 u83 83) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z558,(R Z5157 u103 103),Z558,Z558⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6080,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z7009 u44 44) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3649,(R (R (R Z7717 u28 28) u44 44) u64 64),Z3649,Z3649⟩⟩,⟨⟨Z934,(R (R Z5310 u62 62) u126 126),Z934,Z934⟩,⟨Z1864,(R Z6398 u64 64),Z1864,Z1864⟩,⟨(R u120 Z2820 120),(R Z7232 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4462 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1330 u28 28),Z5624,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2211 u44 44),Z6588,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3096,(R (R Z7521 u28 28) u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4704 u62 62) u126 126),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1494 93),(R (R (R Z5837 u62 62) u103 103) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),(R Z6855 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3460,(R (R Z7639 u28 28) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5211,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6146,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7087 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3718,(R Z7770 u104 104),Z3718,Z3718⟩⟩,⟨⟨Z1065,Z5454,Z1065,Z1065⟩,⟨Z1945,(R Z6430 u83 83),Z1945,Z1945⟩,⟨(R u113 Z2921 113),(R (R Z7277 u44 44) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4184 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4508 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,(R (R Z5678 u62 62) u126 126),Z1357,Z1357⟩,⟨(R u106 Z2271 106),Z6656,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3235 u64 64),(R Z7542 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z455,Z5090,Z455,Z455⟩,⟨(R u93 Z1531 93),Z5990,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6931 u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3531,(R (R Z7663 u88 88) u104 104),Z3531,Z3531⟩⟩,⟨⟨Z750,Z5236,Z750,Z750⟩,⟨Z1788,Z6238,Z1788,Z1788⟩,⟨(R Z2649 u56 56),(R (R Z7120 u28 28) u104 104),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3773,(R Z7818 u44 44),Z3773,Z3773⟩⟩,⟨⟨Z1131,(R (R Z5501 u62 62) u126 126),Z1131,Z1131⟩,⟨Z1983,(R (R Z6468 u44 44) u88 88),Z1983,Z1983⟩,⟨Z3000,(R (R Z7335 u88 88) u104 104),Z3000,Z3000⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4363 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1170,Z5541,Z1170,Z1170⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6510 u28 28),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3043,(R Z7391 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R Z269 u8 8),Z4565,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1440,(R Z5731 u103 103),Z1440,Z1440⟩,⟨(R u109 Z2317 109),(R Z6805 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,(R (R Z7578 u28 28) u83 83),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z518 12),Z5132,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1591 93),Z6048,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),(R Z6983 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3617,(R Z7699 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u20 Z894 20),(R Z5277 u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1837,Z6365,Z1837,Z1837⟩,⟨(R u120 Z2776 120),(R Z7202 u83 83),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4414 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1255 29),(R (R Z5579 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2183 106),Z6552,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3083,(R (R Z7505 u44 44) u88 88),Z3083,Z3083⟩⟩,⟨⟨Z315,(R Z4628 u103 103),Z315,Z315⟩,⟨(R u29 Z1477 29),(R Z5793 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R Z6835 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3382,(R (R Z7614 u44 44) u83 83),Z3382,Z3382⟩⟩,⟨⟨(R Z562 u76 76),Z5164,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u80 Z1644 80),Z6114,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2550 113),(R Z7016 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3671,Z7735,Z3671,Z3671⟩⟩,⟨⟨(R u20 Z992 20),(R Z5423 u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1869 u104 104),(R (R Z6406 u28 28) u83 83),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2839 u103 103),(R (R Z7241 u28 28) u44 44),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4136⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4468,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1341,(R (R Z5641 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2224,(R Z6600 u64 64),Z2224,Z2224⟩,⟨Z3101,Z7525,Z3101,Z3101⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4730 u62 62) u126 126),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1498 93),(R (R Z5866 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),(R Z6863 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3465,(R (R Z7645 u44 44) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R Z692 u16 16),Z5216,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1736 u42 42),Z6156,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2590 49),Z7091,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3733,(R Z7778 u44 44),Z3733,Z3733⟩⟩,⟨⟨(R u93 Z1082 93),Z5463,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1957,(R Z6444 u83 83),Z1957,Z1957⟩,⟨Z2961,(R Z7312 u104 104),Z2961,Z2961⟩,Z4195⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),(R Z4524 u103 103),(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨Z1380,(R Z5686 u103 103),Z1380,Z1380⟩,⟨(R u106 Z2279 106),Z6676,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3258,(R Z7546 u44 44),Z3258,Z3258⟩⟩,⟨⟨(R u12 Z470 12),(R Z5094 u103 103),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1553,(R Z5998 u104 104),Z1553,Z1553⟩,⟨(R u80 Z2477 80),Z6949,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3547,(R (R Z7669 u44 44) u88 88),Z3547,Z3547⟩⟩,⟨⟨Z776,(R (R Z5245 u62 62) u126 126),Z776,Z776⟩,⟨Z1800,Z6256,Z1800,Z1800⟩,⟨(R u120 Z2666 120),Z7132,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3813,(R (R Z7829 u44 44) u64 64),Z3813,Z3813⟩⟩,⟨⟨(R Z1143 u88 88),(R Z5513 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1993,(R Z6476 u88 88),Z1993,Z1993⟩,⟨Z3012,(R Z7344 u28 28),Z3012,Z3012⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4372,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1195 u83 83) u88 88),(R (R Z5549 u62 62) u126 126),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R u109 Z2122 109),(R Z6524 u28 28),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3047,(R Z7491 u83 83),Z3047,Z3047⟩⟩,⟨⟨Z282,(R (R Z4584 u62 62) u126 126),Z282,Z282⟩,⟨(R (R Z1460 u76 76) u84 84),Z5744,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2321 109),(R (R Z6811 u44 44) u83 83),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3323,(R (R (R Z7587 u28 28) u64 64) u83 83),Z3323,Z3323⟩⟩,⟨⟨Z528,(R Z5140 u103 103),Z528,Z528⟩,⟨(R u93 Z1595 93),(R Z6056 u88 88),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2519 113),(R Z6994 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3632,(R (R (R Z7705 u28 28) u44 44) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z926,Z5284,Z926,Z926⟩,⟨Z1847,(R Z6376 u44 44),Z1847,Z1847⟩,⟨Z2802,(R Z7207 u104 104),Z2802,Z2802⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4422,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1286 93),Z5599,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2187 106),(R Z6572 u104 104),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3088,(R Z7510 u88 88),Z3088,Z3088⟩⟩,⟨⟨(R Z322 u8 8),(R (R (R Z4644 u62 62) u103 103) u126 126),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1486 93),Z5806,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),Z6839,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3432,(R (R Z7629 u64 64) u83 83),Z3432,Z3432⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z5180,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1654 u88 88),(R Z6124 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2554 113),Z7054,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3684,(R Z7742 u104 104),Z3684,Z3684⟩⟩,⟨⟨(R u20 Z999 20),Z5432,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u109 Z1906 109),(R Z6414 u83 83),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2877 120),(R Z7249 u104 104),(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z4152⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4480,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1347,Z5654,Z1347,Z1347⟩,⟨Z2236,(R Z6608 u104 104),Z2236,Z2236⟩,⟨Z3105,Z7533,Z3105,Z3105⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5059,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1502 29),Z5974,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),(R Z6873 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3496,(R (R Z7652 u88 88) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u80 Z708 80),Z5223,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u106 Z1752 106),(R Z6186 u88 88),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2604 113),(R (R Z7100 u44 44) u83 83),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3758,(R Z7796 u64 64),Z3758,Z3758⟩⟩,⟨⟨Z1095,Z5478,Z1095,Z1095⟩,⟨Z1969,(R (R Z6452 u28 28) u88 88),Z1969,Z1969⟩,⟨Z2976,(R Z7319 u64 64),Z2976,Z2976⟩,Z4210⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4542,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1385 u28 28),(R (R Z5700 u62 62) u126 126),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2293 u76 76),(R Z6720 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3263,(R (R Z7551 u44 44) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z5100 u62 62) u126 126),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1557 29),Z6006,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2495 49),Z6953,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3564,(R (R Z7677 u64 64) u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5252,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1815,Z6274,Z1815,Z1815⟩,⟨(R u49 Z2694 49),Z7139,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3821⟩,⟨⟨(R Z1147 u88 88),Z5521,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2001,(R Z6484 u88 88),Z2001,Z2001⟩,⟨Z3028,(R Z7354 u104 104),Z3028,Z3028⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4382,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1199 u83 83) u88 88),(R Z5560 u103 103),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u106 Z2171 106),Z6536,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3051,(R Z7495 u83 83),Z3051,Z3051⟩⟩,⟨⟨(R u72 Z288 72),(R Z4592 u103 103),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u29 Z1468 29),(R (R Z5752 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),(R (R Z6822 u44 44) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3333,(R Z7595 u83 83),Z3333,Z3333⟩⟩,⟨⟨Z554,Z5147,Z554,Z554⟩,⟨(R (R Z1628 u28 28) u64 64),Z6064,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2524 49),(R Z7002 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3641,(R (R Z7710 u28 28) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R Z930 u84 84),(R Z5291 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1854,Z6384,Z1854,Z1854⟩,⟨(R Z2810 u56 56),(R Z7217 u83 83),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4436,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1304,Z5607,Z1304,Z1304⟩,⟨Z2204,Z6580,Z2204,Z2204⟩,⟨Z3092,(R (R Z7514 u28 28) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4687 u62 62) u126 126),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1490 93),(R (R (R Z5826 u62 62) u103 103) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R Z6847 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3452,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5190 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6132,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7083 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3696,(R Z7749 u44 44),Z3696,Z3696⟩⟩,⟨⟨(R u20 Z1008 20),Z5442,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1936,(R (R Z6422 u44 44) u83 83),Z1936,Z1936⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z7267 u104 104),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4504,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1353,Z5666,Z1353,Z1353⟩,⟨Z2240,(R Z6630 u44 44),Z2240,Z2240⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7538 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u1 Z415 1),Z5067,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1508 29),(R Z5982 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6909 u104 104),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3505,(R (R Z7659 u64 64) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R Z745 u16 16),Z5232,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1761,(R Z6206 u44 44),Z1761,Z1761⟩,⟨(R Z2626 u83 83),(R (R Z7110 u88 88) u104 104),(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3762,(R (R (R Z7802 u44 44) u64 64) u104 104),Z3762,Z3762⟩⟩,⟨⟨Z1111,(R Z5483 u103 103),Z1111,Z1111⟩,⟨(R Z1974 u104 104),(R Z6460 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u106 Z2988 106),(R Z7330 u83 83),(R u106 Z2988 106),(R u106 Z2988 106)⟩,Z4218⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4550,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1393,(R (R Z5715 u62 62) u126 126),Z1393,Z1393⟩,⟨(R u45 Z2300 45),(R Z6753 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u120 Z3298 120),(R (R (R Z7567 u28 28) u83 83) u88 88),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u106 Z504 106),Z5106,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1567 29),Z6020,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R Z6972 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3575,(R Z7688 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5259,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1821,(R Z6350 u83 83),Z1821,Z1821⟩,⟨(R u113 Z2719 113),(R Z7148 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3830⟩,⟨⟨Z1155,Z5527,Z1155,Z1155⟩,⟨Z2035,(R (R Z6492 u64 64) u88 88),Z2035,Z2035⟩,⟨Z3032,(R Z7362 u104 104),Z3032,Z3032⟩,Z4336⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26191 ok26191)
