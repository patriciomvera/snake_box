import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s21605 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 112161729380396) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12819243175) (lf 9445408580458776805384) (lf 12819243175) (lf 12819243175)) (lf 64327403610195) (lf 17249067201)) (node (node (lf 95118293049477) (lf 1130511267736879112) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362543159) (lf 134150351650836) (lf 4362543159) (lf 4362543159)) (lf 2056395) (lf 3293511)) (node (node (lf 87421443301511) (lf 1130533258775068692) (lf 87421443301511) (lf 87421443301511)) (node (lf 70922862534705) (lf 13959364688) (lf 70922862534705) (lf 70922862534705)) (lf 7315693637) (lf 100065759117336)) (node (node (lf 8191210140077751713934) (lf 138000520904752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147913) (lf 1044931877552980016) (lf 128106595147913) (lf 128106595147913)) (lf 9224480056519836713138) (lf 139653010145376))) (node (node (node (lf 10000343173) (lf 109963377180726) (lf 10000343173) (lf 10000343173)) (node (lf 12953460909) (lf 8707601867903835865096) (lf 12953460909) (lf 12953460909)) (lf 1098995421161226388) (lf 3326217)) (node (node (lf 3422724115) (lf 1130484879725854732) (lf 3422724115) (lf 3422724115)) (node (lf 2056381) (lf 7305649325995941199894) (lf 2056381) (lf 2056381)) (lf 15101304989) (lf 3490139)) (node (node (lf 7896026202252887867526) (lf 2056248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11953940565911115726917) (lf 140753461313646) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 7047274535) (lf 98966650126366)) (node (node (lf 15503515783) (lf 10402594872) (lf 15503515783) (lf 15503515783)) (node (lf 44535388921925) (lf 134148203937848) (lf 44535388921925) (lf 44535388921925)) (lf 69826975031351) (lf 105563317338136))) (node (node (node (lf 9597689991) (lf 139650862661696) (lf 9597689991) (lf 9597689991)) (node (lf 93089501971846011145191444) (lf 936823494652919816) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1108007568553951382) (lf 3490079)) (node (node (lf 99516071190675) (lf 1130533258238197772) (lf 99516071190675) (lf 99516071190675)) (node (lf 532541) (lf 96768163708966) (lf 532541) (lf 532541)) (lf 15101321375) (lf 3260777)) (node (node (lf 84122707067016) (lf 17181139072) (lf 84122707067016) (lf 84122707067016)) (node (lf 1630279) (lf 1098968476816965668) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 105565196386356)) (node (node (lf 7046897701) (lf 1130531062973005892) (lf 7046897701) (lf 7046897701)) (node (lf 8707800064226900869260) (lf 1153051255569743960) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577896681) (lf 94568469331996))) (node (node (node (lf 109960357789828) (lf 1130481580922486792) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424633258007) (lf 90169349013516) (lf 65424633258007) (lf 65424633258007)) (lf 778333) (lf 3522875)) (node (node (lf 7822122132367603810436) (lf 1044920335231418382) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362592287) (lf 15838576696) (lf 4362592287) (lf 4362592287)) (lf 140752589652176) (lf 3375485)) (node (node (lf 846763051944411276) (lf 1130537657895387172) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57730333745223) (lf 9445831934216913190948) (lf 57730333745223) (lf 57730333745223)) (lf 130307833233580) (lf 116561118134336)) (node (node (lf 59926403964941) (lf 127553751547992) (lf 59926403964941) (lf 59926403964941)) (lf 6510223433) (lf 2089087) (lf 100066161770526)))) (node (node (node (node (lf 1138823) (lf 100067638165556) (lf 1138823) (lf 1138823)) (node (lf 16040468623) (lf 107761266884616) (lf 16040468623) (lf 16040468623)) (lf 64327403610133) (lf 3162371)) (node (node (lf 774704907278172292) (lf 85221278679048) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737953542169) (lf 936830092259754004) (lf 35737953542169) (lf 35737953542169)) (lf 6510321749) (lf 3408207)) (node (node (lf 118207768879239) (lf 10403102742) (lf 118207768879239) (lf 118207768879239)) (node (lf 11806492703664705601584) (lf 135253889826896) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 16443580645) (lf 117657945423896)) (node (node (lf 10773348927599370608644) (lf 138000521166896) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 128107132035209) (lf 1098975073886994480) (lf 128107132035209) (lf 128107132035209)) (lf 7852564533) (lf 9371648634557661675544))) (node (node (node (lf 11074117765) (lf 117659958689846) (lf 11074117765) (lf 11074117765)) (node (lf 11289920813158069854226) (lf 747672308692598792) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 52232775720983) (lf 3195157)) (node (node (lf 14161207443) (lf 1130500272888872972) (lf 14161207443) (lf 14161207443)) (node (lf 2056383) (lf 8707800033984021921814) (lf 2056383) (lf 2056383)) (lf 6510338135) (lf 3408225)) (node (node (lf 13745439023113) (lf 16845946950) (lf 13745439023113) (lf 13745439023113)) (node (lf 11953940565911115702276) (lf 7231871364596804927524) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 6912794663) (lf 112160789856286)) (node (node (lf 2617548809) (lf 138004547862584) (lf 2617548809) (lf 2617548809)) (node (lf 44535388872717) (lf 1153051255569743928) (lf 44535388872717) (lf 44535388872717)) (lf 16577880247) (lf 112160387203096))) (node (node (node (lf 10134610055) (lf 117661166649416) (lf 10134610055) (lf 10134610055)) (node (lf 103915996881045) (lf 1098953083654176776) (lf 103915996881045) (lf 103915996881045)) (lf 48934106603593) (lf 3309867)) (node (node (lf 117110136283283) (lf 738675560569667598) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094009373) (lf 11140792358) (lf 4094009373) (lf 4094009373)) (lf 1843297) (lf 3244397)) (node (node (lf 10268885128) (lf 1130500274499485732) (lf 10268885128) (lf 10268885128)) (node (lf 118210990497927) (lf 9002893903664964468772) (lf 118210990497927) (lf 118210990497927)) (lf 128108541542600) (lf 123157382692916)) (node (node (lf 7046832137) (lf 1130537660042870852) (lf 7046832137) (lf 7046832137)) (lf 5436432455) (lf 17181884660) (lf 9371765730346996776988))) (node (node (node (lf 1006739467) (lf 1130485978969063432) (lf 1006739467) (lf 1006739467)) (node (lf 135801968418983) (lf 135249326424076) (lf 135801968418983) (lf 135801968418983)) (lf 1827037) (lf 3506497)) (node (node (lf 7822230220957885309060) (lf 1107970730014720014) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8523341855) (lf 108864805060676) (lf 8523341855) (lf 8523341855)) (lf 1925349) (lf 3473789)) (node (node (lf 8117414155484147122316) (lf 137999849816102) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120437257) (lf 91265371144230) (lf 44535120437257) (lf 44535120437257)) (lf 1957999) (lf 112163608428616)) (node (node (lf 59926403915789) (lf 138004682096728) (lf 59926403915789) (lf 59926403915789)) (lf 14027423944) (lf 141304358953199) (lf 112160789856286)))) (node (node (node (node (lf 1089541) (lf 112162266251316) (lf 1089541) (lf 1089541)) (node (lf 855780697633505422) (lf 127552476479496) (lf 855780697633505422) (lf 855780697633505422)) (lf 134704470319301) (lf 3285391)) (node (node (lf 918828892453707908) (lf 1130533257969762312) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 516147) (lf 9003074038853966594068) (lf 516147) (lf 516147)) (lf 6241820749) (lf 3424599)) (node (node (lf 118209782145171) (lf 1130534358420930582) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115624304816) (lf 16509747288) (lf 106115624304816) (lf 106115624304816)) (lf 15906676933) (lf 98966515908636)) (node (node (lf 98967590576260) (lf 1071953478740197424) (lf 98967590576260) (lf 98967590576260)) (node (lf 1044949476249747592) (lf 1098986069003108408) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16443662517) (lf 7822230218754297856024))) (node (node (node (lf 13221798021) (lf 7822338327135587500096) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 8560036922513145774088) (lf 12282388627) (lf 12282388627)) (lf 65426781003799) (lf 3375389)) (node (node (lf 46731190509587) (lf 891797947766325260) (lf 46731190509587) (lf 46731190509587)) (node (lf 1400987) (lf 108862657576996) (lf 1400987) (lf 1400987)) (lf 778327) (lf 3539297)) (node (node (lf 48932092846103) (lf 15570526312) (lf 48932092846103) (lf 48932092846103)) (node (lf 117111478853765) (lf 9002758795676143108132) (lf 117111478853765) (lf 117111478853765)) (lf 15638257831) (lf 139648580960286)) (node (node (lf 7046832167) (lf 138005219033144) (lf 7046832167) (lf 7046832167)) (node (lf 114912724082885) (lf 1098986069003272260) (lf 114912724082885) (lf 114912724082885)) (lf 16577781975) (lf 117657945423896))) (node (node (node (lf 13355901063) (lf 117661435084876) (lf 13355901063) (lf 13355901063)) (node (lf 1098981675319574676) (lf 9445615746041636225032) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 48934106505241) (lf 3424565)) (node (node (lf 99516071190661) (lf 85221681070094) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559213) (lf 127555160834096) (lf 12953559213) (lf 12953559213)) (lf 12987084341976450695256) (lf 3178869)) (node (node (lf 1286299) (lf 1130511269615927332) (lf 1286299) (lf 1286299)) (node (lf 1035945575462789254) (lf 9076689887159191650340) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 9224444023324234301610) (lf 109963377180726)) (node (node (lf 11611234443) (lf 1044943975603830854) (lf 11611234443) (lf 11611234443)) (lf 7449747471) (lf 2089211) (lf 116558702215196))) (node (node (node (lf 7453250302387237781643) (lf 1130493675550572552) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855784546461073558) (lf 108861181181966) (lf 855784546461073558) (lf 855784546461073558)) (lf 1810587) (lf 3195205)) (node (node (lf 47832447000599) (lf 1130500273425743892) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114341567) (lf 140750642741316) (lf 17114341567) (lf 17114341567)) (lf 1990891) (lf 3383707)) (node (node (lf 10551960982613777399830) (lf 1044926383417786406) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57730333810761) (lf 1153012772662345766) (lf 57730333810761) (lf 57730333810761)) (lf 139654017663206) (lf 116561923440716)) (node (node (lf 6936768500368374268044) (lf 1130537662458789992) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1728595) (lf 9445881521099197104318) (lf 139648580960286)))) (node (node (node (node (lf 4630618117) (lf 123157382692916) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176731336846) (lf 738665109437841416) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 134704470204565) (lf 3449251)) (node (node (lf 10671480967) (lf 1130537656016338952) (lf 10671480967) (lf 10671480967)) (node (lf 1564861) (lf 10067050518) (lf 1564861) (lf 1564861)) (lf 6241755165) (lf 3277145)) (node (node (lf 118209782145159) (lf 16845684774) (lf 118209782145159) (lf 118209782145159)) (node (lf 140750441922736) (lf 134156257230956) (lf 140750441922736) (lf 140750441922736)) (lf 15369543845) (lf 116558702215196)) (node (node (lf 1026919682631049348) (lf 138001863180344) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13758980235) (lf 1153030364848504888) (lf 13758980235) (lf 13758980235)) (lf 16443416757) (lf 100065759117336))) (node (node (node (lf 2617368583) (lf 116561118134336) (lf 2617368583) (lf 2617368583)) (node (lf 31339638464533) (lf 792708304966385672) (lf 31339638464533) (lf 31339638464533)) (lf 103367511432038939215151126) (lf 3522845)) (node (node (lf 29139004465157) (lf 137998105247756) (lf 29139004465157) (lf 29139004465157)) (node (lf 1548349) (lf 129753378816036) (lf 1548349) (lf 1548349)) (lf 778271) (lf 3309923)) (node (node (lf 48932092846089) (lf 16846274670) (lf 48932092846089) (lf 48932092846089)) (node (lf 954875284611965060) (lf 882795691481956388) (lf 954875284611965060) (lf 954875284611965060)) (lf 16577781959) (lf 116559775957036)) (node (node (lf 3825606693) (lf 1130517868833275972) (lf 3825606693) (lf 3825606693)) (node (lf 130306155323589) (lf 1098992666073038928) (lf 130306155323589) (lf 130306155323589)) (lf 140204310323415) (lf 7084261378811794538524))) (node (node (node (lf 9740205143286557491204) (lf 139652339056726) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1499191) (lf 1098953083654438920) (lf 1499191) (lf 1499191)) (lf 53332287234073) (lf 3506487)) (node (node (lf 117108525670533) (lf 891797947900542990) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684992669) (lf 13288128568) (lf 12684992669) (lf 12684992669)) (lf 141302345490641) (lf 3309943)) (node (node (lf 10478164998020038606868) (lf 1044925283906158628) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 48933166964805) (lf 1107975676206186532) (lf 48933166964805) (lf 48933166964805)) (lf 13429720636300764741676) (lf 1490998)) (node (node (lf 15771984011) (lf 1130534361642156102) (lf 15771984011) (lf 15771984011)) (lf 7449665551) (lf 7852630109) (lf 94568603549726))) (node (node (node (lf 9887797121270128132100) (lf 1130500272620437512) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1107989974220062870) (lf 9932570644) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1826971) (lf 3342661)) (node (node (lf 84023517546404981246148614) (lf 1130512368053829652) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564831) (lf 129755660517446) (lf 1564831) (lf 1564831)) (lf 7852597349) (lf 3539327)) (node (node (lf 855771350710796430) (lf 1130534359494672422) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 128106595147973) (lf 1098969576328855590) (lf 128106595147973) (lf 128106595147973)) (lf 16443662547) (lf 1736788)) (node (node (lf 8707709974640019669132) (lf 1108016360619688046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16309215443) (lf 8658083905) (lf 105564659515436))))) (node (node (node (node (node (lf 1106053) (lf 7896161321232462676012) (lf 1106053) (lf 1106053)) (node (lf 11879637135) (lf 90169080578056) (lf 11879637135) (lf 11879637135)) (lf 48933972369429) (lf 141304358772929)) (node (node (lf 112710479093893) (lf 891797947497889800) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737953558553) (lf 135249863294996) (lf 35737953558553) (lf 35737953558553)) (lf 1663131) (lf 3342663)) (node (node (lf 100615985504407) (lf 1071941933398343700) (lf 100615985504407) (lf 100615985504407)) (node (lf 11806208975238779568176) (lf 127557308317776) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7852564549) (lf 105563317338136)) (node (node (lf 1351717) (lf 1130511270421233712) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 1062946276330897456) (lf 128107132035269) (lf 128107132035269)) (lf 2007157) (lf 2080894))) (node (node (node (lf 11074084997) (lf 9371846809433940754486) (lf 11074084997) (lf 11074084997)) (node (lf 12886352044) (lf 9002749773083725561864) (lf 12886352044) (lf 12886352044)) (lf 9003002017000365523092) (lf 3195149)) (node (node (lf 10134659219) (lf 10403020812) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 738672808166719510) (lf 1564851) (lf 1564851)) (lf 14832804045) (lf 3539291)) (node (node (lf 7896026205551489900678) (lf 13154607172) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11953868503918762827780) (lf 135256305746036) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 7986864231) (lf 100066161770526)) (node (node (lf 126456052375686) (lf 16845045816) (lf 126456052375686) (lf 126456052375686)) (node (lf 59928551710789) (lf 140746079010872) (lf 59928551710789) (lf 59928551710789)) (lf 13798700558169410289718) (lf 7822320290746845429784))) (node (node (node (lf 10134560903) (lf 7822338331533634011208) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025198314593337364) (lf 74772696727560) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1108003719927611542) (lf 3309861)) (node (node (lf 117108257235091) (lf 1130537656284774412) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094074925) (lf 11140530214) (lf 4094074925) (lf 4094074925)) (lf 17114587351) (lf 3309929)) (node (node (lf 84122707067016) (lf 17181925504) (lf 84122707067016) (lf 84122707067016)) (node (lf 5839069255) (lf 1153011673150717988) (lf 5839069255) (lf 5839069255)) (lf 1621353597059760200) (lf 109963242962996)) (node (node (lf 7046733833) (lf 1130533261996294212) (lf 7046733833) (lf 7046733833)) (node (lf 8707854109071898132620) (lf 1153055653616320600) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17249001705) (lf 9371720694350722990108))) (node (node (node (lf 900803497552822404) (lf 698139315229851656) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93696104730989123407855654) (lf 96766418878476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 761939) (lf 3350935)) (node (node (lf 7822230220957885309074) (lf 1130533258372415502) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8523358271) (lf 16375513144) (lf 8523358271) (lf 8523358271)) (lf 942181) (lf 3391869)) (node (node (lf 990878240020267148) (lf 792724804284579878) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166964745) (lf 792724797640802342) (lf 48933166964745) (lf 48933166964745)) (lf 1067481769849749676) (lf 123158187999296)) (node (node (lf 26941055082509) (lf 138004279394392) (lf 26941055082509) (lf 26941055082509)) (lf 53331750395977) (lf 14093889002893308969054) (lf 9371765731446508404766)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (node (lf 11476983951) (lf 108860778528776) (lf 11476983951) (lf 11476983951)) (lf 64327135043605) (lf 3187075)) (node (node (lf 918820095354028164) (lf 137997836812296) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3825639449) (lf 9445669795834234535956) (lf 3825639449) (lf 3825639449)) (lf 6510321741) (lf 3424597)) (node (node (lf 118209782161559) (lf 1130500273559961622) (lf 118209782161559) (lf 118209782161559)) (node (lf 11806492703664705568816) (lf 140751448047696) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 15638241477) (lf 1245208)) (node (node (lf 99517413499013) (lf 1044931880975925296) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044949476249747652) (lf 1153018270220746800) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7852433461) (lf 86871619387416))) (node (node (node (lf 13221601413) (lf 123157516910646) (lf 13221601413) (lf 13221601413)) (node (lf 12282405043) (lf 7231871349203642138632) (lf 12282405043) (lf 12282405043)) (lf 65426915254343) (lf 3162391)) (node (node (lf 14161436819) (lf 137998104985612) (lf 14161436819) (lf 14161436819)) (node (lf 1466539) (lf 91270471270436) (lf 1466539) (lf 1466539)) (lf 794719) (lf 3440993)) (node (node (lf 31337759301653) (lf 16846028880) (lf 31337759301653) (lf 31337759301653)) (node (lf 117111747322053) (lf 747687704002871332) (lf 117111747322053) (lf 117111747322053)) (lf 16040927463) (lf 116558836432926)) (node (node (lf 7046750245) (lf 130852286480440) (lf 7046750245) (lf 7046750245)) (node (lf 59928820162573) (lf 1153055653616320568) (lf 59928820162573) (lf 59928820162573)) (lf 17114783975) (lf 7896161310237346398232))) (node (node (node (lf 11208351879) (lf 123158724870216) (lf 11208351879) (lf 11208351879)) (node (lf 134702322458773) (lf 1152996279987929096) (lf 134702322458773) (lf 134702322458773)) (lf 48934106603545) (lf 3277107)) (node (node (lf 86321931657349) (lf 1130493675953225742) (lf 86321931657349) (lf 86321931657349)) (node (lf 499757) (lf 127554489745446) (lf 499757) (lf 499757)) (lf 70925010280529) (lf 3309933)) (node (node (lf 10268868744) (lf 90170355810340) (lf 10268868744) (lf 10268868744)) (node (lf 126458200129735) (lf 9445615761434799013924) (lf 126458200129735) (lf 126458200129735)) (lf 7449976939) (lf 1474612)) (node (node (lf 7046897673) (lf 1130538759554515012) (lf 7046897673) (lf 7046897673)) (lf 5436432399) (lf 16510779624) (lf 105563585773596))) (node (node (node (lf 9597722763) (lf 10402988040) (lf 9597722763) (lf 9597722763)) (node (lf 105015642742935) (lf 1098955282677432332) (lf 105015642742935) (lf 105015642742935)) (lf 1810643) (lf 3522881)) (node (node (lf 1237015) (lf 10403086356) (lf 1237015) (lf 1237015)) (node (lf 12953575607) (lf 13154058308) (lf 12953575607) (lf 12953575607)) (lf 1990885) (lf 3506557)) (node (node (lf 1302559) (lf 1130511269750145062) (lf 1302559) (lf 1302559)) (node (lf 57730333745221) (lf 1044926379994841126) (lf 57730333745221) (lf 57730333745221)) (lf 8523735143) (lf 116561655005256)) (node (node (lf 97318390243469) (lf 138005084799064) (lf 97318390243469) (lf 97318390243469)) (lf 15034097868) (lf 141304358887615) (lf 116558836432926)))) (node (node (node (node (lf 4630585349) (lf 9371864822732938641460) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176731369638) (lf 135249057988616) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 117112149942421) (lf 3293443)) (node (node (lf 1171471) (lf 1071941932593037320) (lf 1171471) (lf 1171471)) (node (lf 516139) (lf 90170020102166) (lf 516139) (lf 516139)) (lf 761941) (lf 3490135)) (node (node (lf 100615985488007) (lf 11007123492) (lf 100615985488007) (lf 100615985488007)) (node (lf 1153027620231151792) (lf 17180917848) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15906676901) (lf 100066027552796)) (node (node (lf 125356406571173) (lf 1130534360165761072) (lf 125356406571173) (lf 125356406571173)) (node (lf 1044949476249731208) (lf 1153029265336860728) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 134706483601589) (lf 98966247473176))) (node (node (node (lf 1006706695) (lf 112163071557696) (lf 1006706695) (lf 1006706695)) (node (lf 16308953267) (lf 8707610875103090622472) (lf 16308953267) (lf 16308953267)) (lf 65426780905495) (lf 3391773)) (node (node (lf 29139004497941) (lf 1130512367516958732) (lf 29139004497941) (lf 29139004497941)) (node (lf 2056363) (lf 114360215797796) (lf 2056363) (lf 2056363)) (lf 8523604055) (lf 3162467)) (node (node (lf 31337759285257) (lf 16846225512) (lf 31337759285257) (lf 31337759285257)) (node (lf 125908377247941) (lf 9445480653445977653284) (lf 125908377247941) (lf 125908377247941)) (lf 16577847527) (lf 98967589650476)) (node (node (lf 3825524745) (lf 891820488761327684) (lf 3825524745) (lf 3825524745)) (node (lf 114912724082829) (lf 1153029265337024580) (lf 114912724082829) (lf 114912724082829)) (lf 16577781943) (lf 123155503644696))) (node (node (node (lf 13356032135) (lf 117661971955796) (lf 13356032135) (lf 13356032135)) (node (lf 1098977826827436180) (lf 9002902895471056437256) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 53332287332425) (lf 3359031)) (node (node (lf 117108257235077) (lf 137998239203342) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953559197) (lf 129754184122416) (lf 12953559197) (lf 12953559197)) (lf 12987084341976450695248) (lf 3195253)) (node (node (lf 1302683) (lf 891802896575283236) (lf 1302683) (lf 1302683)) (node (lf 126458200121478) (lf 9445624768634053771300) (lf 126458200121478) (lf 126458200121478)) (lf 1941613) (lf 112162400469046)) (node (node (lf 15772000427) (lf 1130531063107223622) (lf 15772000427) (lf 15772000427)) (lf 7449698375) (lf 2056435) (lf 9371900838335818137628))) (node (node (node (lf 1155085) (lf 747682759421771784) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161190) (lf 9530179598) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1827027) (lf 3227973)) (node (node (lf 30238650327059) (lf 85222083723284) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564855) (lf 114362497499206) (lf 1564855) (lf 1564855)) (lf 133056612319460) (lf 3408255)) (node (node (lf 10551960982613777399822) (lf 1130531060959739942) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 48933703852041) (lf 9002893904764476096550) (lf 48933703852041) (lf 48933703852041)) (lf 7986913395) (lf 1671244)) (node (node (lf 8707709976289488486564) (lf 1130538761970434152) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5839167571) (lf 9408965512754617893054) (lf 7822230229749414133804)))) (node (node (node (node (lf 4630683653) (lf 139650057355316) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176328683662) (lf 7231862342004387381256) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 1098999269653364932) (lf 3514795)) (node (node (lf 86871016292486) (lf 1107970729612066824) (lf 86871016292486) (lf 86871016292486)) (node (lf 1548467) (lf 127553416003606) (lf 1548467) (lf 1548467)) (lf 761885) (lf 3293529)) (node (node (lf 6715326495144419672198) (lf 11812429872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140750441906352) (lf 135255768875116) (lf 140750441906352) (lf 140750441906352)) (lf 1892455) (lf 1277980)) (node (node (lf 1324114369164140550) (lf 108862053597240) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 15772246155) (lf 1098992666072973368) (lf 15772246155) (lf 15772246155)) (lf 1103514964915290292) (lf 7822284261949826400280))) (node (node (node (lf 4764852231) (lf 8265105220901695832128) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864357) (lf 8560081958509419560968) (lf 64325255864357) (lf 64325255864357)) (lf 135804116066455) (lf 3359007)) (node (node (lf 46732801187861) (lf 1044920335097200652) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575925) (lf 130852890460196) (lf 4362575925) (lf 4362575925)) (lf 8523603999) (lf 3178857)) (node (node (lf 10330428896601853558792) (lf 16846323828) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1026932878649892996) (lf 90165859516452) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16577781927) (lf 1409068)) (node (node (lf 3288637449) (lf 107762542116932) (lf 3288637449) (lf 3288637449)) (node (lf 114912724033677) (lf 1153035862406791248) (lf 114912724033677) (lf 114912724033677)) (lf 140204310192311) (lf 86871887822876))) (node (node (node (lf 110511187370119) (lf 698134917183275016) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339772698647) (lf 1152996279988191240) (lf 31339772698647) (lf 31339772698647)) (lf 12691792317210438565960) (lf 3359035)) (node (node (lf 117110136348821) (lf 1130512367651176462) (lf 117110136348821) (lf 117110136348821)) (node (lf 864795044384964764) (lf 13959299128) (lf 864795044384964764) (lf 864795044384964764)) (lf 123709958095056) (lf 3449251)) (node (node (lf 10478164998020038606860) (lf 1062939682415673380) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 40136939708425) (lf 1153011673150980132) (lf 40136939708425) (lf 40136939708425)) (lf 130307900154029) (lf 139650191573046)) (node (node (lf 1417261) (lf 1130537660177088582) (lf 1417261) (lf 1417261)) (lf 12322920488879407054862) (lf 1711438234930348092) (lf 9371720695450234617886))) (node (node (node (lf 95118293049483) (lf 85221278416904) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737953558581) (lf 107762072190996) (lf 35737953558581) (lf 35737953558581)) (lf 1728715) (lf 3162439)) (node (node (lf 87421443301523) (lf 85222083985428) (lf 87421443301523) (lf 87421443301523)) (node (lf 2089151) (lf 130855172161606) (lf 2089151) (lf 2089151)) (lf 7047258181) (lf 85772107743256)) (node (node (lf 999886538786652302) (lf 1130537658029604902) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 110514274869385) (lf 1153012772662607910) (lf 110514274869385) (lf 110514274869385)) (lf 16443662515) (lf 139652204838996)) (node (node (lf 8707709976289488437388) (lf 81372987424776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14430134419) (lf 70927023611969) (lf 7527172396562072010796))))) (node (node (node (node (node (lf 1138821) (lf 116559775957036) (lf 1138821) (lf 1138821)) (node (lf 16040468647) (lf 91268592222216) (lf 16040468647) (lf 16040468647)) (lf 64327403610181) (lf 17248821441)) (node (node (lf 112711552835717) (lf 1130512367248523272) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825655833) (lf 8707601874500905631764) (lf 3825655833) (lf 3825655833)) (lf 9224371956932425629850) (lf 3457357)) (node (node (lf 118208171548823) (lf 1130534358286712852) (lf 118208171548823) (lf 118208171548823)) (node (lf 96718788228421268288241712) (lf 129756331606096) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 6778560549) (lf 109961363914776)) (node (node (lf 3557138469) (lf 891809493645049904) (lf 3557138469) (lf 3557138469)) (node (lf 114912455598217) (lf 891809489148756016) (lf 114912455598217) (lf 114912455598217)) (lf 7852679253) (lf 7895909108658213191704))) (node (node (node (lf 13221568645) (lf 112162400469046) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 9445471630853560107016) (lf 1466419) (lf 1466419)) (lf 1098999269653250196) (lf 3244301)) (node (node (lf 12013707411) (lf 738675560435449868) (lf 12013707411) (lf 12013707411)) (node (lf 1564843) (lf 9076536757075279380502) (lf 1564843) (lf 1564843)) (lf 14832803997) (lf 3318163)) (node (node (lf 7896026205551422750854) (lf 16845930564) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11953940561512800755716) (lf 140753998184566) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7986798663) (lf 105563719991326)) (node (node (lf 3288653861) (lf 127553751547960) (lf 3288653861) (lf 3288653861)) (node (lf 59928551710733) (lf 1153049056546455608) (lf 59928551710733) (lf 59928551710733)) (lf 17114783987) (lf 109961363914776))) (node (node (node (lf 11208302727) (lf 112163608428616) (lf 11208302727) (lf 11208302727)) (node (lf 99517816152213) (lf 1044909887320424456) (lf 99517816152213) (lf 99517816152213)) (lf 1108007568553853078) (lf 3326245)) (node (node (lf 99516339626131) (lf 698139315632504846) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074909) (lf 108862791794726) (lf 4094074909) (lf 4094074909)) (lf 14967038111) (lf 3178861)) (node (node (lf 10268885140) (lf 747687708499165220) (lf 10268885140) (lf 10268885140)) (node (lf 12027736550504451858438) (lf 7305793448880598712356) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 15638257865) (lf 112162266251316)) (node (node (lf 3825606665) (lf 1071964473856475204) (lf 3825606665) (lf 3825606665)) (lf 8707854107422429315212) (lf 17248985321) (lf 7822230220953321111580))) (node (node (node (lf 109961364447366) (lf 1130484879457419272) (lf 109961364447366) (lf 109961364447366)) (node (lf 93696104730989123407855638) (lf 108861046964236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 778323) (lf 3375425)) (node (node (lf 7822230218758660702340) (lf 1071941932995690510) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228309023) (lf 16509747256) (lf 4228309023) (lf 4228309023)) (lf 1594336947366314084) (lf 3416479)) (node (node (lf 990895282651873428) (lf 1130500274633703462) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 48933703852101) (lf 8560081975002093977638) (lf 48933703852101) (lf 48933703852101)) (lf 130307833036972) (lf 1572928)) (node (node (lf 59926672416805) (lf 138004547862616) (lf 59926672416805) (lf 59926672416805)) (lf 123709085556937) (lf 14093889002893308837950) (lf 105563719991326)))) (node (node (node (node (lf 1204363) (lf 109963242962996) (lf 1204363) (lf 1204363)) (node (lf 16040419471) (lf 114358336749576) (lf 16040419471) (lf 16040419471)) (lf 102762974726248130400632900) (lf 3195139)) (node (node (lf 918828891447050372) (lf 1044920334828765192) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362543129) (lf 1098959680724205588) (lf 4362543129) (lf 4362543129)) (lf 794717) (lf 3539285)) (node (node (lf 100615985488019) (lf 137998776074262) (lf 100615985488019) (lf 100615985488019)) (node (lf 11806492703664571351088) (lf 15570108504) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 15638241445) (lf 139648178307096)) (node (node (lf 125906229502117) (lf 1130531061630828592) (lf 125906229502117) (lf 125906229502117)) (node (lf 936859236700815496) (lf 891820483057057848) (lf 936859236700815496) (lf 936859236700815496)) (lf 13724904574675183108148) (lf 7895981166252251250712))) (node (node (node (lf 11074183301) (lf 139650191573046) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 7674593206973476683784) (lf 12148170899) (lf 12148170899)) (lf 48934106488855) (lf 3408153)) (node (node (lf 7748434236364146507923) (lf 882790748511567884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466523) (lf 96768029491236) (lf 1466523) (lf 1466523)) (lf 8523620447) (lf 3490145)) (node (node (lf 48929945346069) (lf 1269848) (lf 48929945346069) (lf 48929945346069)) (node (lf 125907840344261) (lf 8560036937906308562980) (lf 125907840344261) (lf 125907840344261)) (lf 16577798375) (lf 123155906297886)) (node (node (lf 3825606695) (lf 138004682096696) (lf 3825606695) (lf 3825606695)) (node (lf 59928551661581) (lf 9445669822222513602628) (lf 59928551661581) (lf 59928551661581)) (lf 17114783959) (lf 116558433779736))) (node (node (node (lf 13355835527) (lf 139651399532616) (lf 13355835527) (lf 13355835527)) (node (lf 846776247694688404) (lf 8707745983091911983112) (lf 846776247694688404) (lf 846776247694688404)) (lf 53332287348809) (lf 3375413)) (node (node (lf 99516339658901) (lf 792718756098211854) (lf 99516339658901) (lf 99516339658901)) (node (lf 499741) (lf 135251071254566) (lf 499741) (lf 499741)) (lf 106390194929471084095537232) (lf 3285391)) (node (node (lf 237595) (lf 137999715598372) (lf 237595) (lf 237595)) (node (lf 117661167575174) (lf 891802892078989348) (lf 117661167575174) (lf 117661167575174)) (lf 16040960235) (lf 139650057355316)) (node (node (lf 1342130966025822218) (lf 108862053744710) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 7449747527) (lf 17181884648) (lf 9371810766343270563868))) (node (node (node (lf 13624254603) (lf 16845438984) (lf 13624254603) (lf 13624254603)) (node (lf 135802505322663) (lf 1152998479011184652) (lf 135802505322663) (lf 135802505322663)) (lf 1810635) (lf 3547567)) (node (node (lf 30238650343447) (lf 1130493676355878932) (lf 30238650343447) (lf 30238650343447)) (node (lf 1581247) (lf 134153572876356) (lf 1581247) (lf 1581247)) (lf 1925351) (lf 3539325)) (node (node (lf 10551816850382935736334) (lf 1130512369261789222) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 48933166948361) (lf 1062940778772758566) (lf 48933166948361) (lf 48933166948361)) (lf 17114718443) (lf 1638472)) (node (node (lf 130304007577765) (lf 1130533264412213352) (lf 130304007577765) (lf 130304007577765)) (lf 15034097864) (lf 9445881521099734106302) (lf 9371900839435329765406)))) (node (node (node (node (lf 1409392645) (lf 116560312827956) (lf 1409392645) (lf 1409392645)) (node (lf 1071953479747289230) (lf 140746616209416) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 134705007206597) (lf 3350935)) (node (node (lf 2080497675) (lf 1130534357481406472) (lf 2080497675) (lf 2080497675)) (node (lf 516123) (lf 10066788374) (lf 516123) (lf 516123)) (lf 6241820701) (lf 3178841)) (node (node (lf 118208171532423) (lf 16845668388) (lf 118208171532423) (lf 118208171532423)) (node (lf 140750441922748) (lf 135255500439656) (lf 140750441922748) (lf 140750441922748)) (lf 16443547845) (lf 105563585773596)) (node (node (lf 125355869642884) (lf 1130537658700693552) (lf 125355869642884) (lf 125355869642884)) (node (lf 630859) (lf 1062958370958917688) (lf 630859) (lf 630859)) (lf 16443547861) (lf 7822239225953552613400))) (node (node (node (lf 4764803079) (lf 7896161332227578953792) (lf 4764803079) (lf 4764803079)) (node (lf 1089971177462849682) (lf 9002758780282980319240) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 103367511432038939215151174) (lf 3440925)) (node (node (lf 46731190542357) (lf 936833944040112140) (lf 46731190542357) (lf 46731190542357)) (node (lf 2056347) (lf 11006574628) (lf 2056347) (lf 2056347)) (lf 6376054815) (lf 3195235)) (node (node (lf 48929945329673) (lf 15838961772) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111747289221) (lf 792723698129174564) (lf 117111747289221) (lf 117111747289221)) (lf 16040911047) (lf 105564659515436)) (node (node (lf 7046897703) (lf 1130512371275055172) (lf 7046897703) (lf 7046897703)) (node (lf 130305886871749) (lf 9445795923012080205892) (lf 130305886871749) (lf 130305886871749)) (lf 16577650871) (lf 139648178307096))) (node (node (node (lf 1122313) (lf 123159530176596) (lf 1122313) (lf 1122313)) (node (lf 9002857884217955877012) (lf 9445624753240890982408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 53332287332377) (lf 3408183)) (node (node (lf 117110136316053) (lf 882790748645785614) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058221) (lf 135251742343216) (lf 12685058221) (lf 12685058221)) (lf 12987084341976450662480) (lf 3252619)) (node (node (lf 1269907) (lf 1130512369127571492) (lf 1269907) (lf 1269907)) (node (lf 1646665) (lf 1062939679261392932) (lf 1646665) (lf 1646665)) (lf 7315742765) (lf 116560447045686)) (node (node (lf 1400971) (lf 1130533262130511942) (lf 1400971) (lf 1400971)) (lf 5033746447) (lf 2056427) (lf 117658213859356))) (node (node (node (lf 42334217805837) (lf 1130494775062216712) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974220161174) (lf 135249460641806) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1827019) (lf 3260741)) (node (node (lf 30238650327047) (lf 137998641856532) (lf 30238650327047) (lf 30238650327047)) (node (lf 12819292319) (lf 13288276038) (lf 12819292319) (lf 12819292319)) (lf 1876069) (lf 3441023)) (node (node (lf 86441664369572064459407374) (lf 1130533259983028262) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57730333745161) (lf 9002902911963730853926) (lf 57730333745161) (lf 57730333745161)) (lf 7852679219) (lf 139651667968076)) (node (node (lf 8707655931444491223180) (lf 1130534364192292972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14430150867) (lf 2105473) (lf 98967589650476)))) (node (node (node (node (lf 4630814725) (lf 105565330604086) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 738665111585325064) (lf 1450033) (lf 1450033)) (lf 990909030104334484) (lf 3547567)) (node (node (lf 1204243) (lf 1130538755527983112) (lf 1204243) (lf 1204243)) (node (lf 1548459) (lf 135249997512726) (lf 1548459) (lf 1548459)) (lf 15101305045) (lf 3359067)) (node (node (lf 7895918115861830975622) (lf 16845766704) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1613893) (lf 140753327095916) (lf 1613893) (lf 1613893)) (lf 7449944167) (lf 139648446742556)) (node (node (lf 12282290311) (lf 138001997414456) (lf 12282290311) (lf 12282290311)) (node (lf 128656552321162) (lf 1153035862406725688) (lf 128656552321162) (lf 128656552321162)) (lf 2023543) (lf 7896071238244798824472))) (node (node (node (lf 4764917767) (lf 117660629778496) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864341) (lf 8707655911099364409352) (lf 64325255864341) (lf 64325255864341)) (lf 1108007568553951430) (lf 3408159)) (node (node (lf 83418980840614172431630340) (lf 1130531059214909452) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362575917) (lf 135250937036836) (lf 4362575917) (lf 4362575917)) (lf 15101321431) (lf 3211625)) (node (node (lf 10330573028832560988180) (lf 16510050422) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1026937276696404100) (lf 1044925280483213348) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15503777959) (lf 139649520484396)) (node (node (lf 7046832165) (lf 138001863344196) (lf 7046832165) (lf 7046832165)) (node (lf 8707854109071898132676) (lf 9445840965605423759440) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9372058511608756486326) (lf 6715389547731715719196))) (node (node (node (lf 110511187370117) (lf 1130480481410842632) (lf 110511187370117) (lf 110511187370117)) (node (lf 65424767508519) (lf 9445777875628221857800) (lf 65424767508519) (lf 65424767508519)) (lf 12691760790363645214744) (lf 3391803)) (node (node (lf 117110136283269) (lf 85221681332238) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 720952) (lf 1564735) (lf 1564735)) (lf 140752589668572) (lf 3187075)) (node (node (lf 85837127663780156267462668) (lf 1071946881670430756) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933703852103) (lf 9445777891021384646692) (lf 48933703852103) (lf 48933703852103)) (lf 130307497500845) (lf 109964048269376)) (node (node (lf 26941055131661) (lf 1130538759688732742) (lf 26941055131661) (lf 26941055131661)) (lf 1712209) (lf 1711438234393477180) (lf 98966650126366))) (node (node (node (lf 112710479093899) (lf 137997836550152) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825655861) (lf 108861583835156) (lf 3825655861) (lf 3825655861)) (lf 2056403) (lf 3211591)) (node (node (lf 100615582834835) (lf 1044920335634071572) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325151) (lf 135253218738246) (lf 17114325151) (lf 17114325151)) (lf 7047258149) (lf 86871619387416)) (node (node (lf 999903581552459926) (lf 1130538757541249062) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128107132035271) (lf 9445777892120896274470) (lf 128107132035271) (lf 128107132035271)) (lf 16577880275) (lf 1753174)) (node (node (lf 11879669927) (lf 82472499068936) (lf 11879669927) (lf 11879669927)) (lf 1089988771796639890) (lf 8657838145) (lf 109962706092076))))) (node (node (node (node (node (lf 1204357) (lf 139649520484396) (lf 1204357) (lf 1204357)) (node (lf 16040583345) (lf 9127264264) (lf 16040583345) (lf 16040583345)) (lf 48933972254741) (lf 141304291655872)) (node (node (lf 112711552966797) (lf 936833943771676680) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362543157) (lf 1062930883168108564) (lf 4362543157) (lf 4362543157)) (lf 1810525) (lf 3490125)) (node (node (lf 100615582834823) (lf 1130537656821645332) (lf 100615582834823) (lf 100615582834823)) (node (lf 11806492703664705601592) (lf 134154378182736) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 15906709733) (lf 116558433779736)) (node (node (lf 3557072901) (lf 1130512369932877872) (lf 3557072901) (lf 3557072901)) (node (lf 128106595131529) (lf 9445624775231123537968) (lf 128106595131529) (lf 128106595131529)) (lf 7852679221) (lf 85772107743256))) (node (node (node (lf 10000375941) (lf 116560447045686) (lf 10000375941) (lf 10000375941)) (node (lf 3691421747) (lf 6494001586253917896712) (lf 3691421747) (lf 3691421747)) (lf 1761367) (lf 3293453)) (node (node (lf 12013723795) (lf 1130494775330652172) (lf 12013723795) (lf 12013723795)) (node (lf 1564827) (lf 1062931982679736342) (lf 1564827) (lf 1564827)) (lf 14832738461) (lf 3375457)) (node (node (lf 1253401) (lf 13288824902) (lf 1253401) (lf 1253401)) (node (lf 11953940565910847266820) (lf 747687701855387684) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7986798631) (lf 109961766567966)) (node (node (lf 3825524773) (lf 138004279394360) (lf 3825524773) (lf 3825524773)) (node (lf 59928820162629) (lf 1099008059235991608) (lf 59928820162629) (lf 59928820162629)) (lf 16577880279) (lf 7896125281440327368728))) (node (node (node (lf 13355786375) (lf 116561655005256) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573461) (lf 1062924286098341896) (lf 134702322573461) (lf 134702322573461)) (lf 53332287348821) (lf 3326247)) (node (node (lf 117108525670547) (lf 1130485979371716622) (lf 117108525670547) (lf 117108525670547)) (node (lf 499765) (lf 114360350015526) (lf 499765) (lf 499765)) (lf 17114587295) (lf 3195245)) (node (node (lf 84122707067016) (lf 792723704772952100) (lf 84122707067016) (lf 84122707067016)) (node (lf 127008023060679) (lf 8707745998485074772004) (lf 127008023060679) (lf 127008023060679)) (lf 15638241481) (lf 116560312827956)) (node (node (lf 7046897713) (lf 1130534361507938372) (lf 7046897713) (lf 7046897713)) (lf 8707854109071898083468) (lf 140753999134952) (lf 98966515908636))) (node (node (node (lf 109961364447364) (lf 698140414741495816) (lf 109961364447364) (lf 109961364447364)) (node (lf 100617327796375) (lf 129751768203276) (lf 100617327796375) (lf 100617327796375)) (lf 12765570287955020955674) (lf 3408193)) (node (node (lf 7822230220957683957892) (lf 1130534357884059662) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523341879) (lf 17180917816) (lf 8523341879) (lf 8523341879)) (lf 1892581) (lf 3441021)) (node (node (lf 990895282651873420) (lf 91269867438118) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729796874309) (lf 882796790993584166) (lf 57729796874309) (lf 57729796874309)) (lf 130307430383788) (lf 139650862661696)) (node (node (lf 59926672416781) (lf 130852286480472) (lf 59926672416781) (lf 59926672416781)) (lf 123159329734856) (lf 14093889002892771967038) (lf 109961766567966)))) (node (node (node (node (lf 80273610948740) (lf 7822338320538517733428) (lf 80273610948740) (lf 80273610948740)) (node (lf 16040386703) (lf 9127526408) (lf 16040386703) (lf 16040386703)) (lf 102762974726248130400632852) (lf 3219847)) (node (node (lf 918828892453707914) (lf 1130531058946473992) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 516157) (lf 1153002877057957908) (lf 516157) (lf 516157)) (lf 6510321693) (lf 3359063)) (node (node (lf 118208171532435) (lf 1130511268676403222) (lf 118208171532435) (lf 118208171532435)) (node (lf 141300197728433) (lf 15972810840) (lf 141300197728433) (lf 141300197728433)) (lf 16443613413) (lf 86871887822876)) (node (node (lf 125906229436549) (lf 1130533260654116912) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044945627757707400) (lf 1062957271447273528) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443662549) (lf 94568200896536))) (node (node (node (lf 13221666949) (lf 109964048269376) (lf 13221666949) (lf 13221666949)) (node (lf 16308936883) (lf 747672310840082440) (lf 16308936883) (lf 16308936883)) (lf 65426915254295) (lf 3424537)) (node (node (lf 1220629) (lf 1130511268005314572) (lf 1220629) (lf 1220629)) (node (lf 2056371) (lf 11006312484) (lf 2056371) (lf 2056371)) (lf 6510338079) (lf 3514795)) (node (node (lf 31337759301641) (lf 2056280) (lf 31337759301641) (lf 31337759301641)) (node (lf 112713432342661) (lf 8707610890496253411364) (lf 112713432342661) (lf 112713432342661)) (lf 15638257863) (lf 1294366)) (node (node (lf 3288653833) (lf 138005084799032) (lf 3288653833) (lf 3288653833)) (node (lf 100344827939109294114947084) (lf 1062957271447437380) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114783927) (lf 9371900836136794882072))) (node (node (node (lf 11208417415) (lf 116561923440716) (lf 11208417415) (lf 11208417415)) (node (lf 1098981675319574692) (lf 9002893888271801679880) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 53332287348761) (lf 3391797)) (node (node (lf 117108525703317) (lf 1130500273023090702) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953559221) (lf 140748629475366) (lf 12953559221) (lf 12953559221)) (lf 12986944728738600517712) (lf 3482023)) (node (node (lf 253979) (lf 882795697320525860) (lf 253979) (lf 253979)) (node (lf 126457260597382) (lf 9002902910864219226148) (lf 126457260597382) (lf 126457260597382)) (lf 16040943819) (lf 105565330604086)) (node (node (lf 1417387) (lf 138001997561926) (lf 1417387) (lf 1417387)) (lf 5436399631) (lf 17181868264) (lf 109961632350236))) (node (node (node (lf 13624270987) (lf 738675560167014408) (lf 13624270987) (lf 13624270987)) (node (lf 135801968320663) (lf 90169483231246) (lf 135801968320663) (lf 135801968320663)) (lf 2056413) (lf 3178821)) (node (node (lf 47830836387863) (lf 1130494775867523092) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953575583) (lf 135253084520516) (lf 12953575583) (lf 12953575583)) (lf 1990887) (lf 3359103)) (node (node (lf 10551960965571011592206) (lf 137999850078246) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259970569) (lf 1098969576328593446) (lf 57729259970569) (lf 57729259970569)) (lf 17114718439) (lf 139651399532616)) (node (node (lf 130303739076749) (lf 1130534363923857512) (lf 130303739076749) (lf 130303739076749)) (lf 123159329734856) (lf 9445881521099733975230) (lf 117658348077086)))) (node (node (node (node (lf 2483134469) (lf 117659824472116) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176731369614) (lf 6125057697579801018376) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 121510330671253) (lf 3416479)) (node (node (lf 10671480971) (lf 1098963530357309448) (lf 10671480971) (lf 10671480971)) (node (lf 11584834534455200006170) (lf 108861718052886) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 761933) (lf 3211609)) (node (node (lf 118209782210711) (lf 11141341222) (lf 118209782210711) (lf 118209782210711)) (node (lf 1153027620231151792) (lf 140753058660456) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16443547813) (lf 112160655638556)) (node (node (lf 125356406513796) (lf 107762541953080) (lf 125356406513796) (lf 125356406513796)) (node (lf 15772262603) (lf 1098987168514752568) (lf 15772262603) (lf 15772262603)) (lf 16443547829) (lf 7896026202248525037592))) (node (node (node (lf 1543626759) (lf 8265096213702441074752) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 9445480638052814864392) (lf 1482805) (lf 1482805)) (lf 103366625961301253300994070) (lf 3490077)) (node (node (lf 46732801155093) (lf 85221547114508) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150015983770) (lf 127554355527716) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1040479) (lf 3260771)) (node (node (lf 48932092846101) (lf 15973179502) (lf 48932092846101) (lf 48932092846101)) (node (lf 1026937276964864197) (lf 8707655926492527198244) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16040911015) (lf 112161729380396)) (node (node (lf 7046750217) (lf 936856485035114564) (lf 7046750217) (lf 7046750217)) (node (lf 112713566560397) (lf 9445669823322025230406) (lf 112713566560397) (lf 112713566560397)) (lf 140204310421719) (lf 6715326497336932417564))) (node (node (node (lf 4899151881) (lf 139652204838996) (lf 4899151881) (lf 4899151881)) (node (lf 1098981675319459988) (lf 1062924286098604040) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 48933972287513) (lf 3424567)) (node (node (lf 99516339626117) (lf 1130511268139532302) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058205) (lf 140749300564016) (lf 12685058205) (lf 12685058205)) (lf 12987084341976316444752) (lf 3277175)) (node (node (lf 1269899) (lf 137999715860516) (lf 1269899) (lf 1269899)) (node (lf 44535120453701) (lf 1098968476817227812) (lf 44535120453701) (lf 44535120453701)) (lf 7315497005) (lf 123157516910646)) (node (node (lf 1925291) (lf 1071965573368102982) (lf 1925291) (lf 1925291)) (lf 7449698319) (lf 8658002029) (lf 139648446742556))) (node (node (node (lf 9887797112474035109892) (lf 792718755695558664) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1107986125593821334) (lf 140747018862606) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 2056415) (lf 3293509)) (node (node (lf 47832447049751) (lf 891797948303196180) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325175) (lf 127556637229126) (lf 17114325175) (lf 17114325175)) (lf 7315726437) (lf 3506559)) (node (node (lf 105014031999119) (lf 1071947981182058534) (lf 105014031999119) (lf 105014031999119)) (node (lf 114912455614661) (lf 9445624769733565399078) (lf 114912455614661) (lf 114912455614661)) (lf 16577896691) (lf 123159530176596)) (node (node (lf 8707709976289488486540) (lf 1130537662727225452) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14295916691) (lf 8658083937) (lf 9371756731943835041836)))) (node (node (node (node (lf 9463472261) (lf 7896107283534492270646) (lf 9463472261) (lf 9463472261)) (node (lf 4362477613) (lf 8560027915313891016712) (lf 4362477613) (lf 4362477613)) (lf 1098999269653364884) (lf 3211529)) (node (node (lf 1543675923) (lf 698139315498287116) (lf 1543675923) (lf 1543675923)) (node (lf 1548443) (lf 140747555733526) (lf 1548443) (lf 1548443)) (lf 15101305037) (lf 3391835)) (node (node (lf 7896026205551489900690) (lf 1269816) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 46734412161093) (lf 135255903092846) (lf 46734412161093) (lf 46734412161093)) (lf 7047274567) (lf 94568603549726)) (node (node (lf 15503646887) (lf 114359611818040) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 129749620555832) (lf 1679437) (lf 1679437)) (lf 69826975260759) (lf 8265006119719660945432))) (node (node (node (lf 4765048839) (lf 123158187999296) (lf 4765048839) (lf 4765048839)) (node (lf 64324987297813) (lf 882780298319167496) (lf 64324987297813) (lf 64324987297813)) (lf 999917328870719638) (lf 3440927)) (node (node (lf 86321931657363) (lf 1062934733606715404) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362575901) (lf 140748495257636) (lf 4362575901) (lf 4362575901)) (lf 17114603743) (lf 3228009)) (node (node (lf 84122774184073) (lf 16846340214) (lf 84122774184073) (lf 84122774184073)) (node (lf 1026937276964839556) (lf 1062939679261130788) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9076870068535266164902) (lf 100067638165556)) (node (node (lf 3825508361) (lf 1044942876092203076) (lf 3825508361) (lf 3825508361)) (node (lf 8117504253868195217548) (lf 1099008059235991640) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17249001717) (lf 7895981168451274506268))) (node (node (node (lf 83572078723204) (lf 698136016694919176) (lf 83572078723204) (lf 83572078723204)) (node (lf 65424767508503) (lf 9003074032256896827400) (lf 65424767508503) (lf 65424767508503)) (lf 12691792317210304249880) (lf 3506491)) (node (node (lf 6641530511650192507012) (lf 137998239465486) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362592311) (lf 15570108472) (lf 4362592311) (lf 4362592311)) (lf 140752589668560) (lf 3219847)) (node (node (lf 103914386137229) (lf 1130534359360454692) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729796874311) (lf 9445795905419894161444) (lf 57729796874311) (lf 57729796874311)) (lf 130307833233612) (lf 112163071557696)) (node (node (lf 59926672416811) (lf 1044949473161969744) (lf 59926672416811) (lf 59926672416811)) (lf 6510223437) (lf 1711431637323710524) (lf 9371756724247253647390))) (node (node (node (lf 112711552835723) (lf 882790748243132424) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772813337) (lf 9932832788) (lf 31339772813337) (lf 31339772813337)) (lf 1728667) (lf 3260743)) (node (node (lf 118207768879251) (lf 1130531059751780372) (lf 118207768879251) (lf 118207768879251)) (node (lf 1581121) (lf 140750776959046) (lf 1581121) (lf 1581121)) (lf 7852630117) (lf 98966247473176)) (node (node (lf 999903581552459918) (lf 96767425577008) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 114912455614601) (lf 9445840942515679576102) (lf 114912455614601) (lf 114912455614601)) (lf 16309182643) (lf 1835104)) (node (node (lf 11879669903) (lf 9002686722688942260232) (lf 11879669903) (lf 11879669903)) (lf 1744981) (lf 17249067233) (lf 7822338316140471222316))))))
set_option maxRecDepth 524288 in
private def p21605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33c615582a504e518a607d800e83f713ec33b8278817b1af431480bc83eb07d414e81fa99df16d42e54ced815e0512675c04706a509e600d827899d300340444ce7808e339629a834e99c715342af4cb797de088a5f8c2f317e1191e33186468cef32dc33b4ce189f2150a66fc4c318c931161378c44986b183433e4565894e159213cc4fb04f102a62bc848501520ff220bc0531869104e20b8412868b10b41a24cdd80da121266dc04d06a510ee028843b06a13366251841e99af14bc66ac047069d334e29585488d8f1b7c3634cd183ce14041d68cca8cb71bc432d82968db3021c070469b826e138a34bc52f07020d3a338c5b504ed109609f806288431084235842489c7101c00d845d0d2e1a6c36f86a50ce21b6419384e30b45333e2da8442999b12940b1466f88f611d421e462b8556084207cc01b080e027c19380f90cde1b743154ccb8a961562664c10b0291331e2a68cc58ae21694279426d806a1492134c26904da0ada661c3790a911ad636f86b509c9321e6438058998318cc31e4cbf83ae0ada643cc870ce132f60af80e68027004c64045258a4a10ac1a24cbb85fa131c0be4cb98d0232de2a186a50d8532d633d86ba9903140c2028326888b0dec6404443888611cc2224c4780a6311a659c3f5088109e6203832684ef09dc15182789963007c64e4257809a0d3a129c2570536094a657c14f095a0ba42f28bcf02e132b625e84da985b014c6164cab820a13142204a7f819e129420f4133803e017c004808c8247048c53c813515b9048e099813914fd047e091800b023d10562d78414995332a46558ab7037e2b7a655c1c303962aba654ca11140e07045014ca7805206425f3c2e1095e31b22b3c0a301bd1596006807d17cd13a62b384e90ac9329628c81988827104c2424ca385e609c2650c0a30239327e06d8250993b01ac0464c9b88ee0ada64bc0c7192d138630284de86330bb418c44df89c211a426f4661852e19b43304c9984ca1bd432bc6db0cad325e252830c82cf05440b34c958982136a045c06b01151b4e33e86df0da5324e035809a992307440074c8f85da0c42646c03f0689322e11582b6991314dc2794c878dbe187a642c00b001a026a641c1cf0421241e4d78239120d103620686e70d171b6c3454c81804a0cf2371c4f30ba615f424246438c86062230bc6e30c2e2b4635484d095830afc183467b8dba19ea0d2cac115a22b2c0d28ab695a306f40d88aaa95832ab456881ab158131fe2388483077d15e62e9857886cf13ec1b3832498fb073c15b45798af2121263dc0a301c131e617c817c8123131c17e85f0811f023c002809097bf0bd45ef4c6d98da134263bc4a306560efa63ac5d1098616ec2f74c73829e0b94076817098e30b2c2ab85dc98df134c636c30906371ab4357866882fb054c0be4319839e088410b40e9829a1344204815881c7038c00380e880cf0c6c14c831880cb019c00180648c1f00bc19c460d8002183c306439d8a9e0e721d9c06d0766023261bc051186d31ae2e885a50bde11cc2c04c698bce319e37786a6980b0884602462f8db618ba61bc43b186d319617d85f28bdb14342a4441585ee17b2208c411082a1212631c4a3078531862cc85ca98bf08ac1394699805e0392308c6110d321172625c151189517ce2e885f28ac707b42b14c5d8062003a62dc3f5090931661bc87a28c531b7c31448e591ce23942424c578a3200c419d4c558d4a19da629c37d0f4714bc1a74645880e1e8a30ac6150c8901c60ab807098a3117460e8326989f1b3434c4c4d80de026a625c485054205a261fc5350a7a084a31dcc3f0c7531262b48216988f14f41a74c458a76068a08dc0a30235310e1f284da8c6f128431b4c4185b2059261fc6f10d4d30f606c80c7001d30ee06180d3001d059625281649873128c20e4c378a720d4a61ac53d06a5308e0a88c2298670b4418a4c3187ea108a36ac6730c4b1b543124c2182a23082364c6d50d9130be36f8670985b14f40d14c2b8d921b543394c298d4e1a3e378868e984f18cc354469397aa1aa2348c6af0d25186630c8690984b1a4c35786589847129c610c2d302cd190e33b86a50c85307e1688bfe983b19c436f8696978b129c5e245ed8ba217b260dc6710dbe1af260cc15302ae026a60bcc0f0a9a158260ac6510db61b9a609c1cf0425304627784f10ae1303e27384e90ae1303630d86ea981701cc2a98bfe9813037419a8424980f1bbc3704c0585a20c42601c2ab04353006041816697ff073c0fb4be585be2f925fecbeb060d2fee33386338dca18ca5fccbeb060905fe04c817e8c9f1b943274bf787e610e25fac085031607e25f9c0af0b06107a5f8c22b17df073c16a82b697db053424d815897d72f543334be985ae03341864be782ce058c16b80e497cb089c1324be38936176a5f0c0d502952f7e0a9810302f91ace28a833c8cd71be4182861d8c3a19aa305c60b0d6613925eec10702912f6e051800e97b3054c0bf4bd787ea107a5eac6e50dc52f4e3328bd18de218ea5e7c6f70c831abc32046ef8de21bba5e6c07303ed2f2e167831097930b540f94bc78dde1bc43324bc582a2021c31bc2d902cd186e30d863682cb05440678164861b05440b2430b861a0a3c18544d7829a123c15f815889ab053c25782e102e1118626b846109a9) (ReplayFast.packedGroup 6 0xeb44db4df782aa055c0074df583ca22920b7c0ef02dd184621586110a4937ce29e80531a8d37c603a815a9bdf13142da8117088137b62ea854f090901be252806f00d6121415081669bd7123c6b74d1f81ba347a6f4c10f022a003a1d7c48b075d379e17a84c5022e05f26f2c2f5020605e26f1c4c5020a05ea6f0c4c5020a05f26efcc2709a50cf628a86b3067a377604181689bb711ec23a84409bb318ec2684dab87da0f02342c4970d0a36aa6ebc0cd04a5143e287856109e2166a6eac5170331374e17d82198b5a130c2f7421584320a9410a4dd1819e33326dcc2d71b7131c62458d7718e1373e1f9865c9b9b033c20e4dcb821205226e4c4bf0bfe0bec2f84dc789422fa26e2cbc70bc9370e329864c9b8300840304dbf85da0b4c373c60506291a2e34586e69b7b0ba425d85e69b7712fc26e4db9819a05826dbc513032936060578d809ac30b246b0858b0c721bb46d5457d8afa0ff26dac2cf062931260498c489b670bb418a4db18b5e17ba6d7c2cf1ab136b616983149b57155c24b85de9b5312fc2ff84dc9b4f125c6384da58b1630521d7c395075d1a2e345840e994706746514da385c61792348c2c70b16176a21cc69108713686113827d048533b60758cec9b3f08ac1284d9d87860efc288833c9b37167407582769b332fac2ee4d9781aa107a6cac4a10c6e0c34013807b017e003a60ac2c7182a176a6c9c6570c7d0cee28a833a9b2312fc26d4d8f87ee02b2346c6390d1936365ea85da9b170bc418a4d8985e230ce3008c329b0f0b3424d85530bb936160668250862f0b4411083169b070fd421f4d818b0609426bfc0d504a135f6025800e9af718146bcc3e909bd35de3758687099935d617583109ae713045ef4d7185d217945e781729adf02cc0ac4c15982a090a6b6c0db061935ae2508aa49ad316842f2431785da0c5a6b3c6050dd1359624e86e908e6106a6b1c4bd09b93586161849100ea02ec0ae46e9893a1372316cc0f19a504ee316813a8d231a4437b46638cc61baa342c6e90d0a0eba316c6330c59357e016819082eb0ba40ba85e51abb03ac2ce8274832714340c94c21894230826adc4a102cd0d36028834c9ab30bac18a4d57827e3282628c137080e006c6284d558a1a354e01181949aa31a8c1c0810b00c51a8e1c086a29987142c6614bdb80922f6a6a7c0a50469353625f85ee9a9700a40ca4d3d8a3234f26a4c4c517b115ee2bd8234997b009c65e4d478a3200c468d4d45805a145c12581969a870f7c3d94d4180560ce269fc51900620cfa1cec06d073934f6018833c9837306c1924cf38a160e0c6794d3b80623472359c02f0d6533ce0158cf29a5b142c6964d3980a6316212bc52f04ad1ae628286b89a6f0e0c2a44d35872e1542699c22b04e9095e1be82569a6314bc2a44d2f809e3472696c379067534ae11582f304e934a623484409a4f0b545ff4d2581fe02b2691c023008a3472690c50d0329347e2cc84209a3b14c42868d1b8346065c5f881949a3314640cb4d17854a07da68ac025070a0182689c519032934460f581949a1f04b4686c345085a1846308867e986b027c0348015186a0d12685c04500bd3426023838100c1341e02386969a0b00941c3806099fb03341e3c2d7094e0c321e0c3c108da0f1a551c01b19f910ce551842d08650d1601e834486270bac1894d0389a2340632486a8954308ac12641d783ae13ca20cc419067d1b963728aa087430e8432e46d58a0201a400c81e700f21b541924cff894e2a9260ec45f183a0c8a67ec407064529be17b82b68d5f1abc5374cfb8c66135a55dc4f70a851abe3578a6f008e2acc1e883530a6a2aea67cc6bd0a8533de00f805e98130bf42638bd896b30324056436780320d9a558c50b06752a96169830c886710cc5ac4aa3954610ac55246df8dbe2ac2600c22d01592f96022806096a31d6407b877c956b08c40564a93894e058a4a9c4a30de3107423d83be8dcb10b42178b508d5f1abc55946df956a10b454946b388321aca351c0470d451b7629885488db7131c0c046d7873201c2367c95312aa1212366cc2f06451ae61d483248d6f141c2a4436787520d9a2bbc5cf0aee1732357c3cf15611ab62608bd88d4b12840b143518a7a0d42351c52f06a103e609680f881d3123c07446a1894630220acc14d02b105b60a7816c82e7053c0b9469f894e30020adc14d02b505760a6815c8cdb09ec5f24175829e05d20b8c14f02e105be0a7816e82ff0be40bf427986d609e231cc66d0c71192e357864a8d0f1abc35646638d5e1a1a310c6630c41184e35286128d031a9434046278d4a189a342c6cf0d09194636d86508c931b9432446098dca182232ec6f10cb9194e378865284531b34114469d8d9a1b5a311c6df0c45000636e800089cb1ae4272465f8d6e1392233c6a308cd197634e84668c971a8423346498d3e119a14bc65f052d182632e82968453192c11441cd8c920732000c6090001184e3098000999b05446664c9589423252136c36304d930161768c0499eb14c42f6463782a218da056c155015916062e985808bdf17442f745f18ba217c20b0c15102c1058e0a8816282d305440b445518baa15420bdc15302f506060a9818082f3054c0bc4be3859a2f8a622c04f188910ee29c843a98eb0bdc63a40918ba20242679c3bb0675)) (q (ReplayFast.packedGroup 6 0x25fa0f7c02903dd064e191819310ee37d443741938326227c4a34193837e06ec4bf4011926a18840c98011123e11c42b480111b6e000c15882a71832086a238c011064611c448b854d0a0e07b42b044718022064c4bb81b3135500460c9848308e2256c00882050d3618341bc837d198a26ac0df895d00520efc491469b840a00440c985c10f2236dc0f680030ffd1836008820503261e444ad83550406120c23c847108fe36dc0168527040a23944f389d713f2240c4e289ab006604e445840118f2a14c44ad83550406064c0aa8479054e0ab423f81530c1a36dc0f6802d0052149c00180110346248c1cf8c7f0ffe0df42e0843d04ea047409386cd11a223a446e88d911aa2314291842b0d351b3601983d900b2273447b89b30c3e101c366460d92b6080c241847908e211fc30688c90d9e23241be83d1156518364ad8203032606fc306837d11a20f444cf460d832606fc101860c8f2b064c2988259040a068c0018db70f2211e423f8c2d0406120c238860d037e2324367c3d90d9d1e464ae81bf13551836306899a8327064c4ad83230406217c23c847f0f22219c0278c45040a224c3ca843d06fa0f44443479590be14c41a988628f230c8c0c9820310be1e4412c88728f23064c191820310be1e443ca8873985a218e48988828f2b0c8c44d886f01d621ec4448155053e054415382ad04ea170444b824f04761e54073802f10fe1e5e20288148f2b064c4ad832308e211fc20d832b06f20e0c4dd88a28f2321ec444813101d60a7c1538471055a11fc43181470f2a09d42e08897083e0944204823d0f211e56075888908f211fc6168883087e10b43cb4193864622241538471055a11fc439819310ce2294431812d10f6245c1388147034e096c6db8527129e10742038794914b0c8c45241938646064c452c917113700b46db41938646064c48b8527806236da0c9c32310c6222443f88a50326245c6db80030b8221ec4398155054e0ab40a982731136049412e8527084e1a6a0c9c323053e0ab448b825103da064a452c32311120d541ac8d31110518863108934911b0c8c43546218646188444688eb1235223643d88fb1119188619189091b6e07b401680110062080c43588e1006622944f089a5137e23f41b6813900b2188433c8aa3073e13a2452c033114a072c4798997134204d46438278921324244468873036a21ea470c8e103962342491c1ed09d1245e48f886f10e6069c43d4913840a244a484c909122d247e48f81bf0366251248fc9670352252a48dc9a50386252a475c1cb11d5245e4d281b712cd244e1ec88929213072c0d9897091f707040e5886e91d722340df89588f57042c0a2460d87b22342271c13f00bd07be28981ef03290c8e19189310f56010c0aa81531212311429882050c1a24f40d186b7126e248c291825906aa0e046fb892d124e04746ab842b024e138c47547ab92620c8c3d588fb1213244c48b48fb9bf200840aa829f02a20a9c23882ad08fe0114298860d034609d42e0824f0836039a3d5c9311212244c48b80450a62183435b8381028a1eaa191c913122e011448d832311f5244e48f81ad034e244a6fdc38b00c124c648f89310382071c489c913123637e60118db69bef11e423f8381087934c62838d308f5711e423f80eb087e11c420e8927125a23ac3d589229b6f07b46db47ab885a101c09687aa998714bc6614cf5803e0182662c15502ae014c0074c53897605ca4efc49b059a17724e8cbd3060d26ee2a685070abd256e29886b691f7244c0dc891e917f00840a2460d82aa055c012800e8647055c0aa8023001d02c6617860d01620c8a45dc1c512cd22de0e289a4916b33d410948b1880e184244fc1bb038a252a18ec31d12b51ffe14f82ad032637dc0168250863b0c742a6889f0ffe141c2b047ff8ffe24c244fc7ff113e24c2456c52b0ae1227e295831d0a9a11e415388ad113e11fc295829f056207c418e85130a9a0ab42e2858109e522b618e854d053e0ac40f885130a563312452c37506de26ea451c88311260f34443489f8bde15c242dc1c91235159e01785668fff246c0e3891e8e6f153464446d5831607c218ec91b126a37dc14f82b103ee120c238895b0daa216c0f3889f004a0f1418e87ff129e228c45a873691470e240de89be8fff079c6fe431d88fe11c40128021083a120c1e2885b03ce228c1d687ff114a23ec18e8ce511ed2296203892c9147009449147fb80d201e218ec48308e20c741ac83c50ff5227e36a886a90b7120c238885b004a008c01083c5117e22940de88bb114622d444f88ad08e211fc45b841d080e1ffa451c89f115a11c423f838918a622c445b841d06b2101c42346d59146256c6fb829f056207dc6fc89df13a21b540e48c1911c11b560e486d5137e00c40dd89588dab0d6c36a49d19bf607244e84dfb890611c429a834f06aa0ddc1e28dfb1832079c46a8dfd875a20026fdc6d5039226fa4efcdf91bf60eac0e489de9bf7120c23883c303ce0a7c15881f70e6d37e60dd8df9038a06bc4b34df9838a256c0aa8157041e252c62e8cf506aa23444cb86d5875a1b5262ac6cb18aa0c926fac1b910f5253e4a78031004a21ba4a7c87f0046253a4adc2b1054e306410b48bf92b637d445f495b83c6079c4ad49b785c20c1a45ac8b507560e9c45648b5916a) (q (ReplayFast.packedGroup 6 0x32fa729c3f51ca3128c195841a9c9f044c086800e9c9b3924027821098330b9460c426185ce12ec446826102e123ae2e988ea9c97009c01482529c93085c10885370345316e2518c5a93f3129c16b89f89c8f0af41844e458c7e25fe317813c8acb244c16b8151094e33f434f856512fe1a6a6e6c2f51b9939062cc84a51c81352e7218d4b0499344625d82e917a21bbc6884db185ee36c2721c24d0a2e094248dc22b1235390606d8bd6852f190414b4e3f849e144c4d040e18042038271ec2e3061138ee17185f9061138e6020805e9c6f0bc471ac6011b692fae5f583089c670bbc5ec4e3189460ef2717c4c5022e060250bca29142e07045184e2d88fa11bc20e4c1b875a306a508ca11140e2b0c0db8ade9b0b14ac6c24e2b97f60c1a35fc6c90d7d38a624a82bf016a0562713c1ab158538960838ca29c470bbc18a4e2188ea01ec0384e1f838a07240d78b6a934b0b345f643f987f2169c2c889a4979f0ba425d8bcf1b793876567825d15cd33161668cc49c3708ac138494580862512701c0731c0538660be804917b1385e16a80d70102058267bc05f19ee00840b04e158dc21bbc4414e1388e605f2708ce0f10fa071c4474e0f90f226040e5898c9b0b14b42f94aab9b0a28da502c4b505d2220c07b8bce9407280c0df81b31555280e50281a71405284670781b503662842707cacb03962812706c5d7149104ee166813b17d9382e12282b69c13194c3184e0796e228dc0df8b329c0b07045554e038c361b6a700c22b0b5e09ca6ffc043024137f600f81f086230bbc1884df7808a068a6fac02104a537c63038ae69bbb10145c94bf788962fda6e6c5b5022e09d26cbc0ed04c92e161a18b849b2b12ec6394d85944a06ac52e4d698456327c5f885d31ad1360616f8283060d35f610282729ae308b4051824c9adf0b042ed4d6d8b7617ca6b4c22b17e20bcc2ea88f29abb166406a82529aaf14cc2de4d378a7624d269ac02b083934c602080490285344e084834908852f3e5e781709a2322346ae817099d711ac23d83c4990f0b8c6434c499b7a31246294cdf9282250c5f84cc7981a1b6a662cbd50c66126c36d85dd00e6154c6934487890e2fa2652c5d503a60ada64fc2d5031a165c1274c878dc21bb443d891e8c5304043144c7f808201824c2c087130931ae0c6859704a5319e07d8d8e98570fd453f4c19844a196a0aac155045a2fba4f3c49b059a279c0ac49bb813226ea551c18b01a2094a4fcc0d71bb9279e6068be293c3131c5ef49d7985615624e6c0c501ae003a4e2cbfb06111b6601386d8937f0aac14e824e9377025c00749b38182003a4d5c4930bbd269611785809323151c4c849a1849e09440168194933f08bc2c88c6a933716b466f4997845a003a4c8c5970b95171e2cb85c69317128c19589030835261625381689193129c16b88c90d3e0c340bf856512ff0314007497783aa086a4aec30d12ba059a4b8c1d7056d259e0148d2092c7012c0d1495d804e02324acc167061a009c64e48eb845e0ada0b6c0f702d909564758254929f2744639494b97a60c0a4a3c00d0241251602086cc926f0e4c675838a926b131c17e85f2926315bc279489b894a226a493c1d31a69248e16f8bfc923f1874183491b85ea0ada48bc0291a21244e16b88c8921303dc25a8170920711ec1de48fd81aa108247dc8b7032a008c1c948f786561082479c4f311ca067c13948eb855607e22c2c5850d6923a60e781f891cb16a42d984f28d370b5c186437586ea1a6a36ec3890db90ab61b682ac80df05440374565800a1592449c59911250cf628a833c8fff12a43ff48e18a3a2aea46ec3f51b990ebe1ef83ae82df12d40b748d9897635c246ac2d71b0923461628d6e8d73142c69b4017802e1ae224cc2c90931223625d888c91070b9c44146db859a1b6a322c0470c891a46249869080270db400948cd8086355a464c4a51ad9231617786ac8d3f054434f417f82a605fa45dc2d302c9029612380a48833145420c48b78062344a1a8c05306a122c60188ca491470ba45e886ef114522961778de0914712ec44681710b3a03ac2204499893237c244fc4c109b9226e186816700d630f244bc0d902d1224e1158c9e911b0ba42f24889859a126c3198bd502b236045f14887892602d41668158910712cc6b4487f897e0bdc2f7433d866e129c19e487b89762f44377817104be179243bc5fb095a1342439c599083d21be16c8d9490d716bc13a48678952123c2684863896a03bc0b8485f89a2216e63385e48fff111c5fb4491898e0bf42f74467872a124423347958b32365a3c8c10305ea09c237dc213042e01ac6be46db8936056a367c5ad0b911b3617e86da814b02942bd469b89f619dc009464586fe33d220cc02f083118861c38cd68c1b010c051813f0241153629a857088e313243034323808a0104108431d8096324a156c1350c890a9e15386ff016a1c42153c0bb016e1bea0c9c3b918ad004649a80110326223442d88b71315064e28382a70a5a331c191886b032626440e289aa83270c8c0c981ef10d60c7423880530a9a012c1ec82ac8a9b26140e2899a855b23440e288cc854f0a9c191886b0a6211c2153c507032607bc18e8003032e0c8c43582b1054e0ab423f84710096085c2a684f30b221602238c4711176258a238c1af0366) (ReplayFast.packedGroup 6 0x38ee2568e3a9b57108445d80d31b563ba40304f158946106a321cb4b037e2e4a194c64306513c4e1a885b518592e265bd8f131e210f06283850d0b82170c5bd8f11037206fc0d38a5716f20f045c585d717110f06296850b0a0e14342a384eb0b82170c734822107822ec41f64f13837e295a788cb570bae2d6a5bdcba30bae2e825bccb7b0bae2de2786c5471b17311445fc8bf17c932f65ad81bf17452ec624f8d651e1e358c26e82ed176211d46d683c51dd232f467a814a9767127c1688d8b062a0bac7864a01940204e41b68b929403294452583590262295421d8a00976336a46ac85bc975f128c20d847b07da38c252dcbc1080a2ed252ccbb11766175c5d74a5794ae296c2eb8a589e1f02346da4f0d9ac616f25a9cb5306b22d2a785c0ed05ca285a784c49d17ad3c1e002800300ba3b6a782c9a5198205c2781c8d11982218a64cc227193135fe1158d7e9e030be42638c091dff05f407d89ba9dfb379c3894efb891e1c6a6f5c6910b161a2a633c2c502b105b6172816c986b030c633489385ae224a158c2c51bd5004615880110aa60a7c0fb4175897605d201dc03b186931a62568c6909a13be65dc8bb106d2296277bc2cb0bb53bd6164815a9de7042c6674b2781822c9a778c515067d3bbe25684af0e612b462578ad0981b30346d34eed85c2218a650c04f19412f3644486db05562f32560c2e115813bae35484d29dd3002400180889c2318ec2694b6b8a7a13ca2a8cb6b1c210ce6622843c83b307642a8402b80560ce2771c47b08da107a76fc2c902b1392e77186f69c77216c2694e0f843e1cf2046c2a30532093a006c00d000e02326eccdd91c1d387e725808a991f0b3c647422d800e08b40648e58965b0fdc596491b82a6246a708cedf0e09376670881c50392269a514c9cd0619289e5148a269a4b0afc0ad4b81858238ea5b5c45908a61c1a5b2c70308aa1d82593c3fb164d20d624584890ee11e76284850d049d1e6e3ce879b089e20d23cec455088e1e72522c2e317d500ae018802a94631bf422a872a90bf12b442f4a299c3e28c40d881c7145128c670f8a31035a29125b1c2d7132e27341284b59894e0ef259ec71f0e1e12643944b2d845a2d62593c22d1a492b7e45b842294df1c7c10f872494772b7c557424b916e1074125841a9367009c4d943378a220cda51cc0211366018a50fc0471433008c030463b8c7605c250bc4af1bb205c212ac5d1045629ba0d5c255143e28640d581c3142d287e12a81cb036a285a50cca19036e2c9a12ac255143e069c0df8a16943f2dac0d48a4484ab2cf459681b3143d00ae16a802b005e0952513ca3916c62d940e58a2694732e0451d81b514712e060db81b317013b9e024804b1c353b964cb82b69dc71a1c2694beb85822fac6b74ee197aa369a76fc4550ed5251e00489468d0b155c16586849dbb39ec660890881cf002c00180e69c4f163c7134edb9876052a76ccc070bb93b5e083819d04ed3b566538d5f02c13b4e06781689b2f0b946cb48dd894a2372768c4a502cd066645881990a260ef2767c0810196058204dc0050006026a6ffce731bfd3b36011805e9d97069c5594d8b85a2362a764ce9500cd3b1e1138d9385ca364a75dc4a701963aea335c66b11053b162cc8d7e8283007c0a0498585b22612744c2d105da08847444e999d3208d244bc4a505b2020444b4ec399263922760c4c5196531261798c489d7f061455647918f22080c6f24ebd8576090a75dc08302c53ae616085dc9cff0e9c42246e38a721b8a6cbc63f0cae089c13f8d9699c7303c671494b84f6252a5f6ce7f17d93ace25183c51d660f0a75bc5130abd3ad62d68cb28be716bc2f94eb386560fb2758c27f04c93abe2dd8cb29d5b02140f84eab9816199a754c57f07f608d24bbc2e912ed3a9e1f68b0a9d4b162c24980b718293a3e5f68be3015e3a3a751ce7b181a1a42750c2cd1d4138ae1448e2b11a13a8637986f91d3f3a1448f4c9981e2326274ec23104e93a6e2d0866c960f2b6c583823b15653a66608821a9d2f0a7418e4e95812208246044d6d85ee35b2749c52f09e538be14d827499d30bd47174cbd804e33a465e4e9185ee16bc30085ee9d1f160c5eb497f92fe18d2742c2cd1d09326617385a11932220a746c19d04213a2e286819683fb07f46784c4997a21bbc68882ab18913a260e78c0b0de618f46244e878b061722742c63317aa2fb4741c23d17c53a062ca858f126139fe11f8be29cfb16542e74e7b858a125405d81589cf30b7c1834c0b859a126c3198bd5181531261748c4892130b944844c0b8db6302c2ee4e778a5a16f273ac63302b134660188d189b2703dc25a82651b2605c230dcbe309361bac30d88d09ce7001c005805e9c4f16542794adf9c4e2b7a126c029004e0932498c56d126139c663d8e589cdf0944016824e863b085c18e82129cdb0024001808c9cd712ec174817090f70ba443d4e69803e2f92629c2e918a533de17c8cf69ccf128c1e2847b0845365616b8d9499ef33dc04c804302f1399672c8023049936560668d4b1b7125de1838bd31b2914ce2998977001d28de0da8a369cc7075403e86d69cc3143428482529cbf0fd472ec32b1871044e0898ca2831f035c0c782529cb7013c10a4e59849a390c0ca4e578a26158272ac22b0b2e16444794cbf8baa)))) (q (q (ReplayFast.packedGroup 6 0x1bcc31984d71aca206222fc5c10a16116c78b8547030e20342e1850713fe28045a4836506b20db45d48b9d173222fc52586451022128c1e2445b830e038c40585c30b82151c28685070a16205422d845f13fe1014500445f902a203414088090b6a16bc40b8b6d089217e452c8b5b197a296c20581a714ae2a3c5a28b7888b7151c0c3880d01c6202c2e185c104c60a0440485b50b5e205c536881a84c7151c0c38a8d1019061e2e185c10a8e1434283850b01c613d42ce82c7104a20bc14389ff030e211c2c58b9116822eac20385f9109a2e342d785ad10420b7c11382430c9a194c3368263085a06a45cb86a30781061e14389ff058e16741ff8421015e116c5c88b411756061c2fe85f9064e21345c686750b5e313c410845f044e03c41218dc30cd9116e78b83ff050e27fc5a58a4f0bb2175c5168b43030e320433a8c4f10a216745c6845b095a392c6d14851884202bc428844f09521e9406787cf1bbe135a527c287175217f4428cd65109520962e185c10a8e1434283850b01c620942108ae310a22d2c5278b5304fa08ec40e8b550b6a2d7a5a9c9ff06b20db45ca8a47008e3702527c5c30a1a141c28585c10a8e2d2c29685d716a6293c4ff4b538b861704071827d047620742da8a249697280411d8b4b0bae2d1a428c85104fa20742da85af107a21045ab8bc30bee2d4a5afc83d16af11345a9cd65107d214678b89ff10a22e44419835906da128c7188b97149219141e24ae38b82142c1438a6b0b86170428385470a160a1c4ff852d15c62d262e185c10a0e151c28589ff0a5a175c5c7835906da2e5466a8a4695c72e4c5d48a4f86b20db45274a258a16141c2868b5b16962d4c5af836d0d462892546c50b0b8229ae5c885c30b82141c4ff835906da29aa536c4490bf22f0a412c5c30b82151c28685070a16038c296882514da20e42c58ae304fa20742da883d08922d5c5df81a704722e245bc8a8d168b00845f24ae393fe0d641b68b9719aa0f02536c5c30b82141c28580e30a8e2094296828713fe0d641b68a6b149e2ea45ca8a470bf21a8c2d68b6c94d717042a3852d172e33545244a4f8bae29065258cd5173120964128839050e28fe5c88a019726175c5c749ff96f62e7a45fc5d7075a292c5ce8b990c8a29b2428cba717422e441b2835906da0eb45cd8b971492191453548258b1629645c88449050e09f441e85b5103910ee413831f10490d4614c829b08760d4413843c1947e10145244315988a22fc0a440e39402170c29685c109d6151c28685070a16038c18a89ff00ca21441e0845316c1214618a8a010b8617042a3850d0a0e142c29684eb01c627fc5208a4f063e2142527c06516922e440d38d8b16e5214652085c30b82143429684eb0a8e141c28580e3062a27fc0328a0110a22dec78881a71e1a2de2428cf0f1022114c224877f10a22ebc2da8801104a061413e8b409483170c2e0850d062a3c3c2c5874a9403170c2e085470a1a0c545008f0f0b162032500c5c30a5a170427585470a1a141c28580e3062a27fc0328f0f101a28043bf8a4107820fbc5198bb89483111c5288849175616d413e8820940327fc0328b45140127fe5c48643080a290452789ff1e322b8c5288b618efe2d165d98bb095c72d840df8baa93ff289452481a7146a31144ff813102921e92528c4470bee2e32527c40506b20db45298a251492069c6238a3494832e2432184051402115c18f835906da1ea4529843b0291190e32185d7149e2d240df8b90940321142ab87fd05a23c3c6ac880d1042162c13e8ae2862b038c28585070a1a151c2e085c3062a2802516c3dd1c620d9473f46438c862942500cb890ef2108478b80af1402357445d8d650efe1234516880d0f9e0b1c0ac86350c6619443548a41168a134c25684a9171b21342d68848968b0b1c2eb85f7109a16bc6d0882094830f747188a32945b28046b2877f029210ec6228b451c0e28941fa841b09460fbc5198a2d034e29025a2c36d06c62e340df8b449c0f381c51281a71c1a292a512ca250bae288a703cef90bae381c528835106b2295277cca4f146a0d641a88a5294033be478c8f1f14021ec42268f1c940328042eb8a231492069c0988a35188a27fa78fc7a51092113c78ecd650efd3c6e2d788209e331c2c02b876c9df30fd420d849d09461dfc1f78a330eda3c6477c85d717753c6622c870a862b038c28585070a1a151c27585c10a5a170c18a80650efe2ebc6b28bb11b553c5e23d846d083536ae4028557109d0c563bc854700ca1324071850b0a0e170418a82d11b5635ee3b985570e75038e2e180670442038a5d7cbb31af50c562a380650a1613ac2e0852d0b861084069813f1a120c546c183f508d2106a18ac3151ab20bc42de4b6d9036162c42b40e381c6170428685c31e1d28ce3b683e30ee5038e2e185c10a8e1434283850b09d614b43a58baf01c61dfc78b818516be0fb45b640e385da36b40718f1900c9039e0738dc081c728cc0718f1b05161c2a78dcb8f150e2e7c1568a46975f142c2e085c31aca142c2e085070a1a151c2e1877f175e0fbc39d818516da2d7a78ccbb11af53c5e3fe880508a6162c5df4b6d96aa132c5594a33829231145978a21148e069c5194b2f96da06fc0d98b2e96db2cfc0d48b6c9dd307140df8b3696ef2d4c5bb81a71731) (ReplayFast.packedGroup 6 0x80c46b41fb86d6206441489330a3e07ea22dc8191266116c404c919036a248222dc45b101220642e548098a3e20a41b58c4510aa0d1448681c712160814101880890ab147c1b58cb890a304c468648299052268c0da81c712de2624102820313d20f6446f484b8a7621260d98972908f1af447043d387a6197241fc89103da21e2415c9a903962242414c81913c5206e1ca8d009033209440d881907d1209628685d50ba61ff240dc50d05660aa466988b48ffb1514279436b8ffa0dac494886d06c624ba40cc48108de07b414283c4877f120423783bf03de0ef240bc46f08fa21ca406c67918ad202e1e688e68ffb0dac40687fd1016274a3fec7fd06d601144b681b5102d20363fe8045101a0d8440b81b512dd205e1b58614901b24cc405c7fd008a01041aa82b305521434669821a901324441ec88c68ffb0d5450c46438f2a34f21b5c35506d6287c32147b38cda24ca3d2c66d0a3219d44b981af131919e6240846f0a4e0a7c1e1436b8cf219b41b589c10a321e4e33a86a392e606cc4d3467986d60d540e581b70cf2311c4b546798a3219d44b4464386d6220428c867510ea19b4447836f836a21f21b5c64306de0d541b58a1f1115190e3368643111e0d5450f466d8a1a19b21a7c53d00a60e4c1a746758baa174c5b5466d8baa174c7494653805207ac64e464d836a25d2192c3ad064907b62ea81ec8c8b17542a6c5d10a9907b60f68e568c870db44f1408d8bf2023230ac9a306c226722ecc13708b900fe4ce803f12d1175e2ea85d30a3213ca2e0c4ff080a0e9c19044f589e6117e29a821288b713ec27c89c888af011450c44518bf6368a21fc2d302c110ee2a581e90ab110a639d821f0ec9109617084af18dd0e8e333866906a318cc5ea868701d303a45f1432985fa38d206dc0b5134a309c06d432789820bbc0be43158a0a0ca2182c04300421092181c0570a5a152214fc1eb116d0a160f5896684cb0e242a442258a5232320c4c3ad003231546684187955e2b0c0d48a0682772d0459c84051675038e143830481b7111c433408d85c612cc6e28b8080af038c28685470b8216740c38253015e036c02b882f051a0a043d288211bae16d42d787cf109221342fc82e3096617940c486f280af036c0c385c30b82151c28685070a16038c0468a59050a015c146828104ca0a7c226813b0f5a35943d9413b8b861704283850b0a8e1434071808d14b2061c14280db0276015c146828104ca0a7c22682531aba04fc4138855044a16bc1158857193e17e46d58bb4853f214c6ae87b084cb112441485af04ca216202bc057089220f2142c5c30b82143428580e30a8e141c0c380db011a296409d89bf04a616d42d6828500ae114c22b883f0f4212f409f84dd09be11ac236843f008e095c322807114710a16140882d04cb17e4578413b8c862d1c0df8a4c811b036c28685c1030e094c2e185470a0e142c09d808d06b20db4202826514a6297c5118e07034e16d46168a3484cb3704022804716ea069c5a741898c662692046c1870b82143407185c30a5a151c283850b01b604ec3b2808d04ca16d42d7822b049e0a7c1508351031217e41808859196e2e120c4c24f05420a7c0468b5b03720622132c28107fe10ec1328bc314b62d6c5c481a71bee2de2132c5fd0bf220ac4168263893e36a2112c5c10a1a02342a384eb0a5a170c24f8da91ac60c5470d85bc827708941ac836d0b8617042a3850d0a0e142c071818701b6015c1408263104e357409d42638b8617042a3850d0a0e142c071818701b6015c14682530b6a16bc115824f06a2098c2fc88571aba1ed2131c50b0a1a2ddc5a28a54844b170c2e085470a1a141c28580e3030e036c02b82c104a602bc2ce82251bae35743e8849b0502209c2da85af0456214c42b8c9f0bf212cc4028a251782368c0f486f30c660572112c5c30b82151c28685070a16038c0c380db00ae0234140813b0b5e08ac64f824f053e0a8414687b50f1e17e410f8189996e2e2a09dc28d0f31015e04688391aba347c3d08057050a20742da883d08a2295c0318043008a386a06dc13b0b861704283850b0a8e14340718a3f13fe061c2ce882f01b6211c0c48a510bf2212c5c6884d1e3627fc22587a51bae1f3c16f81890bf2213425f83f309260b0412980af080a2e9c1128845093e1372112c14d0aae0e8c1d687fd02ba327c31882250ca619742148264831337745d5413b8b82170c2a3850b0a0e27fc296813b169229aa09dcb9306b20db452040db8a16061c68f85c10a1a094c06d8d5d07fe170c283854713fe02bc11b84f502762e445a08bab0bf206241ac836d172e117c5244189803a0b043e78327109a19e42d789a50c2a2084319818905be199c10f83028277142c0c38d1f0b82143412980db1aba170c283854713fe02bc2968a0104c6175c2fc8b49171a116c3d287cf0b5e20840788aa70276311459742638582094c05785d90f9e098c73c8bfb1349098e13188210b6a21222ecc35906da2e64525845f808e018a131c26308b616bc41084510f31116e42684510f69098e21384eb0b3a178417184b30b7a368c11586f9193e093c30e8351060a2e6410f83590ff9061e2e185c10a16038c0c3880b08b6176422f82628bb31084057859d051a0a043c98809019e16d42d787c7102e206c2fc84b31b46)) (q (ReplayFast.packedGroup 6 0x6dc0e589688033004c1ee83bf03920acc150808b0a1a19b444280231aaa3a2c00c81ed03ee20fc4ec88550265006604581c90cda22146aa81db136a143400983dd077e0dac2b1891713aa22cc28083a7003219cc36485d50ba6332c41489d881170724045892882670f4446d408b80260f741df81330322022c22d88908117022c0f685d50a9a27d20f6c01307ba0efc22d408b80260f741df808b1386144c2b18675130606c44b5408b86d6147400984fb0a861af46178367008e008c1ee83bf011607bc28985630cea2192045c2a108de230404583d111c50646099801307ba0efc2ea82b30ba60aa44f685130ac619d427a413382660644499892503da011c33a8517185a14f4677835283db24e400983a709ee0f741df85d50ba614d4279851703da25ec237847d083619144b741ed8a4206d41b5867706d60c844d1840511550646099801306d617542e9888f112a220429a84f30a2e22640c88abb0d7a30bc2e0888a8323223c2908875040a3762099c01306d604cc44788810a3a064443c81ed10ba229c1b341ed80260f741df865307a221820c8c133043a3762099c01307ba0efc1b582a108de008c02381ed09ee04cc0c88189055a022c41288b90a2e211c46142ad843a15a415982a9042d064610e80470ad20acc15082a908de064410b808b80d6022c02f800f017e0c320c8c21d0aa60acc15081f7115e0eac0f38800826707b428e84f7008e008c2a5836b109e139c28b8133137a272447086bd0d82313c02f812706a6109c2c2845c82670dac00983dd077e213c28b881903da1474156836b002621b442383a709ee008c1ee83bf055e1b1c6178ccb06ce076c4618191026623540474847908e1702436c013074e147427b836b13d621b419088a7985e0ab2436c51d09ee152c1b588e10b0a1af240cc46f08fa260c4ca83a710322622427c1ed004615a41548675032a20940f58c12904b008c0ca81db09ee004c1b58825115e0eac422c8e10d7e332a412c023032a076c28e84f700260dac1d38ccb0d8e0ab635e8aba83db008c009854b06d6270428083a703da26344128195122e076c15688bc904b145c4f8801313820e9c1ee83bf08de11f440c89e283db270400983dd077e11bc23e89e303da145c4f8881988361916202884e83db0dac00983dd077e211410e8569055219d460988fa80270724495801303da191440c89d28c8b143433688850712334c45089d883db004c0e481ed13a6072441285ed0497267429881b312d907b633689330027004c49581ed0495138e02184e28497072412589d9133a071c0da886c8497092c322889484970dfc673893883db07b4125486d930e08144b6424b8392072c4ce41ed802619140e589ac802724ac2a0886d04963764495886d049614740f688a7115230bc00981cb115726644d189af04f2351447a4013925607b4436851d0496229c4548c2f0396266400989a29153147427b836b19f1229e0f684f706d633e444081ed09ee0dac237847d185e006442e81eb122e145c4458899080a106c453424b83da13dc0e4836b08de11f43fe89b5130e273c47086bd185e006413c88b311f207ac6a28ca70496276c20288a78642155c4024847985e211a450c0230ad20acc154845710e731fc10d486d92560c943fe821d0dbb15046ec4325839224a20f6c1c9064a27540f689870dba274c421c1c713391b760f689870a2617542e986dd110a06bc4b6853109e51b7615982a907121b746698212864b19b419289ed0a2607b433a898d12e606bc40cc7fd111d0c9619281ed10561ff61bf8a1e864b07ec33a8513188e0dfc42141fb923a06c448c41c9839207ec49542ad93ae00620e4c5d50ba21ff4456832510320e9c1d481c913da07bc45e41c98ffa0ab4192881907520722156c32510320e9c1d481fb077e158c4608653055920660fd83bf06820dac40c48698baa0acc15485d10ae214dc10841c983920f3c46781c711a507260fd8341041e2194014886d12ca0724434887490db00a40fd8341036e06c443c8869808237ea432c8a90362229a42ac041004611bc0458be91d991ff61e681fb064a0efc1b585d50ba6116c4fa83a710aa27bc28687fd1089215619283cd03f60efc22d89f5074e0d041b5854110330e2c422432583f626e419288191382143441fc5d50ba620a629584f28ac717542898562903307ec4dc83cd079e271c46b820f12d606d44cc4325879a271a099c1eb0265006600c832488b7175475b4375879a27d2156c3cf11c507ee414881906820dac0fd838f06ea2704447803508b6351471688ff055a04d420381470c22269c4f981b3188a25ca1bac51f03f620a41b58375110206dc0e4896b130608140f689c71386238435d867b04da0d144e58c45121d0dd641f851f103220a41a081fb071e0dd2421c8910392263a1bacdd910fa07b4415884306ea26ba421c36b090211bc28b8d45122e38b447a83c5108622aa41fc51f103220a41a081fb071e0dac240846f039606d40e38dd9110221d441f81ed10aa145c6a289171c5a21941e2885d1087101c1d6884290ab220444c840510a221a462285ca83f720641b5802308b6145c6a281951266215427d81fb11ea06d40e388ef11e207b410281eb1202241445088e10032306a42ac819126626640da81c712d6260c10289c707b2) (q (ReplayFast.packedGroup 6 0x1a3655581a903862df233cc2030cf119f60c286de8cf338bc6ba45018c2e17720c4c501031119de009895712a210144b0430186022b82336c0e502d1194e76c8dbc874f0ea41d38a668c9b2f141f542c98592079c0ad435d84420d72322c2c118d9190e7768bd3136d109624682c108490dbe1b780908c230bc43008dac8b830fcc40d45858bfa35ba2b1c31b060d15361ef84d28a7b0bf410c452d8946108a293c0131a35149617a81031a6514862cc88fc8a3b061410f8b34881f39ec346840e8a2f30543768291123d13ee1678d9e89f30bf46f044f584560bdc435445f858e2fe4348445b97f60562228c2c11b01111611582eb04e110be25583df18e110b60c28ab8830f280c0c344098d520efe5ea869087730bdc70043778c0e17221bac4ad08a10dbe2e1893486d7088460f43678b36173a1afc2ef1a910d761768c8286b7128426e434f8b7e0242192c2f91bc10c86234830c862b181c58942ad8986121200ec01d062909ce1ac8a0884db2bac57a835b141d092e25782e51c2107ee1e68b1e83df303424c41ed845622220d8c6a9095613420c9c2e3060d06462c180af13cd04ce0398cc713bd00d601a8b0d16020d7c57a40d581aa2a5c2178afc81ab10b42158a9c80cb019453d840515010196204840715d900fe1e78a74806b00d4581836115e500d61b8835d15ed00661c3850b19a5004e00c892b006a004c68c80d50772166469f403580ca00fc01a80131a32035445b81db0a320dac2ea85d30b3234fc1cf882b039606d427b88751912211444a406580263464237847d070a190c032403f802600fc69e8383126500fe0098d190b32035201ac133002603546a285d706d623d40c8887d006a04d44d3866d0a5a14c41c1824b136200fc69e83ff0c21064609980130bae146c018836b070a019450f80611a7a049c4ce804307fe343448640358026346406a8035133a0ddc2cc8d3c806b03546a2801311ea21f409981350a320dac2ea85d3006a06444d8826d0c221a041ff86c31a7e06dc1dc89691056322447089ac8323004c0d885d68267004c68c80d50b32004c4d18d3d070a0e0c44581cb13c5035600985d701aa34f41c283830266269c4478191109104ce00980d51a7a0e0c1c285d7026621f40da8875032314ec2e541338026175c06a8d3d0706072c0d885ca81ab004c2eb8d19046e0dac1ff80d5070a0e0c1bb819110fa269c4d189af133a13e401a8133036226c20c8c01301aa0e0c1c285d7032214ec49981cb03f5064600980d5070607b206ac0131a320a84157825101aa175c0328193032207bc63080650396004c2eb853b03f706d443a41ef85420abc12880d500ca064443e8c61036314ec0db89688327004c68c82a1055e094406a819300ca0ffc2eb851b06d619b4295852d036221f44ce89a9134626b44d8854b04da19f44d784ff0ae61ad20d8c2af055214b42988273036211dc23e843d10ea2274442888b04ba10ac40f41b18a6214b412581b3006a25bc4be81390c2106464d3888f10963182045c6bf11c1006604581910026175c00c853b0362149c0fd40198032022c2a081ed002507261668bfd13bd06c64ba81b51351006600985190362022c1ee8d3f0cf217542e98c890032264c0e389ac8033004c28c8019088a022c1ee8d3f0cf20f3442189868363004c1ee8d3f0cf207ec04541338ae61494369858c81170064009808b070e24ca045c0190f660f7400985d71a3200c41b582a9055e34f4406808b13a62674296853113ba09cc4b6825d1041022e40b80d500c6010443483208033006400985d70a32022c09982ad110904ce0458019002604cc3d28987038a2672099c6dd011700640c880130a32149c4ea89a90cda19d432689ec803306441ee80130bae0d0400c880d0a4e0dd429583908033004c2eb80190a62376200cc0130bae022c099898d0a560062099c0130bae022c0e481b10a5604ca0d8c1af03610726447852b03dd06c61e6897881171504045836f10e9064600985d70a3206440e48325055a06c444242ad85660aa433a845e836307240c882ad064a223c43c834f036221d21a7c191064a004c28c85d50ba632240f74325802622dc2a982b3054207240fb834f064a21a21a7c013116e154c15982a1039207dc1a78321064b004c68c8031055e11f4192434f86ce0d3c4ec436780260dec50f434f8392154c00988b705660a840fb801311420dec68c8031055e11f41e888db064b01040358c9300be317431489b301590ab600981910bae3464336852b055a0e1c69e806501aa205a190c3cf101507260c883dd0026175c40681c9070e19b429582ad910a07be1e68894839307240098d1907ba19e469f880d00620a8415783911d8a342c4908933036a24620f6cc611a31072600983dd0cf234fc68c85190baa120415a847708de1b8c630419180aa0f7400985d7032207b43d281ef072207220f7c52b0a6207bc15681af079a261a156c3cd12d907be4c981af12f107b600983dd101a06442eb85190a8a01543c98390832301541ee854103220726009880d1bb106462a0801303220a7c045419188ee004c28c846f0baa120415a805507ba15041c886e30aa634641e18c611a7d022e02a8dd880330f344c9401380260f7400c8055064a19b41a7808a826706bc4b9408b864a19b400c86a30032) (ReplayFast.packedGroup 6 0x22b40d48a12915f316457e48ad80823412454c35916211aee5418135162119ee0e58a12853f2b940e08abd1bf22c6c1aa8205163e09e41c2829f116e23845848a6903b61af41d586c7112109e6588835515de22a457e851f11562b341028b1f15ca070455e8df91636238435e86bb185e19ec13c83451506138c54e48a986fe2c244548acd115706d457248a9840a2c7c10183d114e9229e2718345153922862d4823304e9227602b8e7c9133001c00181209097212c158488b8986222a096c2bf0cca199c5e8863309aa04b40ac46438576190a1b6c01306d922561678e22912313dc665488f84fe3262445c10b1d5d22160098d3a9103004c697487f80263472271c02109c516e626285b890fb0bac62f450d8026348a04ec5ff01390d8e286836290f3156c4934875859a3a3a299c53b0a6521ce67e88c890e30bcc47940b1803602c2436c2c517d90cde1798e5480570cdc015486b85ae28a2434c5f91489175e2eb8d468b0308cc2c0486598921992431c0cf130908661788601043121866ae88b70a41158e2b184d090bb0bec15b485585c2252c484484f8bee220a425c6330d521852423c44d10cd20962c18846881f0fcc207481f9c3a2c920f2c82514ce207c53081e514c5144628882911d4921262578c728b0b12342c24847815e3c22023c455008d21162468bea84772a1c548823b150909ce11f8b1884db09cc136483f957e2b9c11c883e8a7b17fc29e48438b42206a41fc23b13cd1b9625a80ef099d10ce21986e5169920ee0858670906f0b14715482b89863ad2414c3e509bd209640f8ab903c62b4a40fc1e903ce2ab240dc2271d61206613d8ec6902f01ec040800e902b26ec60448118a5e336a407c3e10ed920362648d430f511cde10b87370421202e1ef8728901327440b847f3892619223e2c2f90d591ece146830a8f4b03bc2278a168f3f122c17085fd0aae17ba3cbcee10d5113b617c84ec882317fc2084795889e1342193c2d30942356c193830c8ceb2f6470c889a8c7712a40234617891a134a2dcc3fb021e11022dbc5b90b6e13ca30ac44f10cd0f261e483cd0c921bcc2f14327864e0ed446245ef8582366418445d3895a12242fb86170d21164e2fd86c8890717ec2414579868610da2b3c4bf0c060bc42f7445b857e116c0c9451b8c662f54747441f883e159c20d43bf877e18f2288c2bb05120c1c1df86668a032f4426a44ed89821ab45ed817c899f0b847228170892b18cc5ea89a517e6176a241c2e310bd10462508dba881f125405d840e876f017402d800e876b01ac0138bda87632f6414c8166869713b411584ef09ce23ca05ec253116e399a04ec5af10fd018e2bc84110b35011e24484d0806b12bc31d84ce803334f468c801917c200d41a58af50032282c0238c5707622bcc1b98704808f04e456c40358032174c24180131be6284200ccc57072e0e641d883b5076e11ec69e83ff1a3208dc01885190032011c031800f1472049c04e8b2d164e33641a6859314ca2be401a8af714fa13cc00a851b017a2aea023c0450a02011c56281b515ed006662b847b1a7a128c0188d190a2218841d88af3008229c41e8801915f5174e5058af703962b621a5cc57072e346428c852f09e60fe41a545118f2a018a280c04715b10db60168d1c86c7008c0cb427386c609cc505436386da0d8c5744305891a12b428042af87e6070e2498dea837b0c140e186150f2e0abc2a085d50ba606f42e5853b188a3c4c27987a50a22147c33a879f121a26b44d48345196a238233ac5d1181d06f62ea85d30a2a19d464481bd0f4b004c3d9899c837b004c3cf894d135a06f44c0820307b2234a3cfc0130382071c4af894904060f644654305860a0aba0e1c2af03860c1600989570382268a0e1c615055e1e943cf892509fa07044ce851f038621f42a1851f0d7a1aec617867b04f20d1447a830512191e9662387968c2b0abc3cb87a5188e18523d2c7a506c2004c62387b3838225523d2c0130382255a3cbc809055d19de13d8e788567009403042af928624cc2e282af0f3e1ecc49042af9266250c3cb85c50b861e94157802500320acc1548872855f0abc49989430f2e170c2e287a500260a84127846f08fa106c40a86770f8a1fcc20289af034e25ea3f9c9a3034e25ba3e2c999034e25aa3d2c013055e0a8412782b3090211dc154846f08fa14c47348df712b615240fc82750a160c1420d83c50f4a312c3fa89c311821f144f2840513ed1f163f987c500ea203a3fac7f50aae20423cbc9331286004c150846f055e11f4405887d10e2222c2e2824f113208ec40685310a92142c20d879711012036009887110fa069c43a480b802624540df892090030a0c4bb47b3847624ea3d2c0130f4a25344b0823d11d91e96483823b047e23d22b8c5311bed067e0cf85708f3f004c48a46438512190a126c2f3039e08ac5f8815502ae0044126800f1dce3a323cdc0570a9104a654a8a07025229e23c9c79b106e20ec225879e8dc70a1c10f830a8dbf087462446dd87ae340a1e9c22b1a210a5625983f30912133435386ef0d1e17942f18435052a0f4a322c2e3095a123432246d399f61aa2364c2bb05120c1a0c9c2bf03251b061758d328d7f17dc6d346b58d6a2cdc59f81c514411ad635a8a4703762e0a35acee9037228f2351c2e910c5))))) (q (q (q (ReplayFast.packedGroup 6 0x9e60de848484d717fc6e9426785b218dc03d830d010213b2132c58b0819095e1f48c94848b16746c941ad84563732099c32b035a160c4c58f170aa604cc63b4201858226da0fdc49f188507a62628d8283c70b3c64541c3937606020ddcba514ba06cc5be41af91a2382440d41ad8946279c5f180af0dd6380c378418988aa1a440e186eb08ca1a1c023415b8582248c6b741398982393c0be4135852607840ef89c502b503e607c8a4303522cea07cc1a70366287206fc00f01be039403d8ed0816300b4745407985b2059a03bc2271b4901661518c0280a716b449a404b8576215201fc68d15562ccc0db8b5c807b17f4212403b891a35dc348403397a21bbc7358d9b111900c66168338805f062c4cb401d84d6099c15b401b83aa003a000c09f006e000200cc32102f9005e00b8b15003a006c00c8017162a00bc56681b704f2284a017c01b002e2c54572829f0cf5006e00b8b1500360dc4509401b802e2c5400d80531579006e00d84571599007601f8ad48037005c4558b14802f005c566801b157a069c572401b962200745098d0700362a0c01884e30885006e01d852b163e00745098d0715fa008c017801b071231fc1b0402f803a284c6838afd005e00645778407002e2b342948d0f153a2b9402180231646140c62884270066018201dc5ed003a284c6838afd005e005c566801915de2b9401984270886089433f8c4f0076138c541403b880e1762019c01d14260e2400c8aef00622a0c203801b08421de200dcae5026e2c2400b8acd003606b456a401b80322bbc203801b003a284c01782851bf20e9c60e84cb0b8a2c92018cae5002e2b3400e8a131a0e2bf42948d5506c60b54017801915de24fc6a28b23080a214454e860d119a33c448d402f803a284c00c8aef06aa2c441ac8cd715f9007657281bb002f007400b8a130a6200bc1018a7515ca06fc55e85ed06fa00c457e402f95aa005c50981c515c9007600b8ae514260acc0178a8300322bbc00b8a1316120da457281bf157a007400d8203050a29d4534803300d20ea402c861f0c4602c403b401d802e284c01786ba802f0064577802f1506006c298893d0a1a2af401d8a69007a29d4034801d16120ea40258ad5040a2c7c00b807903d22c6c4ad83810e11005e1d485050c4e189436586730876005c58d835512b5012e53a8a691612006457783a903c61fec3128673002e0d94588401d80322bbc1c486b716360eb40f4801915de09942848ae5164608e4205801c807b00ec534801915de01142988203041e2b5458f803d16120e2412b86b715fa2c6c4548188807b0f3407c403b80322bbc49e850d157a141402285311bee0bcc12c802f1506007c02a803b0406083c10586fb1a122f9402f8afd06aa03f45888a9d007a012a02ac38919e900ee53a8045161200ec02a80f98d2e2bf202aca9d006e0064577893d0a1a2af428285311bee09640178a8306820d5c588804b81aa03e201dc01f127a143455e85311bee01145728d5115fa06e456a8031840a04d2017c02f14262b9449e893f037e071455e8ad5005a34847458201048a2fba017c93d0a1a2af45728b4507120e045848afd079e29d410181b915a900660178b150032284c4568372805f06bc0178afd00762af401886810d8613f41aa851f0a8500c600c8a13035e2c441aa802f15fa147c4538030807700c401d8d45164500ee0d78355005e2bf428f8b1100762a741a286810d86338201dc019142606bc1c28b09005e2bf449e804311562b342eb853703f500be00c8a130c420dec01d401980620dc458a804b157a2b9449e802f00322a7444081ba803300c41b88b151622012c55e8ae50272015449e80eb029206cc566836d00320ace0e28ad4837706cc566404b86e22c540258afd1a720aca025c371162a06ec0d48ad5159a080c2988a750d72012a1b8c1cb15c90d861ec8a74835f150401dc0310d66172a018cae500622c5433d803b157a00c458a805383822b9201dcb1100622c5401d836106e22bf43fe8b0880772c4401d8afd0ffa0dec1c1403b80a62b546fc8b1b0a32245c53481af004a06540ed8031162a00ec5848ae50a3e13dc2a186bd0d8e332c1e78b1f14ea083c0da8acc8707014c56a8df9004a14640cb89171a7a315c25183c30b323b8a01dc031162a147c28c805315aa245c534802515060e1463f806114ea010c01d8a9c835f0e7c1d58c57070a2c22029c031162a00fe0e38ae48063014c56a803115fa18845098d39035d00c60188a75007e14bc584403f806200fa029c03114ea142c0298a130c420e1c669888486e729d43108afd0a160e1c1b940538062014c53a850b0e0a0e0c6698cc3110b2c7c384c3d915f91c1653a8b09079e22ba029c03114ea014c54e805115fa012c297c50b07060dce669813587b22c7a029ca83162204d4018805501d6050c00c8abd00a60ace0d48acc80a729d429880530d722bf4025c3cf161100660018b110032110c06a870880330a146db83410a5e0de469686b91a7a00646314031806201040258a1306e62b32018c93d05662af44428acd0062284c1b9c1b315c906be0d78acc806300c41c38c7e856722cc566820315aa0acc58483830376284c0128c7e85672c4454188b3159a22d41b982b314250dce02a8373026a052c38248b586f2083c0fd8afc9167) (ReplayFast.packedGroup 6 0x23641e5864b08021d1c13d875483a71cac348872082f712b4246875f084a06020bbc06d02ee05ec68986ad0d9603ac1b4872e82f70334635848d0b3a0ea41ba81d30de61be45ea861d164e033416c85851d722e042c18553043a2a8c0fb807b0d260edc0a3417780da12340a88d69178a05dc2ce8d130d5a1b2c075859280f3169c036c2d900f2129444b8e4102f61d9c386874d05820a240368eef0e62325c18682e101be20241a480eb01da333c3ad417b80f2390444b84a5178a0b642378c97061a037c1a4817b088603ac08c848d0b2612b41b486fd0e521c8c228831b0a99164e392875f0e9e0f7c125417b9c8216742da817a88df01b403c417b895a12340bb82e306ea1bdc37c86870c3a134c40684510b261cfa0bbc4ad0ebe1d3c173885b0a9901e6246831516ca029403c8a3102ee16741b480eb054a167417184c902f50da62648e6b0c7a2f542c2858306ed05de0a782e3095a0b0446c888d195e1bcc37b86f917aa1a1c30e858509a60c1c1e581310c92100438340a58e1a11543bd40799bce029418a8b6505c6132403c817702f7181c160817b0cce2f54743858482f70c1c14682870dfd05de18a8b6505c612b4262848d05b216742f286f30df22f5430e8eb91702154c10e817b17b2020468b4079814a0b640a884c906d216e437d808102ee01e423781cf056e181c2bd85c886d3029418a8b6505c612b424682d90b3a179437986f917aa187475c8b810aa608741b48081021e05840fa802d01c90da62628c78814b0c545b28bc509920da438480a486d30da470b89ba8e130b8c256859d0bca1c1637c86278c3a0b8c160830708db0a3438542a588861b2c1a4862700f106063b086910e8102960c080a5054a196c70b8de8814b060404082d9014a11b40b441818b72131416c81810886376c36582a50692205c0b4807113990c5626483148df7110c365804d0de3205c03c46cd90be120c173874e86770cec46e46ad85b2033459386ac8d9711ac694433b867630aa0c4c46b00f102de386877b0e9a02dc386877b03121d3235dc55d0ab613ca337c6bb001d14ae7458d19071d0cf629581ba80570b6419e802a8903004c705446d86d202042368481031611ac08b84c505b2073c0fc803119c6086a240c1151bd2324403840a587f20da408a8081022e0b640a880d7139a3244038848107360adc052866f0752015c30385ce8cdf19bc2e586c70f45020603d80808cdb11ac1fd866c8d8f15142a384f283870be40e146c3816e0622360cded10f11af61fa8e2707520ccc78a46bb99221b5a040c0811bd11ae634888388d6f01ec3494677857619da349c1090d251ab640b81688d3f0b1c6c6469d85b211ac1fd8079061a02040724697898a0be45ec817d021e26ea0adc27b0b16056a349c0ff001d1a362fb87f08d030f7c3ba467f81fe02fc0a2467b9c2e03345938db900f6003c08481448ce717dc3c146638bee1ed20f4c2d9094a01e40f4830c8cb701ec038846d00f1189e03d886a8c4b17f4311c5f70ecd18860a48145004231fa30fc00b00060392309c4551005183e3d8845510a5176622b82108b4b169449845d7982208d22dbc2c11d0a26da2d3c2f9039e0b6429c801906b226ec3148e2117b1006607d80bf0031168e16786e684f3127c26c83e504f10c0e2e483030b9d150e2a98cea8a830d6423980bf156914e616c8ece8a6f301c34844e58c2613921b1c4a718463aec1b18aa4839b184c0e64531891a1e5c269452f8c662f32045c08b112114ae0e58a368a3f168c34e865e84cf12841334519816a3c1228bc49f07ca3642286c38b0a7224da282cd410c1e1a92013c2d7004d140e24d88d089fb26ec73144f782aa2fc409044ed8bfa20f2271cc230d3e325c03e8e4f06b1132e141894e86d7021c1b5448b84561e4213ec18504fa2d0a09cc59d0d82328443e406b85f23bfc3e240278942356c186802705ea04e403586ac875f198c1d7407580ea299a232cd9718e5115e05384568877123421d4457809e048221dcda7084b1a4c2a6428b851606145a1426185d2053c5e886ef04c2196a1e6c2cf045622241e6440d893618c437082c913bd102e245854c880f12ec17482bb0612199437785e717a2314c1e8803c87b3088464743cf853234421e6c63d0de62234735859d01d61b021e1c6051ab10d4e29c835286e716dc1b943b181d620aa1d6c5b50d810eae2cc8e5286a70d4c61b804d0d990ea62d885a709e50e9e15f80f7096a20221c4c10510550dc617784c506e20d7a154c107070507a60af80d905520ed444d804d03d10e1e2628de903010e1651984d2870701f4041800e86fb17f4160848d0a2e16121bdc3b71b96003a159c27b02b501be15984d280db131448983f5094a05440378bd7061a10740b1859505320a84198806302fa01b46f4406f898a0fd406380d9055201bc6f4800f069207a2154c4c507ea12940a8817b17b20ec46f482a919b90ace15985e686e737a47604371876a05f21b6c0cd02890da61fd810f018a30021b2c2d902c10d8606781651d760d821b1c0bf00fa18a41ac43619ba20a6c03e8c350c52003c14c8d3102f10d6617c89bb02f10d5e1118c48868b12342fe84d0868330f466643398bf60c1a190cdbd05670f44629429f97aa18cc4d2882517c50a4e25e8cb2850b30ec00783350839)) (q (ReplayFast.packedGroup 6 0xd2457f8529044a1a0c323819b05022b9a045c355073e076c59088790d8e022c58b40e585aa2fd2042c00107f200ac0e782d5098a0be434b8de117b203940c4818b010a07e40f88b1302e6156c35d820904061b1c1a3853e812b056c015c4710ba2000417d8155098600ac1fc899b0b5a24c404a822b193d02562cb8017099206444c885cb022a02541f6850b0a0e11ac4814191831a005c0e782d5012a15740fc8bc9010a0824037811b0db231aa04ac4ab031a3bec26483eb0162134c35486b10c662f5430e8095039e0b540fc8bc900e608741028d2506162b1c12e8712831313244078ea6830308ac444871a82e716742d680a50e0a0dd20adc4c907d602c4585411b87ea10f40288cb281cb13140a9859907ea394c66c84a31e2a1a840de84130d820392082cb2706f502e617182df0fc502562a98eb880031d940158efb020a06043a5811b0312000435486b10c66187415886771d0a16dc0c986fd0e46222c3984001895613442a682bb07fe0d5421381170e520b8441b845d0d2a056c17084ab0cca199c5e8863309aa05cc26b8095017200020c4c02b0e35046e0c4874b020a06041fa802b1df637bc0c886a90d6218cc30e82b10cee046a0c8c4ab0a9a045c3b941898e9612ac082818107ea00ac77d8def0e260acc33b85830cd2394c343854d0e2d0606015874b0e363a8c3bc41179ca6064472f41058056132477d81050eba1d0438a83e10956134c35486331cf61d8463380af17aa0b1443685db0a36160c251842107ce315c5594105901e00ac0828efb095e134c3538bd109aa1ac430e86a90c66045c0bdc2bb02b70a1c4db411781d61c4415f84d7136e02bc09581450dfd0416015874b022e3bec25584d30d521ac4319861d09ae0ac433b80af020a1bf43d58722820b19dc3198e7b020a0fd46f7811b8e020e2474281930eb504160368755020a056c66741179df61c4438784ab09a61ac430e86771df90456220843d02123392072c3991bd23b042d886bc81bf3a1435440d78d521ac430e85b6816f1dec38e8ea30e9901be337807f001d01b615387190e0e02cc3a3402b85b200ac036806f094a225c067816900f61a4c41540b187be1dca053c5d1039e2172051c2d9001e205c065816880df01b4015806f021620ec0ce818880df01b433d806d005616b426185d105b205440378d13031203fc40b8bc50a723244349865b05f631942b682470412157c5ff406f978a01b401584f900dd02062cd85ca80df07a4519848d00de12bc26986a90d622f5430e8181040201e63ac827b0e9501b601580df00da00ac26185ad02f60a92036c02b0102029c2648bc507d60a9403c80d700da046c1a48043071a0e442a3833e80f3028c26182d902a21a6430f80e5023600846b68c7500f208cc05840a78992074c235808105b205845e283eb106a00ac2d680eb0986054421e8051102e324c05381110b2602dc51882c1095e0b84404810f85021d6205bca7316262c0405883d1161d02c62e885eb18f9020601585ad022a020408782fd0986174416c81510992095415280b70c9a02c434c8379022e2fba058cbc501610a962a881e884ab02041b2424789d608d463e41e989922f141f78a331601037e41585ad09860fd421e8051094a390444b82d903a6031c06f41d385b20c320c4c5ad09861b2c22083fb0de105ee22082a50d3902c62d685b9126a0bf42e8817b0a8e0e0403c84f107f2157c05888e882f70e4c0108c9101ca0adc08bc2470b9502de0408189087901e61c98547126101b617b85bb05b2054470b82551a66074408c8111001d013611a84ef034500ae5e2806d005601343b387750ede1d3416083e300f20fd444b833b0e1a116414484610d6218744db8e790e6237bc3ad40798e9a1dec05b84530b4e3bbc01d404d805601b45e2848d05b20c6c0268079094a225c19d8c97061a037c44b833b094a0fd4160811702f616d408c8443188e19c20bdc17b03a61d4422c870083a712b440081d3101a134a0bdc72708b21bf208bc87709061aa42ce8bd51ade160c20d8ab10b9501e6246811700f205de779815b988e20ea03cc15b02f601e40bb82c1095a321c0e984d307c61dac348874283a70b8c35386b110f6187419c417b85820b8c25688770ac605ec1b441178aa221dc35386a90d622f5430e8b81063e1b7c0e9404d83d2131418d802b00da0b6416083770b6a33a45ef8def022e333c2dc855108d601343228305102e08742a9866d03ea00b40b44377891a00ac18d806d063e04143108de2863f0b0417184ad0aa221dc2b183690d62187418f43698eaa174c39f431f88a209ec37f431b895a00ac0368bc5091a13243ae87410ebe0b1c1f184d30d522f540c085db0b0630ac381845907ce2c02015c02b0f0505ee43d86a682ef1d54229875080f31dc4229876880df1c9c229872a805701b4720802b0cf612342a888770c4e1ac2015c4c9178a01b4720802b0ebe1d743b0831f07c60f9c3038bac80db0b64036816500da2f14246806f0eea1dec2d38eef00f20da43a640798cf601b2037cbc500f205dc246817b06360b8c25684c907960ddc2c18d6f0dc21bac5e886ef0d0e01ba1e5c729084a074a1b4c4250d21056e395872302b61c8218dc59d0b6a1b3425683750dee1a1c26986f90c3a1bcc5ea82e30582161418381d3029e) (q (ReplayFast.packedGroup 6 0x86a0e5c12f04460b3c2a485431132251c0e5852f01320144196452f8aca14ba0e5c4c907da203c5818adb03962832196c54d065a0e3a2a6c2f9059e2684155822f08ae086c6ab85ca8a93165c2a18899032a32a22a1c22306be14fe1018a10825f1324647860682573b346fa4129825214fc095812e8a7f2a6c0e589fc8037006c72441d7882e075c10a436789a60d9c35445358c661b6c38d41d1844207440df8d5502b514be4cb8e708a530aac1178931042514964078b00872f0b3c1884333855617620e9c3f502a6128c0e983970665146e49889348a2b083c69b8962870f0e641c341d784223044607853503ad13ae0ea86d687c313ac27385bc857f2b7c12941fd859e17440fe41598fc20afc3f84035887a04f43e5848d059a056401a80af008e166447b83e1105d144e2fe87a086cf18cc1b34511827a1e9a0d8c4a3055a06c2074c2cd01d110f62fe87e4868f130c2d683ab07ea046c21e87a318c107f627a8e91077207f423c801c868b0a041a3420585820b5424682050689087e160848d088e087c5f3450b87ae1972283c4310db914060f686a889e3220c2d086f50c320a5211ac57f0469036e3e5883d01b620e224cc6db13be01cc2a141a5944e06944a28ecc892b1c6c443877886cf0d9c3d44435888e20e2182c88310390a56247814d07e6111c14a83050869120e1f0844d09990dc61b284a7154a0dc40b344819072106c41e40bd97aa18cc16686db134a177403980af0aa602f21b9c44f088e1eb2199c33506660dca23fc6a908fb1164268446f85aa10e2231c4990f1904360868b2c88c312ac015445d8b3211461fb80c919b111163e188830f7910ee16a815305ea08ac2928c9f194a239221cc5991d8a35fc2e785c9045e39da102c6a9040a31b2212c77b11061d521bcc4a905be0b042fe848d05060de220dc4a305590a16251828483bf0ba425d814f0bce194c37981df0c11106607e8e9c87170b1c2c5849307160fcc224868a8717162c4d540ad853602b2118c2310186363a078c4b304ba1684078838a88270aac117873688172194183440585c619aa200c28708bd0bde17b85f286030c0456943ff87de052a1fdc22b1b290fbe06080d1001d0f9e20a85af1d0217221edc68907b50f8e2fa8d6287bf062c007434187ea1274260817f0f8a025c34b8c3d1a6a0d021e5c4b11b9d0f262608d6687833aac10043ad859a12521d4c29d03aa25721d3c5a110310e8e48487b0873709ec1a3439385b219d21c8c15105b2029a149c0eb05250c4e1c888d083fb16bc0fe8312857f113c25682e70b420afc231885e857f220c07882be872302cc4bf438b984a2fda09ec36509921df41f580b10279070e2548794827b113c58040d9815e0364063813d01d6070a1c4c4af08750c4e30083128703075409b4379889e158a1bbce6f00360922128c2ab053a09421a4c73509321c5215fc5a108710ad61b2877c849b0ba43d2413585c6063c1608c8704c204d44ef418f8cca103472341119ad20ad4126408b8b6a0bcc0a882d7063208ac1fc8d2b011632fc2798111066e390c0c7800f049e0754124412d857e123c25782e1025a13442b18349142d0dd615e84ca86d30af415d873283c7078c105844486cf1e3c24c878686cb02c426483eb000213a46bd8b04826f0bcc64541318b6a34aa096c2bf026e04b44db86310262140209bc4d7057e04b409b89b686bb369c39d43559b4e1f621a8cda70f1d0d2e255840a869304ac36942798bea09e21a3c2e5074d0cf62fe8844825b123c096433985121442124c24909010c7e223863a83c70bac0f1425d85ce097205cc2e101710c6e000877c86330bcc1a540638a2a018a182c4b707910ab6166851a854f0b844044295888e0a52152c2cd07450976078884284ab17dc182424d85aa0932123c15110e5081e246820684670f7c4194205843a0812112c3f90b2e13ca0ecc39b03b1081e1608562810b02140e94001980a0002102cbd5040907a60f48a26840b361c29741f9942217b40c341e99d9a06920e9c5d1055906fe5638ecb15b506ee0128021083906a63c384550fa104ee0a58419071d04161c581bb072103e607c813b020a06a40d38a2b080a28d20d4ca23080a286a09dc1bf03662cc45958405165103e609d81d301f206a41e041d396de2da42028b66836b28ec0e981b51c09074e55b81a7159506ee0128ef0836f06ec19e8a4b036e2dc2097c12f13f507465818adb036a2b1a091c12313f6281c09b8a0e83372b7450781b31591064e23f80848323172c27584ef0a9105ce0e7832300c2008c6fe40e98c7a2f443198bd50d4e03a20adcadb141a06cc56341198aee0d9a082c0f9145d039617682d106320d740728c11181e32fc64440e585da073c72483190016175a052c0eb075902560fb851303e1022e0ce81190ce1021623e8ea9056d01fe0e8865a80df17f43b2400180de000431180010bea374a037c5fd000300043b24039859a00e2023c7cb1072221c3d040398de60d4437b402b808e309c44340018056374c00083f9039e02540428039031201bc1d58b1307f20b5458e81f701ca022c03f8569020a3bbc51880a505c21c142f340398056025400083f9031200e4037c55b0aba1b1c1d485cc80730d541fc8943039e109c58e80e501160824103820514ee0554567803900de) (ReplayFast.packedGroup 6 0x4227811f00220874044848d03861ac430e87b30e49004601680130002047c18d844f07b2011c09e82d5002201cc02b808981de2a6202bc48d03861aa431980571a4a0de43db401185f60b540e7801103ee02540f880a711d61aec20985290316092471c81a110fe04a202bcc0b0f71011e00983d90992181c66f84c900260f64303802d00ae011c21380ef023e2a7a02bc02d02b2011e18d80128057053c26886a717a20ba4634885f18a6141c7354013805a004c09e802b0a260ad43d4878b0f421e3c1a881ef043e1b843c387ad17a2224c01ac9090eb100ae00984e9027a0d9401684c90f521e2c3c787b1095e155c40685310cc607f408f875907d603dc5544013802601bc009802b0bea0b5c6d940138e1600ac264802d008e0f1c06280af122602244fc82d702a200d424680910eb20bcc1158cbf066e004c0ea800f033a328c1dc8c5f119a181c4728057036d024626480910f263c2a023c70b011200ac01680350efa113c077848d049a1e940e18f0b051e1a9c35487590d1e2f5444981fd0bb6215c2c187ff027213ea01ac02b01123904045848d0eb23c2c22a8778805700b401585f5014a12bc05e86251ba6144c24685fd09da113c0238599006a043440e4035805a02942fa80bd0a2618946e984ed01de113c1728849198200d2023c0ef029e011c41c863107e62f4434783cb086e0f540b740bd859e36ca052c43d1c6e1a32015c02d014a00ac246878b0f1e1e1c3d082cb05c2063c5e884d501d602f43da84f50f320e8c07584af0b5a20ac00b87ad054a097c4db40bd85c2063c09a80e10f3100ae052802b0112123405e87d50f960b843d240bd891a04b406d883d0b32185405e86a8811300b4397402b814a0374257802b0f821f2c16580890b6a34ac075828d054d00ae24684af084e04b401588390902166472986a908fa20ba06ec02d0f7603741a384610fd504361dc84f5009e114408e40e185e60f4a052c70b005a38dc16780a501c2123408687d710b2113c30a8f0b0d5207b4416410d891a09343be40e18f761fbc30a850102b102960168e3701ba12bc05287d7091a00ac42b85990946394c156847f109902960168e3701ba0ba424680e1014a11640d483ab0f9d02967858a17014a1d62070c48d005a38dc06e84af079a03842cc84a31ca60ab431e86a91092134422c882081c312bc0158827109218f4319849481bb12343dd87f1095a00ac3f585990946394c156847f0fcd024617084af01da132c14184cf057a113c3094089895e04b4170875906ea1f02032c3650a22118c3c2405f89920fb42924013845604dc009824e805b00b42fa805f00ca189474a802d0bea026417c8625012215b42b78491133e083c279805703d1017e016805f00cb00b42fa889480bf3024312402d899200b42cc808900ca04f406e880d01c2026410183eb00be056a070c08900ca04f4406836502a635a417c84c902f22f641f58dff08ee2fbc22b815a81bb054c6b4859901ba026404b80e1112e2d8a070c2d5039e387c36a810c81bb054c6b480e080cb02240a98d69005a166417c80dd0226019422e89ba80cb166417c84c918122f6403284731ca20622089c089005a0be42cc81531ad20374086c2d5039e0be40a980e1012e02644dd8ee5165a004c6b840e1839e05fa06ec4a3066a037461884231132384a064ce750d5102260448365027a20343be84a90336244c0164089805a244c0648223005a0b3c11681ad1376302401684c9035a06cc2cc82cf045a26ec0d282f91c660d6423a8947024202240278eb31c7e0aac19640c9872e00b42cc82f9099206b4064822b021a044c1ac89bb102a003c30381d5042231142e440c9805a06b4251859901c20a740bf89bb07ee032415f40e1805a13240d681b30b320be411683591376205419981230c0e268407085c68367166417c8153098a0eac22881bd13760e1c62d41ad8b321a820d2c2cf05f2054c115811309f60ddc12740d58b2e03520cdc13d091a0d9a06ac0d5126202420c3cc3f19b504ae19f838c805b00b409e870a805f16444b8402d805a00bc0d6812a825f32fc19b402f825e00b4573894305f2054c0c38bef0002066c04b8099040600bc56781a7157d066e17c81791bfe115c50a81b3159d061e016812f112a088a095c12b162504be0168943025e0be40a981cf05aa2fbc0aa817f012e02644dd802f1d5905fe17c8e4d02f104be56b8ae7038e06e40e28b17157e355450a412b86e6183a091c3e113420aac1178d57042d03863ce89a0805b1324016822b022615940708607098e30241dc820f05ed038611582f902a60b3c65f833709f639bc1278c7b0026078c0bc402d805a03542e88cbb098e05fc0708c091c6e0be428a8223034a0dbc6c2856d0246017e095805e8247061c0fc8d210d8e0fe444c40e185f2054c00084f681ab165c2c885bf0a3500b6264812f005a01961108606805b04bc11182cf039617140168cf71ce635540708252805b072c2e185c505f204bc11182cf005a1df403281790406204406a819a80cb22644a38d210a5e013c0c3402d84461a5c1af820303a20cbc0cd8187005a048c032870683a3088c26483ed101e07420e5c2f9025e072c739853f02f20d641018023036914fe1118dff00860d7c76682030369072e17c812f039614fc0bc432d982e)))) (q (q (ReplayFast.packedGroup 6 0x25c76d401b9812000a003ce81069d0016251848507320a12001c159000a00646e88073000635ec3b983af06b9001600180b109920fac2548023091a13a438d84d315b62c143548e850fe9000e00c83610032001426480030eb2040c01f400589920064061800305de09642138023007e040407d8629137607542758bd900e611cc23b80050b1e00a4003801b09920064001803f0202096418785cd003e15140d1881e800f14cc2de400585de0064002848f04b212a40a9802319b23c54057832b101e001c0448310800f0c0c18780068187006417c80c302f2026404b8c3b0289030e011801902520b6c2648259000600a2044c2b91bbe057200fc42709920fb4407834d17762edc2158bbc800f0adc0268e98800b006412c84270992000c01f801f05f2132400c8003007e03ec4dd8bd908e618a4275811d04b2109c0038005021a12342c1869f0de5007e17c810101f618344dd8bd908e63974030400789920064003800305f2047412c8023029203ec31489bb03aa13ac5ec8473000a3754014817f061e09f2002c0231e2a22c419583bb101e2c1a001c0050006034c19a8f071db60fb400f8952800f006412c8023099204a430382db000e00a401fc35901860512014c2f902a603ec31489bb0af60222003c02300320b6c2ca858f05f2128c0a984c9000a001c00180d3066a0a142bd8e2d08e611ec65f82b717b2158410583bd19d60fb4014801f0d8e00fa094c01904b2109c094813902820d6406183f719b1050617c80fb0c1a26ec66c847317b104e600c812902720d6406181428273006409482f904b2040407d862913760754053412981a60cd4210411d80461f1a056c2bb0251006608e80ad09f2006409c877d095202c43b88531100904e608e80ad09f21df400c80b1088e12a401d815a815b02b408e80190ef60c943be87390ee21afc37086ef02721092056c0ad02ae0474192877d088e12b4244813901620384266413997be040c09c8469019605040b1415b80461ccc2178744815b047400ccebb003203ec27e862880330be41ac817d017e006423980ac82af0c940ab877d088e12a4340803b00461fdc217881282b30c943be4157823a055c1b1876682af3aec09c815b0eb60b7c13d8e0f08bd04e65ef81030a8104863008ec8823b1de408e8121114a302401182db05fa27844cd85ad041a064c65541218efa0c7c3548bd50c66008c0ab8e7b0e9504763bc811d02de048473d86330d520c7c3be88a50ec904860ac82f9032a062409081031bca04e42ce877d095a0c7c6148294832b008c45287408243008c090877c8313008c3a0415982b222943b341598046056431986a9063e1df20b7c11d091205bc011815902b618cc33386e30e7905be09180bb050e116a0adc0230e99056673d874c823b122419284ab023a13443548bd50046055e3488710827319e413b412f91062f1c33b412984f61012091c0230e950486254874d09e21cfa08ec4470ef9044e22382ae821b11143df40e18d4e037637780d191061d62045c3cf03d900e618287cc806b02c447b880e8047004c4308022805f12341c24023804600bc39740318d522f541aa87e8805f004c01c8035006200bc3be848d01160336223877881170b8450b80f70eb100d606682d702a208ac179812f1b3d00c601782ff002600e401a848d006100d659380cd05ae27e42538e5902d2088c0454031895e02c426986a917aa0d743b9402f802600e424380cd00621844068877d005e10d401a402f85f6174406682d702a208ac18c8d9f1c8600ba018c0130072008c018877d01ba088c07086a717a2242442080e998921d62070c31f10710376066843f19fa39b400683fb024a0db2018c0310ec9022e15182ab00fa0e0c3498323028d00c600980390116033416b84c917d210fc67e82ed06da11ac2348d4b029600c41558cb1003e086c60780b107d606540df4035895e13443538bd10069036e67684d681ab1fac22387ee80731cec01c80230e5d03461fc85ad133615bc2b68931044a39842e540398072123438d82cb095e1344354863317aa17741648be71dbe02bc77a81e11dee160c353814f0eca0b3c27d888918321d6201cc0230e5e1c6c24680d10ef212bc01c80e9095e053c3c18dbd18a60f5c1e884d30d4e1aa432e863308063b7a068c779088e114c3be876d07f216b44cd89911261031607b82a6818308ac712802d07dd02460248e5a805b055c1c04023805a0be4009802313c20294604809701320fbc1298251012235542e585cf0b5617a46fb822304250246009802301223022053c2231c9102962c880d48123025c04c83fe8047004c011822b020638946f2809707de0512011c0130122029c17c8de10046165c0528d5315ce2afc0e081a7162e15c456740a78182034409f8358814b00b4238409180260be4016814b0292030406881011376088c00d408997b2075464d402384a6008c0ca8d2107c2172a02bc5cb07c20cfa023c3490ebd00b617c80131796122c19482f9059e054c00988a51b6a00b4475848d0f061d643be85a105ce38ec00b83dd101e170c2de853b0a1a22dc0da402d85f22f2c16782ab03aa07fc0bc810107de39940a540138e160046008806f002217d418b80128023004c023831b089e1744008892d17e10046009813d178a00b400983d90636) (q (ReplayFast.packedGroup 6 0x169c0a880070e9a1cc45e28d69091a1d6c07b8681049500c603780030b4e021c018802505c600cc246802d025e1d62016c06f00060b640a3807b112e033c01684a501a6006c051859d012e38ec02d8a328067021c03780e900de021c09782e30576047401d8755043a0a1c2054031804a01bc00185a7010e00c40198724811309ec03b408780de0c6c001405f800e1c32029c0070fad00f60038730806701bc50282d9028e01ec067874f01a6205c04b83b7008a00f401986a6805b01bc4318002804b001c3c1401985b2205c5ff400780de001c0118013005a1744003806f00460bec0aa80130032009418d84a90eb2017c0298bc50eca1c6c1a2872e80bf1a9c5e889090e5d014e03780b10c2d00b605280c280330b5401680c104562a8471283de800f1d2c037805f027a049c0038237004a048c144808705fa32ec60480eb0032123c42580b3056220dc189877d063618d4148845500a6379c16d820d0ca23af43bc81930b06128c20f40878246017c0378087025a1cba043c05f0246001c037808706361eec257809902ad021e03786430f75017e3858087024600644f0806f00060c6c08e848f09521de43ac82df019201bc02f880e810f01bc043831b02b5021e091872f095201bc08e848d0032035c01ac4d3101e017c3bc40198e36001e0448153098e048c0a885d100de1c2c09e82890d861de4003877d07ea316c1cc8120800f048c043808902a61c2c144806f0d861de409e848d098e0aec11b84c9089e070c35486ab17aa18bc2ed85dd0b06154c06c800711ee00d445883ed00322aca043c31b0246050424684a9057601bc09e8289089e070c4c28087040e1aa435880af0522193c5ea861d0482177418581830aa608740fa41418112054c385408982820224397806f0006048c257870b01330aec1448643054e0ec43be40898282048c15d823700de000416c8bc5112e1df409e84a90162123426986a917aa176c2c1815d0f16051c03d8a7f0722022404c415d80de02c424684d30d6218740bd414182820004091815780de000c3bc83390e1505063be806f023a1de2041cbd50d71001e00381410106055c063881482af14b447b847b07da2d620a9c06f0b4e000a091c0250ec900c603780308243054c26185d118b6074c78b8c39015e160c1be40259b1200940378122804b04841788c3302ba08dc01282d3027a129c300815700de0a2c39d402582ba049c0378601043200943be811f10962a7c07787ba82bb3624037815b80061c2a061caa31e0101be03786731c6e1d2c061867282af329c6af8168828f129476940c3818601ba0a0cf171d65030e09080c2804b0bc420a85af004904e60c2873881873624308871b1df61cec161872f04321df425485f502261de409c875916a2089c172890901863c1431e8bd50a6a07842ef8583047a09142e441398bea0f9a061c14f018504a66538d5f02c5046e2c186ce8227162c223840e821b0d4c24840fd81fa2ad207fc343170d03ee41c84471079039616a8ec48193134c062c2c50d523a7c3584077892601da05dc2d306e102ae26083928023049c0084099815608d2033c22101c900ee2fd8406800b0f7426986a90c662f5403340038e76031401d848f0006001425781ef00be134c35487730c662f54251832b00cf12641d6405f87ba04cc05840058eda031401d8003000a008c25781ef091e1d2c3b9805f0efa113404c88470f061aa43008e851745017e251848f055a1aa440784d28077001400188bb0e35003e1db8bdd001d000e39d8779018a000c02f8005095e053c1698023024600ec3be867f017613a46bd8ed5085900ee244844707e6044c01d80af00ce03fa05dcebb184601f41bd400380060014011874b0586032410c877d088e02ec38d40c98046000c3a584af091202dc38d80fb1cf5000e01180030fba3a8c3dd40bb891202ec064405f80be114c3b640ff99fe1dca064c4af0192134206fc0df15b9019e6d386e1074203fa012c0671ab20a6c6be4005800a00943fc4005800a009400183890fc900c608e8838804b1cec0128031000903fe1328da6806310a43cf4005800a1dca012c003000a00c401240e9823a1caa023c14f0b820c7a01ec4a90eba1234241401f8dc21bac343801f09a500163b2873b008e054407485d1007a130c2d6810d10560fd408d80ff0009043606282e100461d2c3bc858b08520cf201ec0c5008e1df410f8779019e10a4170803d067a160c01a40e9821a1df402380230992181c3a5878301d2033c72f88dd07da203c4588ab3151608e45ce40e9818a1234203821d0ef2162c34882b301d21b8208ec409063d043606282e1057a1e0c502875906ae1994214830882070eec20e410185323a5a06dc7df08021fb2069c0fd0461011e06980db046612ac38a848f09a61aa4319804681b7034c38d8003020212bc24780b109a61a9c3548bd10c66036c26a4101891e12ac4058ddf167903ee3188633003e3baa069c7650e360314011874b1d461de4257848f01ae134c1ee8133101d0316001872e8187089c14b8908813311340154097820e051a044c5af003500fe143851c805309ec062402586961fa200fcbd10dde0c8200dced705e610640074019951208fc5dc40038036026400c80971876000c00f8f01004a1084003c0071d0224d200fc0990032) (ReplayFast.packedGroup 6 0x762e2813a801f073c0f98ce30121001600184a1003a0d6c26f8473001e033c0028c411ba210740a58e6d1a29003e001801d06b611d4250800f178a3aec4148223005631fc0a58149076a0c0c359850f0789003e001801d06b611d426f82f31ae610442508d79006a0ea40948223003e1a946ad80cb017e0a6c007807101261d9411184e91af6008c1808038803f0bcc7368c93063a08446088c0f0232166c02a85c904de052200ec0030bea007c259801d1ba2033c0a280eb02ca0ae400284a118820ea41798d7304460c742b4876505c6179c37c861d179e29bc071401d800635cc250842702a200745e28ebb004a088c0158c8518fe052c0a48107076a31346ce85f5037a00ca015c411005600ec016829d1ab50096001801d1d762f1400f85f505e635cc25081fb07ca009423a819903aa01f436b8d5b01260a6c1118765007300e401e803f8de62f543488778807b1de41df8174807300fc38f401d800635cc20884a1003a00e427483a90252088c01d809b18fe35ec35a403b85e600ac10882171822303c316859b0b9609bc0a281490196018201cc01d003e12cc00185f505e60b640e7886f033a041c76b81490b3a05cc020821d043615a42f186f30df22f5430e86b9057638f200ec01f0966000c17984110942109c0a88035075200743528d5b019602fc14d82b90542003c09482230072061c7128d73189a088c00784e90bea0bcc6bd87650076136c239803d008e01342a385cb0b3a368c3798bd50d22177424b8770809b0bcc438833f03b20e34107813f04e1011e2d48580807b1714082403b89b212142be8275119a1ad201cc2f300e2084410b854f033d007600184a1006a0ea400f85f505e635cc208842702a200347368c930252088c18e821103ae15a4608839d181e32241fe859b0baa121426c82f30446084427484b3084e05446bd876505c6179c3798bd50072057c134801d08661a4409c4039829608ec13986ae806b21bc31b853900f6002c007403389b209e4054857d03220ff2018c03f0fb500be274812904460794403402d9d760e0c03080bf029500ae179819d0c563892012cebb03f6003c23980bf01f9007e001801f09421044094822300471d9c01f873c803f0bcc16c886f0c6e14e403d800b033a041c76b800f0292170c0b981eb0369004e0a883a91cda256415b8d4f009a304402c40119c2a176a003c29912b1001606786a501a60aa40a240038efe000600080250006004c043806f00460b540188005109e1684379808d043a302a002c003002601bc011800508761d62000c02500de000c01180130002021c1ec800709921234303801105ce168442f846f01f5004603780030046004c1ec800508762072002c02500de000c011801307b2132404384a900020b540038607000a004400f82e3040a10e406a401f800a01bc001802307b21f92008c047000b01bc0018013000a00940438a050eb1001603780030046073c1ec82d5000e13243038941128604da001c74b0062000c00284ad00de3a8c247870b056218cc3548034800b007c001802d00660044003806f016e1c3422784590efa045c3b74003803e00c40018087089a111c3bc80050ed9000e018802500de000c015822105a23a24188872e805700c40128087095201bc00384c90c0e00ac3b282e31d4203142f2859d0b9a20fc01785471e0e065a002c4a3091e021c254806f06560014099402d827a017a015c01f019a021a00fc06f005a007c01c803b095a00c424784d10d4e1aa43778633056200f43be841b005500f64278700807700b400f803900de00cc247803b0efa06c41b2403980de021c01c80df10cd00e601c8087095201bc24680e109a100e604384a900de000c00880070f92123426886a70d621bbc30e8677180a00e200fc06f003e00c4247803d095a1344354863305621c2a01ec02d003e00c4247806f00761df41b283f5094637bc1d68ad10079011e00887ba8063004438d401f803e00c201dc00700de212c386402d80221234037802d095a134435486330076319c036801f00de123401684ad09a21aa401d82c517aa09547428be30aa6160c00384c90c0e27fa01dc011005a174c3e8402d800e011c01680870226215a016c047005a12ac01d40478022001c03787d30d86047404387888077021c008806f091e1344354863300da319a016c00700de212c01640338022014a016c1130f5d00ae09e8011010e0c6c032401f80de30140014011803e00ac008874a803f01bc003802b003e0bfc14484c91be1007e3b2802b005a113c3be80bb0e5e00ac09e802d089e1df4037802508aa1de4163848d08b212b43b68e530b06007c2ed402d8eca0094256802b027a01bc019848d058e134412a86a90aa62f541b585db0b12161c01d80bb005a03843be403b895a01bc24684d10d4e1bbc015873b0aaa1cbc1268f0b1b7a22342b5851e806700ac03786c30ef100c6003806f062900b616984e280571c2c0a8806f0006021c2d38c05006200cc01d82e300561c845e28d69091a1c8c2d0880b1c7500ae019806f02a2000c04385a7180a00c401d82e3140a00ac246802d0eb100ae043806f006628140a88003180a00c4254848d00562f146b48753008e1d52015c48d095201bc3a38447005500ee3a087251ad228143a7403380de000c6028031010e))) (q (ReplayFast.packedGroup 6 0x6e04e8002802b24243be826b0005002624d82cd05c2002400d830917d617bc332866709fe2f4437786330db6269400a80350f0612ec2f28dbd1cd6314c29185730a9600dc04f806909c900d617082cd0012006c184866517a200ac00180350efa242401cc09d0eb100d624d811b17d5002617f802b00063a8c3bc80090f0612fc6d887590cee0e6c333829f0ef9006e10e849b059a1d2c00d863317aa1b6c2ee807303ce154c693873a80370b8401580030c7a199c56084b902e2006c3c18035013a2d4200dc2ff003500d6075800318ea1d6412d825f0b5a17345bf84430032311a015c003005617fc3c1402b8bea126c166800305d218143b280090ef23a8c3a5801b061217bc332866700562f4437786330eb239ac6298dbd0db6269407980f504c204d4034854b002a073200dc0090ef23a8c3a587650852087416a83c1043a0ba425d8cc50de618f42f28e6b04be04443ac40098eca0ba425d849b0006127400d877d140a1d6401a874b1d4217946de859f0012076c01c86df0c6219943708c671d062b0201ccea10bca148c24d82cd029a21a418485ef0b12199c2a5860b0c660eb436286db07e215641d286488013002439d403580061d9400d877d140a1d640158b81043a00d438586a30c7a2f44662840d0e7500d611585211aba039445b40339ab236bc168874b1ac21cea018c4bd073e0d6c38d83170e76023c2748d7b00e900b62ff86e8805708ac332808b0ccd00a66b1877c804b0c9c001400b815e002a011c4b501de146200dc5f90035007e0a280e7029100762fc8800802f167400b401b85d212ec14f86f30c7a22340b8859d052500662a380118bfe004400bc2fb1a9900462d28dc8801f12c41f984490af1002e250869a801312cc171814d093617e40c78bd10dde39ac629888d1b7a10c42854007800a1df400184bd094213742fa841100020da43a580070012002c0fd817701721e0c3ac827b044e1cbc3bc845f00ee124c10e81df015e15a435281010619001e00184a1000a1df465683dd082200043a584bd09ba17d41b4800707d2003c00880b90ee61d643978779072a0d7413d8227029e162c376845f0cc20774342401199920dfc779400b800a0562004c0cf1cbe00240054007800a1df46f180071bc1003e00080050efa054461581651ba2237419882a10766018a006c8a10b35002e75d8143152601f43494009894a033c1fa8dd103760cec33f814502120e0a000cc05000a1df45e28539001200143be85a705b20594005859d0b5a00043a487630f021cb43bb85f90a6e2232005c0050efa002c16c8165001a003c29c82d9061a058435b86ca801f02bc00087490ec61d5c13d800e801b00143be800b0b4e073c29c82d909860bec4cd8193022a11046898693001a01fa005c53905b216d4085801b0d9601ec0b34009894232b4437800900160dec1f4400f80021d243b187810eae1ddc2fc8076801b073c16c80050efa054417d899b190a324c626856d0412083c00c80951076157c2538084800b00040028dc70efd00163a580031b7e000c2088005001a0d6c26f84730022005c0078764802f128406781031ba10046001800d0942227c00280110752005c00180050eca1044007c7830bf2003a008c765001a000c250889f000a104416c8c41061a02bc3c185f90f06004413d8758802f05946e882991cda088c761400d80061044002800d003a374425080cf003e1e0c2df87590b42005a00fccd9084211cc1dd84da803b000c2fa80050822003c3c1401180221d641d380770fd5003e01f80d0801b000c2fa8005084e003c00e82570046007c008800d015e35ec012400d801a1a92012c02504f601dc3bc40258eaa0e2c3a84023819e3744006ce6d0019007e001801d04ae003c2fa800508221284420812904460aec0148030801b1a940a2800d0249007600184a1001e0ea42fa80050822007c00e822300560b8c011805d00b600bc0128569005a08540038212805b068c2b884ef09ce14ec04040238296052406580bf00460b8c2138025024a15a4048402b8006104400285f5001e12841d4801f003a00ac02e802d005f1304035402d85761cc4014c4b500521d62015c4270006001400784a10822052c0a480cb017e00ac736802e80570494011c9bb0f89007e0b28dd11e0e0a647368c9d014d003e00185f5000a1044250826705b221bc620830d015e003c0228041004602e400f80250ad2085410e802a804b12cc2f386f317aa1a443ac83a70fd5008e0018c410bea0014208801d9082004635c80dd0dc1003e0018c41001e141425082d9061a02bc43782670bea0014208814900a2004400e821d005602e406d804b04da208a00ec0b901d602442b480228023000c4378149009e310400785050c6e17d40028411108200740f582c70356171401284970eb220e42c58010804b03e4418401d800621bc02481cf000a393404882dd0ad20072011c01f0966179c37a86571d361d6200fc7590112215a00ec003188217d420888410966179c04186f2801f000c29c8c4110de0014208842700b60524028801d003e151c0958427000610440028c410a7221bc02d814900a2007400f82d90a56003c10e84a1061a02bc31b85f519e6008c012802b815a1d62012c75b00f201dc3bd402390de05240278c4101f220e200fc057071d) (q (ReplayFast.packedGroup 5 0x1d9416082e3060e043c002876505820b8c18380010e5e000c6b9846c800b0004397800305de00142d1874a800b000439780250e360bbc00186050dce0f2444f82d10ef2127c39d8d610ee5000600180010c0a00c4001800d0e16000430280050e36002c3be8007093e12743b9877900663b743ac40078efa12d4001800d0e16000430280050e3613846d484dd0f0611cc1748007001203ac78280af029610740218d14801300043be800700061814006870b09ba36a43c182e908f212d4002871b001605240a28021015e3c145a882eb1ab20a6c168827504e21cec2d9889d033a149c20b867c800f000c0008605001a1c2c6d48783096a001438d84e1001608dc0a787791cf60fcc318863917a2119c735877301d60f9400f400589420014014400180021c6c00787830eca17e400440018eca0034385800b046e0004003873a801f000c007826b0ef9003e3b28003001602742ff8012801b002c001800d0efa003c3b286430bea17e43c1809d00271d6400b8818801f00343be84b50016000c00787830ace16742328038801f00343be800b05d2003c38d849b1e05003e2f0800d0efa002c1638237000605442508d6b18420b4c057800f0bea35643ac822704fe03c412e87790caa196406386e90c9e190423b84df048605b42c1809305da019c00983bb1ac9003e001888f0eb20b4c1e1400d8016000c25e800f0eca00343ac827f002a1c6c2508d6b015e006403b8d670ef100661f18002802b00343ac80ed05ca003c3b2800b0006126c05981af1e0a167425d85670f0500360078765000612f4005823705d600543c184bb05d200642fa85b506b617342e4871b0a1202cc78280eb1966003200cc003001e1d943028003097a002c2da835b0b921c6c2c1861a802b180c63a400f800612f400582e1002a1d6400786c9067219943bc83f5114602743c1400f8bea17e400740158006006c00582c700062004011400f98ea1e0a005c74b029e000c01a87650582002c6e3871b093600ac00485f90f0602743ac80150c7a18fc31986190db600743be8b51096a003c2e485cf0b5600643cd400f97aa000c2c185990bbe1de41f987f3074a1dcc28b800f0ed90076001800b1b8e1c6c01a87650012006e2fc802280171c2c005801b01d603bc098877c80171c2c0b580030eb200743c185ff006e047c005403780061c2c00e802384d61e0a00ec0350eca0b0400e400b8e16002c3be401b806a006c3b2400b81de00d43b282e100062a7c2fc8783097e027401687590ef20a0c011844b0e36002c37240358006181405e40319ac600c424f87728037006c3c18e6b17a219942fc828d0401) (ReplayFast.packedGroup 4 0x180050eca001c2fc878304c6000c00385f509be000c000872f000a1d9400385f90f0617d4208871b029a1dcc29e877d09821ba43bc83f31812024c17e85f10ad20f7425883950fe60f6a003c0010e5e000c003866717aa00243a586910ef2002c38d800d06821df2006c0050eca000c000872f0982001c3338bd500121d2c348877900161c6c0168783093a04bc3ac82f501561cec094842904463afa005c003000e199c5ea80090e961a443bc849d0c66199437780010e5e130428188750e161df46b98759005a220c3c14009800e199c5ea86330cca1bbc002876505820004397823700121cec1ae877300161c6c0a6849b0db626945f189df03c213fc164855505f200343c182e3096e18242f285e7014215d4291860b0cbe1b44114858d110602d43be8de10e15003600280010e5e000c2ff853d0a2e04343be876d044603fa005c00300021cbc26082468013001c33380010e5e000c16a80090eb2009c0c0400980021cbc001800904ce1c6a004c0050eca0b7c00482d5000e199c5ea86330cca1bbc00180010e5e072436d855300e623a40c6818b005e1c2c7148779093a21d43be888300221e0a004c2d5000e199c002876500121c6c0f6810e8013000c6e3846c800f00143b282c10006001c3c1809d0eb20a0473c4007800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21605 : (runProg 6 (evenMask 217) (s21605,get4 s21605 0) p21605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h56 h62 h72 h80 h84 h87 h92 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u81 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u20 := (R (R (R (R (R Z4795 u8 8) u56 56) u72 72) u84 84) u120 120)
  have good : Claims4 f s21605 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5477 u56 56) u120 120),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u87 Z1179 87),Z6778,(R u87 Z1179 87),(R u87 Z1179 87)⟩,Z2139,(R u124 Z3297 124)⟩,⟨⟨Z290,Z5992,Z290,Z290⟩,⟨(R u20 Z1418 20),(R (R Z7199 u16 16) u80 80),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u109 Z2325 109),Z3649⟩,⟨⟨Z543,Z6216,Z543,Z543⟩,⟨Z1624,(R (R (R Z7461 u16 16) u80 80) u108 108),Z1624,Z1624⟩,(R u49 Z2528 49),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨Z776,(R Z6452 u92 92),Z776,Z776⟩,⟨Z1854,(R Z7637 u92 92),Z1854,Z1854⟩,Z2942,(R (R Z4897 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5668 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1229 87),Z6801,(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R Z2186 u108 108),Z3359⟩,⟨⟨(R u1 Z414 1),Z6036,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1488 93),Z7311,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2359 109),Z3739⟩,⟨⟨Z562,(R (R (R Z6308 u16 16) u80 80) u92 92),Z562,Z562⟩,⟨(R Z1733 u33 33),(R (R Z7485 u16 16) u80 80),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u49 Z2579 49),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R u87 Z981 87),(R (R Z6506 u92 92) u108 108),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1925,(R (R Z7715 u92 92) u108 108),Z1925,Z1925⟩,Z3018,(R (R Z5008 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5749 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1328,(R Z6831 u92 92),Z1328,Z1328⟩,(R Z2238 u108 108),Z3465⟩,⟨⟨Z488,Z6084,Z488,Z488⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7411 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u109 Z2412 109),Z3797⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z6346 u16 16) u80 80),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1765,(R Z7519 u92 92),Z1765,Z1765⟩,Z2628,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u20 Z1004 20),Z6548,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1973,(R Z7826 u108 108),Z1973,Z1973⟩,(R u124 Z3080 124),(R (R Z5098 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5960,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1376,(R (R Z6932 u16 16) u80 80),Z1376,Z1376⟩,(R u45 Z2297 45),Z3596⟩,⟨⟨Z507,Z6146,Z507,Z507⟩,⟨(R u29 Z1556 29),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2487 u80 80) u108 108),Z3873⟩,⟨⟨(R Z718 u80 80),Z6392,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1826,Z7565,Z1826,Z1826⟩,(R (R Z2782 u120 120) u126 126),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z1105,(R Z6630 u108 108),Z1105,Z1105⟩,(R u39 Z2035 39),Z3211,(R (R Z5254 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5594 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1184 87),(R (R Z6783 u16 16) u80 80),(R u87 Z1184 87),(R u87 Z1184 87)⟩,Z2152,Z3317⟩,⟨⟨(R Z294 u72 72),(R Z6002 u108 108),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1425,(R Z7265 u108 108),Z1425,Z1425⟩,(R u45 Z2330 45),Z3682⟩,⟨⟨Z547,(R (R Z6234 u16 16) u80 80),Z547,Z547⟩,⟨(R Z1630 u16 16),(R (R Z7466 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2550 113),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨(R Z908 u17 17),(R Z6468 u108 108),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1863,(R Z7670 u108 108),Z1863,Z1863⟩,(R u62 Z2964 62),Z4920⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5694 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1278 u17 17),(R Z6807 u92 92),(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2196,Z3413⟩,⟨⟨(R u65 Z447 65),Z6056,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1492 93),Z7372,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u45 Z2383 45),Z3759⟩,⟨⟨Z567,(R (R Z6316 u16 16) u80 80),Z567,Z567⟩,⟨(R Z1737 u33 33),Z7491,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u49 Z2591 49),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨(R u20 Z992 20),(R Z6516 u92 92),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1937,(R Z7726 u92 92),Z1937,Z1937⟩,(R u124 Z3029 124),(R (R Z5025 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5775 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1350,(R Z6836 u92 92),Z1350,Z1350⟩,Z2244,Z3524⟩,⟨⟨Z495,Z6114,Z495,Z495⟩,⟨(R u29 Z1508 29),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2435,Z3813⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z6356,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1800,Z7528,Z1800,Z1800⟩,(R (R Z2677 u84 84) u120 120),(R (R Z4833 u8 8) u72 72)⟩,⟨⟨(R u20 Z1008 20),Z6560,(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u39 Z1978 39),(R u124 (R (R Z3101 u92 92) u108 108) 124),Z5137⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5968,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1401,(R (R Z6944 u16 16) u80 80),Z1401,Z1401⟩,(R u109 Z2313 109),Z3618⟩,⟨⟨Z511,Z6162,Z511,Z511⟩,⟨(R u29 Z1569 29),(R (R Z7444 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2507 113),Z3877⟩,⟨⟨Z722,(R Z6408 u92 92),Z722,Z722⟩,⟨Z1831,(R (R Z7581 u92 92) u108 108),Z1831,Z1831⟩,Z2787,(R (R Z4859 u8 8) u72 72)⟩,⟨⟨Z1114,(R Z6640 u108 108),Z1114,Z1114⟩,(R (R (R Z2079 u72 72) u103 103) u120 120),Z3242,(R (R Z5281 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5621 u56 56) u120 120),Z35,Z35⟩,⟨(R u87 Z1195 87),(R (R Z6787 u16 16) u80 80),(R u87 Z1195 87),(R u87 Z1195 87)⟩,Z2170,Z3324⟩,⟨⟨(R Z299 u72 72),Z6012,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1473 29),Z7284,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2334 45),Z3719⟩,⟨⟨Z554,Z6280,Z554,Z554⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R (R Z7472 u16 16) u80 80) u108 108),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u113 Z2554 113),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6478,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1869 u108 108),(R Z7694 u92 92),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 Z2976 124),Z4984⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5718,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),Z6812,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2205,Z3451⟩,⟨⟨Z466,Z6066,Z466,Z466⟩,⟨(R u93 Z1496 93),(R (R Z7402 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3764⟩,⟨⟨Z575,(R (R Z6326 u16 16) u80 80),Z575,Z575⟩,⟨Z1753,Z7498,Z1753,Z1753⟩,(R u113 Z2605 113),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u20 Z996 20),(R Z6528 u92 92),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1951,(R Z7751 u108 108),Z1951,Z1951⟩,(R u124 Z3033 124),(R (R Z5043 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5803 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1356 u92 92),Z6847,(R Z1356 u92 92),(R Z1356 u92 92)⟩,Z2251,Z3566⟩,⟨⟨Z499,(R Z6126 u92 92),Z499,Z499⟩,⟨(R u93 Z1528 93),(R (R Z7428 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2458 u16 16),Z3842⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6364,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1815 u97 97),Z7537,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2731,(R (R Z4839 u8 8) u72 72)⟩,⟨⟨(R u93 Z1076 93),Z6578,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u39 Z1987 39),(R u109 (R u93 Z3147 93) 109),(R (R Z5174 u56 56) u120 120)⟩⟩,⟨⟨⟨Z244,Z5976,Z244,Z244⟩,⟨(R Z1407 u92 92),(R (R Z7073 u16 16) u80 80),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 Z2317 109),Z3633⟩,⟨⟨Z522,Z6188,Z522,Z522⟩,⟨(R u93 Z1583 93),(R (R Z7452 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2515 113),Z3881⟩,⟨⟨(R Z747 u16 16),Z6426,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1835,(R Z7587 u92 92),Z1835,Z1835⟩,(R (R Z2834 u103 103) u120 120),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨Z1142,Z6664,Z1142,Z1142⟩,Z2083,Z3261,(R (R Z5309 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5643 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1199 87),(R Z6795 u92 92),(R u87 Z1199 87),(R u87 Z1199 87)⟩,Z2182,Z3333⟩,⟨⟨(R u87 Z343 87),Z6020,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u93 Z1484 93),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2338 45),Z3729⟩,⟨⟨Z558,(R (R Z6300 u16 16) u80 80),Z558,Z558⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z7480 u16 16) u80 80),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,(R u113 Z2558 113),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R Z934 u81 81),(R Z6496 u92 92),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u109 Z1906 109),(R Z7704 u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 Z2988 124),(R (R Z4998 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5734 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1321,(R Z6818 u92 92),Z1321,Z1321⟩,Z2212,Z3458⟩,⟨⟨Z476,(R Z6076 u108 108),Z476,Z476⟩,⟨Z1500,(R (R Z7406 u16 16) u80 80),Z1500,Z1500⟩,(R u45 (R u39 Z2397 39) 45),Z3773⟩,⟨⟨Z585,(R (R Z6336 u16 16) u80 80),Z585,Z585⟩,⟨(R Z1760 u97 97),(R Z7512 u92 92),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2615 113),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R u20 Z1000 20),Z6540,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1962,(R Z7800 u108 108),Z1962,Z1962⟩,Z3042,Z5062⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5859 u56 56) u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1360,(R Z6866 u108 108),Z1360,Z1360⟩,Z2260,Z3578⟩,⟨⟨Z503,Z6134,Z503,Z503⟩,⟨(R u93 Z1534 93),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2469,Z3856⟩,⟨⟨(R Z694 u16 16),Z6378,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1820,(R Z7550 u108 108),Z1820,Z1820⟩,(R Z2757 u56 56),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u93 Z1088 93),Z6588,(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u39 Z1996 39),(R u62 Z3175 62),(R (R Z5218 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5984,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1411 u92 92),(R (R (R Z7191 u16 16) u80 80) u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2321 109),Z3641⟩,⟨⟨Z536,Z6200,Z536,Z536⟩,⟨(R u93 (R u87 Z1593 87) 93),(R (R Z7456 u16 16) u80 80),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,(R u49 Z2524 49),Z3886⟩,⟨⟨(R Z771 u80 80),Z6436,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1847,(R Z7615 u108 108),Z1847,Z1847⟩,(R u113 Z2927 113),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1146,Z6694,Z1146,Z1146⟩,(R u109 Z2121 109),(R u62 Z3268 62),(R (R Z5460 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1180 87),(R (R Z6779 u16 16) u80 80),(R u87 Z1180 87),(R u87 Z1180 87)⟩,Z2140,Z3300⟩,⟨⟨Z291,Z5994,Z291,Z291⟩,⟨Z1419,(R (R Z7200 u16 16) u80 80),Z1419,Z1419⟩,(R u109 Z2326 109),Z3651⟩,⟨⟨Z544,Z6218,Z544,Z544⟩,⟨(R Z1627 u16 16),(R (R Z7462 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2530 49),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z883,Z6456,Z883,Z883⟩,⟨Z1856,(R Z7638 u92 92),Z1856,Z1856⟩,Z2946,(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5671,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z6803,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,Z2187,Z3373⟩,⟨⟨(R u65 Z434 65),(R (R Z6042 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1489 93),(R Z7313 u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2360 109),Z3741⟩,⟨⟨Z563,(R (R Z6310 u16 16) u80 80),Z563,Z563⟩,⟨(R Z1734 u33 33),(R (R Z7486 u16 16) u80 80),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u49 Z2586 49),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z6508 u92 92) u108 108),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1930,(R (R Z7717 u92 92) u108 108),Z1930,Z1930⟩,(R Z3023 u60 60),Z5014⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5754,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1330,(R (R Z6832 u92 92) u108 108),Z1330,Z1330⟩,(R Z2239 u108 108),Z3495⟩,⟨⟨Z489,Z6092,Z489,Z489⟩,⟨(R u29 Z1505 29),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2420 109),Z3799⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z6348 u16 16) u80 80),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u39 Z1770 39),(R Z7521 u92 92),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R (R Z2649 u56 56) u60 60),(R (R Z4828 u8 8) u72 72)⟩,⟨⟨(R u20 Z1005 20),Z6552,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1974,(R Z7831 u108 108),Z1974,Z1974⟩,(R u124 Z3083 124),Z5101⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5962,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1382,(R (R Z6934 u16 16) u80 80),Z1382,Z1382⟩,(R u45 Z2298 45),Z3613⟩,⟨⟨Z508,Z6152,Z508,Z508⟩,⟨(R u29 Z1557 29),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2492 49),Z3874⟩,⟨⟨(R Z719 u80 80),Z6402,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1827,(R Z7567 u92 92),Z1827,Z1827⟩,(R Z2783 u120 120),(R (R Z4854 u8 8) u72 72)⟩,⟨⟨Z1107,(R Z6632 u108 108),Z1107,Z1107⟩,Z2041,(R Z3232 u61 61),Z5257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5604 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1186 87),(R (R Z6784 u16 16) u80 80),(R u87 Z1186 87),(R u87 Z1186 87)⟩,Z2156,Z3318⟩,⟨⟨(R Z295 u72 72),(R Z6004 u108 108),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u20 Z1427 20),Z7271,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u45 Z2331 45),Z3710⟩,⟨⟨Z548,Z6248,Z548,Z548⟩,⟨(R Z1631 u16 16),(R (R Z7467 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u113 Z2551 113),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z926,Z6470,Z926,Z926⟩,⟨(R Z1865 u108 108),(R Z7672 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u62 Z2965 62),(R (R Z4933 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5698 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),Z6808,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2197,Z3422⟩,⟨⟨(R u65 Z452 65),(R Z6060 u92 92),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1493 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 (R u39 Z2384 39) 45),Z3760⟩,⟨⟨Z568,(R (R Z6320 u16 16) u80 80),Z568,Z568⟩,⟨Z1749,(R Z7494 u108 108),Z1749,Z1749⟩,(R u113 Z2602 113),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u20 Z993 20),(R Z6518 u92 92),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1940,(R Z7731 u92 92),Z1940,Z1940⟩,(R u124 Z3030 124),Z5036⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5779 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1353,(R Z6838 u92 92),Z1353,Z1353⟩,Z2246,Z3559⟩,⟨⟨Z496,Z6116,Z496,Z496⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z7417 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,Z2452,Z3816⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z6358 u92 92),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7530,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u49 Z2682 49),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u20 Z1009 20),Z6564,(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u39 Z1981 39),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z5144 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5970 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1403,(R Z6989 u92 92),Z1403,Z1403⟩,(R u109 Z2314 109),Z3619⟩,⟨⟨Z512,(R (R Z6174 u16 16) u80 80),Z512,Z512⟩,⟨(R u93 Z1580 93),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2508 113),Z3878⟩,⟨⟨Z724,Z6412,Z724,Z724⟩,⟨Z1832,(R Z7582 u92 92),Z1832,Z1832⟩,(R u39 Z2804 39),(R (R Z4861 u8 8) u72 72)⟩,⟨⟨Z1133,(R Z6644 u108 108),Z1133,Z1133⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),Z3246,(R (R Z5294 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5624,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1196 87),(R (R Z6791 u16 16) u80 80),(R u87 Z1196 87),(R u87 Z1196 87)⟩,Z2171,Z3325⟩,⟨⟨Z300,Z6014,Z300,Z300⟩,⟨(R u29 Z1474 29),(R (R Z7293 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u62 (R u45 Z2335 45) 62),Z3722⟩,⟨⟨Z555,(R (R Z6294 u16 16) u80 80),Z555,Z555⟩,⟨(R Z1654 u92 92),(R (R (R Z7473 u16 16) u80 80) u108 108),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u113 Z2555 113),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6480,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1870 u108 108),(R Z7696 u92 92),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2982,(R (R Z4987 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5721 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1293 93),Z6813,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2209,Z3452⟩,⟨⟨Z471,Z6068,Z471,Z471⟩,⟨(R u93 Z1497 93),(R (R Z7403 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2394 45),Z3765⟩,⟨⟨Z579,(R (R Z6328 u16 16) u80 80),Z579,Z579⟩,⟨Z1755,Z7500,Z1755,Z1755⟩,(R u113 Z2612 113),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u20 Z997 20),Z6534,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1954,(R Z7753 u108 108),Z1954,Z1954⟩,(R u124 Z3034 124),(R (R Z5047 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5839 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1357 u92 92),Z6853,(R Z1357 u92 92),(R Z1357 u92 92)⟩,Z2253,Z3572⟩,⟨⟨Z500,(R Z6128 u92 92),Z500,Z500⟩,⟨(R u93 Z1529 93),(R (R Z7429 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R Z2459 u16 16),Z3843⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6366,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7538,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2734,(R (R Z4840 u8 8) u72 72)⟩,⟨⟨(R u93 Z1077 93),Z6580,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u39 Z1989 39),(R u109 (R u93 Z3150 93) 109),Z5177⟩⟩,⟨⟨⟨Z247,Z5978,Z247,Z247⟩,⟨(R Z1408 u92 92),(R (R (R Z7075 u16 16) u80 80) u108 108),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 Z2318 109),Z3635⟩,⟨⟨Z524,(R Z6190 u92 92),Z524,Z524⟩,⟨(R u93 (R u87 Z1590 87) 93),(R (R Z7453 u16 16) u80 80),(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3882⟩,⟨⟨(R Z748 u16 16),Z6428,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1836,Z7594,Z1836,Z1836⟩,(R u49 Z2895 49),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1143,Z6668,Z1143,Z1143⟩,(R u45 Z2084 45),Z3263,Z5436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5649 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1200 87),Z6796,(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R Z2183 u108 108),Z3337⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z6022,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1485 93),(R (R Z7301 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u62 (R u45 Z2339 45) 62),Z3730⟩,⟨⟨Z559,(R (R Z6302 u16 16) u80 80),Z559,Z559⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z7481 u16 16) u80 80),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,Z2575,(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R (R Z962 u17 17) u23 23),(R Z6498 u92 92),(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,⟨(R u109 Z1917 109),(R Z7709 u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2997 u126 126),Z5005⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5738,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1322,Z6823,Z1322,Z1322⟩,Z2235,Z3460⟩,⟨⟨Z478,Z6078,Z478,Z478⟩,⟨(R u29 Z1501 29),(R (R Z7407 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2398 45),Z3793⟩,⟨⟨(R Z586 u16 16),(R (R Z6340 u16 16) u80 80),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1761 u97 97),(R (R Z7515 u92 92) u108 108),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2616 113),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u20 Z1001 20),(R Z6542 u108 108),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1963,(R Z7802 u108 108),Z1963,Z1963⟩,Z3044,(R (R Z5069 u56 56) u120 120)⟩⟩,⟨⟨⟨Z176,Z5954,Z176,Z176⟩,⟨Z1368,(R Z6868 u108 108),Z1368,Z1368⟩,(R Z2263 u60 60),Z3589⟩,⟨⟨Z504,Z6136,Z504,Z504⟩,⟨(R Z1552 u126 126),(R (R (R Z7436 u16 16) u80 80) u92 92),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R (R Z2483 u80 80) u108 108),Z3861⟩,⟨⟨(R Z695 u16 16),Z6382,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1822,(R Z7551 u108 108),Z1822,Z1822⟩,Z2770,(R (R Z4848 u8 8) u72 72)⟩,⟨⟨Z1095,Z6592,Z1095,Z1095⟩,(R u39 Z2001 39),(R u62 (R Z3181 u61 61) 62),Z5221⟩⟩,⟨⟨⟨Z281,(R Z5986 u92 92),Z281,Z281⟩,⟨Z1414,(R (R Z7192 u16 16) u80 80),Z1414,Z1414⟩,(R u109 Z2322 109),Z3642⟩,⟨⟨Z539,(R Z6206 u108 108),Z539,Z539⟩,⟨(R u93 (R u87 Z1594 87) 93),(R (R Z7457 u16 16) u80 80),(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,(R u49 Z2525 49),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R Z772 u80 80),Z6440,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1848,(R Z7617 u108 108),Z1848,Z1848⟩,(R u113 Z2928 113),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z1147,(R (R Z6749 u16 16) u80 80),Z1147,Z1147⟩,(R u109 Z2122 109),Z3274,Z5464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5490 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1181 87),(R (R Z6780 u16 16) u80 80),(R u87 Z1181 87),(R u87 Z1181 87)⟩,Z2150,(R u124 Z3309 124)⟩,⟨⟨Z292,Z5996,Z292,Z292⟩,⟨(R u20 Z1421 20),Z7210,(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u109 Z2328 109),Z3675⟩,⟨⟨Z545,Z6220,Z545,Z545⟩,⟨Z1628,(R (R Z7463 u16 16) u80 80),Z1628,Z1628⟩,(R u49 Z2532 49),(R (R Z4741 u8 8) u72 72)⟩,⟨⟨(R u20 Z894 20),Z6458,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1857,(R Z7653 u108 108),Z1857,Z1857⟩,(R u62 Z2952 62),Z4915⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5676 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1254,Z6805,Z1254,Z1254⟩,(R Z2188 u108 108),Z3375⟩,⟨⟨(R u65 Z440 65),Z6046,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1490 93),Z7318,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2362 109),Z3756⟩,⟨⟨Z564,(R (R Z6312 u16 16) u80 80),Z564,Z564⟩,⟨(R Z1735 u33 33),(R (R Z7488 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 Z2589 49),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R u20 Z990 20),(R Z6510 u92 92),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1934,(R Z7722 u92 92),Z1934,Z1934⟩,(R u124 Z3026 124),(R (R Z5017 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5757 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1341,(R Z6833 u92 92),Z1341,Z1341⟩,(R Z2240 u108 108),Z3496⟩,⟨⟨Z491,Z6102,Z491,Z491⟩,⟨(R u29 Z1506 29),(R (R Z7414 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2421 109),Z3810⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z6350,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R Z1789 u33 33),Z7522,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u124 Z2662 124),(R (R Z4829 u8 8) u72 72)⟩,⟨⟨(R u20 Z1006 20),Z6554,(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z1975,(R u124 Z3089 124),Z5120⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z5964,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1383,(R (R Z6937 u16 16) u80 80),Z1383,Z1383⟩,(R u45 Z2302 45),Z3614⟩,⟨⟨Z509,Z6154,Z509,Z509⟩,⟨(R u29 Z1565 29),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3875⟩,⟨⟨(R Z720 u80 80),Z6404,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1829,Z7572,Z1829,Z1829⟩,(R (R Z2784 u120 120) u126 126),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1108,(R Z6636 u108 108),Z1108,Z1108⟩,Z2067,(R Z3234 u61 61),(R (R Z5264 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5613 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1190 87),(R (R Z6785 u16 16) u80 80),(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2157,Z3319⟩,⟨⟨(R Z296 u72 72),Z6006,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u20 Z1430 20),(R Z7275 u108 108),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u62 (R u45 Z2332 45) 62),Z3715⟩,⟨⟨Z550,(R Z6252 u92 92),Z550,Z550⟩,⟨(R Z1632 u16 16),(R (R (R Z7468 u16 16) u80 80) u108 108),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u113 Z2552 113),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨Z927,Z6472,Z927,Z927⟩,⟨(R Z1866 u108 108),(R Z7688 u92 92),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2970 u60 60),Z4960⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5704 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),Z6810,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2198,Z3433⟩,⟨⟨Z455,Z6062,Z455,Z455⟩,⟨(R u93 Z1494 93),(R (R Z7399 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2385 45),Z3762⟩,⟨⟨Z569,(R (R (R Z6322 u16 16) u80 80) u108 108),Z569,Z569⟩,⟨Z1750,Z7495,Z1750,Z1750⟩,(R u113 Z2603 113),(R (R Z4779 u8 8) u72 72)⟩,⟨⟨(R u20 Z994 20),(R Z6520 u92 92),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1943,Z7747,Z1943,Z1943⟩,(R u124 Z3031 124),(R (R Z5038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5785 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1354 u92 92),Z6843,(R Z1354 u92 92),(R Z1354 u92 92)⟩,Z2247,Z3563⟩,⟨⟨Z497,Z6122,Z497,Z497⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7421 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,Z2456,Z3823⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6360 u92 92),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7532 u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2708 113),(R (R Z4837 u8 8) u72 72)⟩,⟨⟨(R (R Z1065 u17 17) u23 23),(R Z6574 u108 108),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,(R u39 Z1983 39),(R u124 (R (R Z3103 u92 92) u108 108) 124),Z5147⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5972 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1404,(R Z6991 u92 92),Z1404,Z1404⟩,(R u109 Z2315 109),Z3620⟩,⟨⟨Z518,Z6180,Z518,Z518⟩,⟨(R u93 (R u87 Z1581 87) 93),(R (R Z7450 u16 16) u80 80),(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,(R u113 Z2511 113),Z3879⟩,⟨⟨(R Z745 u16 16),Z6416,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1833,(R Z7583 u92 92),Z1833,Z1833⟩,(R u87 Z2828 87),(R (R (R (R Z4864 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1134,Z6656,Z1134,Z1134⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),Z3259,Z5297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5634 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1197 87),(R (R Z6792 u16 16) u80 80),(R u87 Z1197 87),(R u87 Z1197 87)⟩,Z2179,Z3328⟩,⟨⟨(R u39 Z315 39),Z6016,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1475 29),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u45 Z2336 45),Z3725⟩,⟨⟨Z556,(R (R Z6296 u16 16) u80 80),Z556,Z556⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z7477 u16 16) u80 80),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u113 Z2556 113),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6484,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7700 u92 92),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u124 Z2986 124),Z4995⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5732,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1304 u81 81),Z6815,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2210,Z3454⟩,⟨⟨Z472,Z6070,Z472,Z472⟩,⟨(R u93 Z1498 93),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2395 45),Z3767⟩,⟨⟨Z580,(R (R Z6330 u16 16) u80 80),Z580,Z580⟩,⟨Z1756,(R Z7501 u92 92),Z1756,Z1756⟩,(R u113 Z2613 113),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u20 Z998 20),Z6536,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1956,Z7762,Z1956,Z1956⟩,(R u124 Z3035 124),(R (R Z5053 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5843 u56 56) u120 120),Z141,Z141⟩,⟨Z1358,Z6855,Z1358,Z1358⟩,Z2255,Z3574⟩,⟨⟨Z501,Z6130,Z501,Z501⟩,⟨(R u93 Z1531 93),(R (R Z7432 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2460 u16 16),Z3854⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6368,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1818,(R Z7547 u108 108),Z1818,Z1818⟩,(R u62 Z2743 62),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R u93 (R u87 Z1082 87) 93),Z6584,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,(R u39 Z1990 39),(R u109 (R u93 Z3151 93) 109),(R (R Z5179 u56 56) u120 120)⟩⟩,⟨⟨⟨Z267,Z5980,Z267,Z267⟩,⟨(R Z1409 u92 92),(R (R Z7080 u16 16) u80 80),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 Z2319 109),Z3637⟩,⟨⟨Z529,(R Z6192 u92 92),Z529,Z529⟩,⟨(R u93 Z1591 93),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2522,Z3883⟩,⟨⟨Z750,Z6432,Z750,Z750⟩,⟨Z1838,Z7602,Z1838,Z1838⟩,(R u49 Z2902 49),(R (R Z4875 u8 8) u72 72)⟩,⟨⟨Z1144,Z6676,Z1144,Z1144⟩,(R u109 Z2110 109),Z3264,(R (R Z5439 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5659 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1201,(R Z6799 u108 108),Z1201,Z1201⟩,(R Z2184 u108 108),Z3339⟩,⟨⟨Z406,Z6024,Z406,Z406⟩,⟨(R u93 Z1486 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2356 109),Z3733⟩,⟨⟨Z560,(R (R Z6304 u16 16) u80 80),Z560,Z560⟩,⟨Z1712,(R (R Z7482 u16 16) u80 80),Z1712,Z1712⟩,(R u49 Z2576 49),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u87 Z979 87),(R Z6500 u92 92),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7711 u92 92),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2999,Z5006⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5739 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1323,Z6824,Z1323,Z1323⟩,(R Z2236 u108 108),Z3462⟩,⟨⟨Z483,Z6080,Z483,Z483⟩,⟨(R u29 Z1502 29),(R (R Z7409 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2409 109),Z3794⟩,⟨⟨(R Z588 u16 16),(R (R Z6342 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1762 u97 97),(R Z7516 u92 92),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2617 113),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨(R u20 Z1002 20),(R Z6544 u108 108),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1971,Z7817,Z1971,Z1971⟩,Z3051,Z5090⟩⟩,⟨⟨⟨Z182,Z5956,Z182,Z182⟩,⟨Z1369,Z6873,Z1369,Z1369⟩,(R Z2266 u60 60),Z3591⟩,⟨⟨Z505,(R Z6142 u108 108),Z505,Z505⟩,⟨Z1553,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),Z1553,Z1553⟩,(R (R Z2484 u80 80) u108 108),Z3866⟩,⟨⟨Z696,Z6386,Z696,Z696⟩,⟨Z1823,Z7556,Z1823,Z1823⟩,Z2779,(R (R Z4849 u8 8) u72 72)⟩,⟨⟨Z1098,Z6596,Z1098,Z1098⟩,Z2030,(R u62 (R Z3182 u61 61) 62),(R (R Z5243 u56 56) u120 120)⟩⟩,⟨⟨⟨Z282,(R Z5988 u92 92),Z282,Z282⟩,⟨(R u20 Z1415 20),(R (R Z7193 u16 16) u80 80),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 Z2323 109),Z3644⟩,⟨⟨Z541,Z6210,Z541,Z541⟩,⟨(R u93 Z1595 93),(R (R Z7459 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2526 49),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R Z773 u80 80),Z6444,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1850,Z7622,Z1850,Z1850⟩,(R u113 Z2933 113),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u87 Z1175 87),(R (R Z6764 u16 16) u80 80),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R Z2133 u97 97),(R u62 Z3280 62),(R (R Z5469 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5505 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1183 87),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u87 Z1183 87),(R u87 Z1183 87)⟩,Z2151,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z293,Z5998,Z293,Z293⟩,⟨(R u20 Z1424 20),(R Z7243 u92 92),(R u20 Z1424 20),(R u20 Z1424 20)⟩,Z2329,Z3677⟩,⟨⟨Z546,Z6224,Z546,Z546⟩,⟨(R Z1629 u16 16),(R (R Z7465 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2549 113),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u20 Z897 20),Z6460,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1860,Z7659,Z1860,Z1860⟩,(R u62 Z2953 62),(R (R Z4917 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5689 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1255 29),Z6806,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2189,Z3378⟩,⟨⟨(R u65 Z446 65),Z6052,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1491 93),(R Z7348 u92 92),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2364 109),Z3758⟩,⟨⟨Z565,(R (R Z6314 u16 16) u80 80),Z565,Z565⟩,⟨(R Z1736 u33 33),(R Z7490 u92 92),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u49 Z2590 49),(R (R Z4774 u8 8) u72 72)⟩,⟨⟨(R u20 Z991 20),(R Z6512 u92 92),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1936,(R Z7724 u92 92),Z1936,Z1936⟩,(R u124 Z3028 124),Z5023⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5770 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1343,(R Z6834 u92 92),Z1343,Z1343⟩,Z2243,Z3506⟩,⟨⟨Z492,Z6108,Z492,Z492⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7415 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u109 Z2424 109),Z3811⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z6354,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1799,Z7526,Z1799,Z1799⟩,(R u124 Z2668 124),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R u20 Z1007 20),Z6556,(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z1976,(R u124 (R Z3100 u92 92) 124),(R (R Z5123 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z5966,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1400,(R (R Z6941 u16 16) u80 80),Z1400,Z1400⟩,(R (R u45 Z2312 45) u61 61),Z3615⟩,⟨⟨Z510,Z6156,Z510,Z510⟩,⟨(R u29 Z1566 29),(R (R (R Z7443 u16 16) u80 80) u92 92),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2506 113),Z3876⟩,⟨⟨(R Z721 u80 80),(R Z6406 u92 92),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1830,(R Z7578 u92 92),Z1830,Z1830⟩,(R (R Z2786 u120 120) u126 126),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z1111,(R Z6638 u108 108),Z1111,Z1111⟩,(R (R Z2078 u72 72) u103 103),(R Z3235 u61 61),(R (R Z5273 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5618,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u87 Z1193 87),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u87 Z1193 87),(R u87 Z1193 87)⟩,Z2159,Z3320⟩,⟨⟨(R Z297 u72 72),Z6008,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1468 29),(R Z7277 u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2333 45),Z3716⟩,⟨⟨Z551,Z6256,Z551,Z551⟩,⟨Z1647,(R (R (R Z7470 u16 16) u80 80) u108 108),Z1647,Z1647⟩,(R u113 Z2553 113),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z929,Z6476,Z929,Z929⟩,⟨(R Z1868 u108 108),(R Z7692 u92 92),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z2975 124),(R (R Z4962 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5713 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1287 93),(R Z6811 u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2199,Z3434⟩,⟨⟨Z459,Z6064,Z459,Z459⟩,⟨(R u93 Z1495 93),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 Z2386 45),Z3763⟩,⟨⟨Z573,(R (R (R Z6324 u16 16) u80 80) u108 108),Z573,Z573⟩,⟨Z1751,Z7496,Z1751,Z1751⟩,(R u113 Z2604 113),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u20 Z995 20),(R Z6524 u92 92),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1948,(R Z7749 u108 108),Z1948,Z1948⟩,(R u124 Z3032 124),Z5041⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5798 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1355 u92 92),Z6845,(R Z1355 u92 92),(R Z1355 u92 92)⟩,Z2249,Z3564⟩,⟨⟨Z498,Z6124,Z498,Z498⟩,⟨(R u93 Z1527 93),(R (R Z7422 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2457 u16 16),Z3830⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6362,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7536,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u113 Z2719 113),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u93 (R u87 Z1070 87) 93),(R Z6576 u108 108),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,(R u39 Z1984 39),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R Z5153 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5974,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1406,(R (R Z7068 u16 16) u80 80),Z1406,Z1406⟩,(R u109 Z2316 109),Z3632⟩,⟨⟨Z519,Z6184,Z519,Z519⟩,⟨(R u93 Z1582 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2512 113),Z3880⟩,⟨⟨(R Z746 u16 16),(R Z6424 u108 108),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1834,(R Z7585 u92 92),Z1834,Z1834⟩,(R u87 Z2831 87),(R (R Z4867 u8 8) u72 72)⟩,⟨⟨Z1140,Z6660,Z1140,Z1140⟩,(R (R Z2082 u72 72) u120 120),Z3260,(R (R Z5299 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5639 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1198 87),Z6793,(R u87 Z1198 87),(R u87 Z1198 87)⟩,Z2180,Z3331⟩,⟨⟨(R u87 Z340 87),Z6018,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z7298 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u62 (R u45 Z2337 45) 62),Z3726⟩,⟨⟨Z557,(R (R Z6298 u16 16) u80 80),Z557,Z557⟩,⟨(R Z1656 u80 80),(R (R Z7478 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2557 113),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R Z6494 u92 92),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u109 Z1905 109),(R Z7702 u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u124 Z2987 124),Z4996⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5733,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,Z6817,Z1307,Z1307⟩,Z2211,Z3456⟩,⟨⟨Z475,(R Z6074 u108 108),Z475,Z475⟩,⟨(R u93 Z1499 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 (R u39 Z2396 39) 45),Z3771⟩,⟨⟨Z581,(R (R Z6334 u16 16) u80 80),Z581,Z581⟩,⟨(R Z1759 u97 97),Z7507,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2614 113),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u20 Z999 20),Z6538,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1957,Z7775,Z1957,Z1957⟩,Z3037,Z5061⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5849 u56 56) u120 120),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1359 u92 92),(R Z6864 u108 108),(R Z1359 u92 92),(R Z1359 u92 92)⟩,Z2257,Z3575⟩,⟨⟨Z502,Z6132,Z502,Z502⟩,⟨(R u93 Z1532 93),(R (R Z7433 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2461 u16 16),Z3855⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6376 u108 108),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1819,(R Z7549 u108 108),Z1819,Z1819⟩,(R u62 Z2754 62),(R (R Z4844 u8 8) u72 72)⟩,⟨⟨(R u93 (R u87 Z1083 87) 93),Z6586,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,(R u39 Z1993 39),(R u62 Z3169 62),(R (R Z5189 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z269 u8 8),Z5982,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1410 u92 92),(R (R Z7081 u16 16) u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2320 109),Z3639⟩,⟨⟨Z531,Z6198,Z531,Z531⟩,⟨(R u93 Z1592 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2523 49),Z3885⟩,⟨⟨Z767,Z6434,Z767,Z767⟩,⟨Z1845,Z7604,Z1845,Z1845⟩,(R u113 Z2921 113),(R (R Z4884 u8 8) u72 72)⟩,⟨⟨Z1145,Z6680,Z1145,Z1145⟩,(R u109 Z2116 109),(R u62 Z3267 62),Z5442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5666,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1212 20),Z6800,(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R Z2185 u108 108),Z3352⟩,⟨⟨(R u1 Z408 1),Z6034,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1487 93),(R (R Z7306 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2357 109),Z3735⟩,⟨⟨Z561,(R (R (R Z6306 u16 16) u80 80) u92 92),Z561,Z561⟩,⟨Z1723,(R (R Z7484 u16 16) u80 80),Z1723,Z1723⟩,(R u49 Z2578 49),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R u87 Z980 87),(R Z6502 u92 92),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1924,(R (R Z7713 u92 92) u108 108),Z1924,Z1924⟩,Z3011,Z5007⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5743 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1327,(R Z6829 u92 92),Z1327,Z1327⟩,(R Z2237 u108 108),Z3463⟩,⟨⟨Z486,Z6082,Z486,Z486⟩,⟨(R u29 Z1503 29),(R (R Z7410 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2411 109),Z3795⟩,⟨⟨Z593,(R (R Z6344 u16 16) u80 80),Z593,Z593⟩,⟨(R Z1763 u97 97),(R Z7517 u92 92),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2626,(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R u20 Z1003 20),Z6546,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1972,(R Z7824 u108 108),Z1972,Z1972⟩,(R u124 Z3079 124),Z5096⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5958,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1370,Z6875,Z1370,Z1370⟩,(R Z2268 u60 60),Z3595⟩,⟨⟨Z506,(R Z6144 u108 108),Z506,Z506⟩,⟨(R u29 Z1554 29),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2486 u80 80) u108 108),Z3868⟩,⟨⟨Z714,Z6388,Z714,Z714⟩,⟨Z1824,Z7560,Z1824,Z1824⟩,(R (R Z2781 u120 120) u126 126),(R (R Z4850 u8 8) u72 72)⟩,⟨⟨Z1099,Z6606,Z1099,Z1099⟩,(R u39 Z2032 39),(R u62 (R Z3183 u61 61) 62),Z5246⟩⟩,⟨⟨⟨Z283,Z5990,Z283,Z283⟩,⟨Z1416,(R (R (R Z7195 u16 16) u80 80) u108 108),Z1416,Z1416⟩,(R u109 Z2324 109),Z3647⟩,⟨⟨Z542,Z6212,Z542,Z542⟩,⟨Z1606,(R (R Z7460 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2527 49),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R Z774 u80 80),(R Z6450 u92 92),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1851,Z7632,Z1851,Z1851⟩,(R u113 Z2939 113),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u87 Z1177 87),Z6776,(R u87 Z1177 87),(R u87 Z1177 87)⟩,Z2136,(R u124 Z3296 124),Z5474⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21605 ok21605)
