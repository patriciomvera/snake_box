import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s33321 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 90165322580004) (lf 57349)) (node (lf 1368227) (lf 15033720928) (lf 1368227) (lf 1368227)) (node (lf 4362575921) (lf 117659019493462) (lf 4362575921) (lf 4362575921)) (node (lf 827427) (lf 747682760227078164) (lf 827427) (lf 827427))) (node (node (lf 145140366778374) (lf 3408225) (lf 1108016358136594480) (lf 145140366778374)) (node (lf 26941055082509) (lf 864791193677463606) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258696) (lf 9298023799943902789678) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040960235) (lf 138001057775664) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 774704902311346204) (lf 9445831974898843418734) (lf 87420906365063)) (node (lf 64325255864371) (lf 8264925057125391384604) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771093) (lf 1008906380545622070) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329415221) (lf 1062968269717995608) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14429905047) (lf 94566456254508) (lf 14429905047) (lf 14429905047)) (node (lf 864792845495992488) (lf 7896017198347805163550) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810635) (lf 698136016694919176) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 9076870015751124008968) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3391803) (lf 8781541981979301953572) (lf 1335443)) (node (lf 1368103) (lf 918820095554846748) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 810742499382820908) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 85222217875478) (lf 1876069) (lf 1876069))) (node (node (lf 7379454313395251101828) (lf 3539313) (lf 1044943972181082182) (lf 7379454313395251101828)) (node (lf 1062952877763674276) (lf 954875280852942924) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906611405) (lf 123156980039726) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590573) (lf 135247849455643) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731948680) (lf 10469531676) (lf 9731948680) (lf 9731948680)) (node (lf 103915996881045) (lf 8264961085922410414108) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038389123694614) (lf 8265105220901695832128) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798732086115580952630) (lf 1108015258624950299) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14564139157) (lf 864790088998453300) (lf 14564139157) (lf 14564139157)) (node (lf 1466539) (lf 7896161313535881281566) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 1130531058946473992) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 738668409583337486) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155205) (lf 3375433) (lf 9445804912619148918820) (lf 1155205)) (node (lf 8486322021408760414342) (lf 95668787085358) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4899528711) (lf 8265060173910305767468) (lf 4899528711) (lf 4899528711)) (node (lf 1876133) (lf 747687708499165220) (lf 1876133) (lf 1876133))) (node (node (lf 9887797121271134789642) (lf 3359103) (lf 1071975465952673872) (lf 9887797121271134789642)) (node (lf 91277957880799342247591950) (lf 7895918118056491204636) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6510223437) (lf 900818889976905780) (lf 6510223437) (lf 6510223437)) (node (lf 131407344877742) (lf 108862053679174) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10182981059645083369476) (lf 1008895937332641822) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 30239992635415) (lf 112160655638556) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 9298113888429124780108) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672121417788) (lf 7305586267904576503816) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269899) (lf 918839882200670272) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 11544100908) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 891797947766325260) (lf 16980353181) (lf 16980353181)) (node (lf 3277079) (lf 738671705970737172) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 118753162035248) (lf 9597689991)) (node (lf 1044936279962468488) (lf 1135001673762045996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259986953) (lf 1135001672554086444) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1130512369261789222) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 105564056191040) (lf 9076861052532334362712) (lf 112711552835717)) (node (lf 3288719405) (lf 6715389547731715719196) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 7822284278442500816950) (lf 1744981) (lf 1744981)) (node (lf 8657903665) (lf 127553751547984) (lf 8657903665) (lf 8657903665))) (node (node (lf 1237015) (lf 783720897659125804) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 774711505488019486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 14228111444) (lf 15101272277) (lf 15101272277)) (node (lf 70927023841377) (lf 9076689871766028861448) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 999886538786652302) (lf 954875276826345539) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523358271) (lf 1008906383364194358) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 828747553117241358) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 1153003976569258006) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3309873) (lf 1071946878650023972) (lf 155655)) (node (lf 29140078338053) (lf 16912769148) (lf 29140078338053) (lf 29140078338053)) (node (lf 8657575985) (lf 16912810108) (lf 8657575985) (lf 8657575985)) (node (lf 106994141370981130044981282) (lf 891797948303196180) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499207) (lf 3195235) (lf 1153056753127964720) (lf 110510650499207)) (node (lf 59926403915789) (lf 12214992950) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 900815591442022446) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 16844980272) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911367) (lf 810733699330375708) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864341) (lf 6715425576528734748700) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 7527172407557188288576) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 1062977065811017832) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118208171532423) (lf 918829992434565166) (lf 118208171532423) (lf 118208171532423)) (node (lf 516123) (lf 100066161770526) (lf 516123) (lf 516123)) (node (lf 1827019) (lf 747682759421771784) (lf 1827019) (lf 1827019)) (node (lf 3227907) (lf 738667310071709708) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 1062939679261327396) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 92369581113374) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295834757) (lf 100067101294636) (lf 14295834757) (lf 14295834757)) (node (lf 7852630117) (lf 1130512368188047382) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476770955) (lf 3277175) (lf 1153030364848586822) (lf 11476770955)) (node (lf 1433647) (lf 112159850741836) (lf 1433647) (lf 1433647)) (node (lf 6376005703) (lf 11677974574) (lf 6376005703) (lf 6376005703)) (node (lf 1067481769849749676) (lf 140747891277872) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10134659219) (lf 85770363232284) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 7527136358968959959068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 9298167925027583557696) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 1153059509154873452) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118759605059732) (lf 12080144436) (lf 118759605059732) (lf 118759605059732)) (node (lf 2056363) (lf 9298122870339612098590) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 1098963530357309448) (lf 8389369933) (lf 8389369933)) (node (lf 3326217) (lf 9002749776382260445198) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3457357) (lf 1153012772662280230) (lf 1105927)) (node (lf 128104447402149) (lf 117659019640918) (lf 128104447402149) (lf 128104447402149)) (node (lf 118210990497927) (lf 7896161321232462676012) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 1130512369127571492) (lf 7047274535) (lf 7047274535))) (node (node (lf 112709673787531) (lf 3473791) (lf 1071984262045827152) (lf 112709673787531)) (node (lf 96218744414351) (lf 774711505353801756) (lf 96218744414351) (lf 96218744414351)) (node (lf 794705) (lf 116560312827956) (lf 794705) (lf 794705)) (node (lf 7449976937) (lf 1044943975603830854) (lf 7449976937) (lf 7449976937))) (node (node (lf 14295408787) (lf 1134993975838007326) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855654) (lf 9298113862040845713436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332425) (lf 123158993305676) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224653501) (lf 7305658325498614562824) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914386137229) (lf 12886237248) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 864786797241565230) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 1130531059214909452) (lf 8523620447) (lf 8523620447)) (node (lf 3391773) (lf 1153002877057630228) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3490135) (lf 135247849717808) (lf 10134610055)) (node (lf 3154468875) (lf 900815592649981998) (lf 3154468875) (lf 3154468875)) (node (lf 57730333745161) (lf 7379517380278345973806) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 1044926383417786406) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 116557896908867) (lf 8781713156148537688168) (lf 7527046280383705464964)) (node (lf 1466419) (lf 7822194192156302082076) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 7896107283534492270646) (lf 64327672045589) (lf 64327672045589)) (node (lf 13577380159482921353264) (lf 130849266335771) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 10256632915856606773254) (lf 819749694678155308) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 171527639580724) (lf 918826693564137502) (lf 171527639580724) (lf 171527639580724)) (node (lf 778333) (lf 138552827412566) (lf 778333) (lf 778333)) (node (lf 70927023611969) (lf 1062924286098538504) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 4362330141) (lf 1135019264605519939) (lf 4362330141) (lf 4362330141)) (node (lf 4228243487) (lf 1008911880922333248) (lf 4228243487) (lf 4228243487)) (node (lf 8657838161) (lf 137998239399950) (lf 8657838161) (lf 8657838161)) (node (lf 3211559) (lf 1107967979624726550) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 7305739405685070168100) (lf 1138821)) (node (lf 99517413531813) (lf 1032259) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 7895990184446622285868) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876131) (lf 1044920335634071572) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454789) (lf 3260777) (lf 8707908139066776682552) (lf 92918464454789)) (node (lf 90673421238057828838834188) (lf 963875883037933632) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124504285802504266) (lf 8265096203806836424750) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7315693645) (lf 138004279394352) (lf 7315693645) (lf 7315693645))) (node (node (lf 783713206245908618) (lf 864776894858919964) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101716973740197) (lf 8264952078723155656732) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 7822338327135587500096) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513849524) (lf 1099005862830047336) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10134659209) (lf 1008901984982138926) (lf 10134659209) (lf 10134659209)) (node (lf 1548467) (lf 8265006123018195828766) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 74775045472264) (lf 1728667) (lf 1728667)) (node (lf 3449251) (lf 9076870017950147264524) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 1153011673150914596) (lf 2483200005)) (node (lf 96218610196615) (lf 864777999537930270) (lf 96218610196615) (lf 96218610196615)) (node (lf 125358554317000) (lf 7896071249239915102252) (lf 125358554317000) (lf 125358554317000)) (node (lf 16443580645) (lf 1044920335768289302) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 8781695123058330501190) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 15033565280) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449698375) (lf 8264961099116549947444) (lf 7449698375) (lf 7449698375)) (node (lf 1957999) (lf 138001057972280) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 810734798842003486) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424645268) (lf 105563585773596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 1135012667670364224) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024123) (lf 1153052355081494638) (lf 1024123) (lf 1024123))) (node (node (lf 1269787) (lf 954863182198366262) (lf 1269787) (lf 1269787)) (node (lf 4362575925) (lf 1008893186406088734) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 1153059502443986952) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 1152999578522746894) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 9445804913718660546598) (lf 4764803079)) (node (lf 101716168319113) (lf 783720902826508332) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575462789254) (lf 117659287601196) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7986798631) (lf 1044925283906158628) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720901) (lf 89620802043934) (lf 1108015258624950352) (lf 86321394720901)) (node (lf 131403384938639) (lf 900812294920405020) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223433) (lf 963869284760207412) (lf 6510223433) (lf 6510223433)) (node (lf 7449944145) (lf 1071965571220619334) (lf 7449944145) (lf 7449944145))) (node (node (lf 10537312389) (lf 95668787241006) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669479) (lf 9298122869240100470812) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549291054346960968) (lf 13691240524) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 70927023792239) (lf 1071931485487235080) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 990895282651873428) (lf 105564056043584) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091061) (lf 1008901985317683246) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 1107970729880502284) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 738672805482364950) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 1153040260453302320) (lf 13355901063)) (node (lf 11745452171) (lf 1008901983707070510) (lf 11745452171) (lf 11745452171)) (node (lf 13490512009) (lf 9297978763947629002798) (lf 13490512009) (lf 13490512009)) (node (lf 128108541542600) (lf 1130534359494672422) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1171471) (lf 1335440) (lf 9445804950002544263272) (lf 1171471)) (node (lf 12148170899) (lf 9297933718055750565916) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623764) (lf 112162400469046) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577896691) (lf 134150821412944) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546515) (lf 918828887084392492) (lf 10671546515) (lf 10671546515)) (node (lf 12416639157) (lf 6641602572536254922782) (lf 12416639157) (lf 12416639157)) (node (lf 778315) (lf 15033417824) (lf 778315) (lf 778315)) (node (lf 8657838145) (lf 8560262102494514708488) (lf 8657838145) (lf 8657838145))) (node (node (lf 158333969612828) (lf 14228414548) (lf 158333969612828) (lf 158333969612828)) (node (lf 12953575599) (lf 13423149128) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095064) (lf 1062934733740933134) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375405) (lf 9076870023447705403414) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 891802891542118436) (lf 1204359)) (node (lf 8412526040113757855906) (lf 774704907478728732) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441922744) (lf 7527082324569524437036) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 1130537656821645332) (lf 1990891) (lf 1990891))) (node (node (lf 11342585993) (lf 3375473) (lf 9445795916415010439224) (lf 11342585993)) (node (lf 130304812884133) (lf 105562780975168) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285601153036) (lf 8265105211006091182126) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792233005) (lf 130850138996784) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79724123619464) (lf 963859940924637212) (lf 79724123619464) (lf 79724123619464)) (node (lf 103916265447573) (lf 7084369465202851627036) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 918839885556187200) (lf 65426780905495) (lf 65426780905495)) (node (lf 65428660084791) (lf 1071986464089030764) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14563860617) (lf 1135002771931029550) (lf 14563860617) (lf 14563860617)) (node (lf 1564851) (lf 7822338308443889827870) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 85221278613512) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 6125057700878335901710) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 8781695104366632828964) (lf 11074084997)) (node (lf 127005875364007) (lf 1008893187614048286) (lf 127005875364007) (lf 127005875364007)) (node (lf 125358554316932) (lf 7527172396562072010796) (lf 125358554316932) (lf 125358554316932)) (node (lf 1941733) (lf 1130534358420930582) (lf 1941733) (lf 1941733))) (node (node (lf 42333143932933) (lf 3441021) (lf 9076870049835984470086) (lf 42333143932933)) (node (lf 34637770711055) (lf 756691609286066204) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920488879407054862) (lf 8265006135112823734324) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7449960495) (lf 1130534360702631992) (lf 7449960495) (lf 7449960495))) (node (node (lf 46732801187861) (lf 900806791725080606) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508531) (lf 900805695837372444) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061571222) (lf 123158724870216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 1153059509825962102) (lf 2056427) (lf 2056427))) (node (node (lf 221195) (lf 1135007172595253302) (lf 221195) (lf 221195)) (node (lf 4094074925) (lf 900814494748966956) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 738675560435449868) (lf 16980353237) (lf 16980353237)) (node (lf 3260687) (lf 1071934784022380558) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2617434119) (lf 3391829) (lf 972886377069330480) (lf 2617434119)) (node (lf 828755251310133384) (lf 918828891647868972) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874311) (lf 9298167914032467279916) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 91269867372582) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479126669) (lf 94567664214060) (lf 1108019656671526992) (lf 112710479126669)) (node (lf 1071952929991475342) (lf 11275567132) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150867) (lf 138550545711156) (lf 14430150867) (lf 14430150867)) (node (lf 7315726417) (lf 1130538759688732742) (lf 7315726417) (lf 7315726417))) (node (node (lf 14295408773) (lf 123156577935456) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 1008892086894460956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509769) (lf 963886876946251860) (lf 123709622509769) (lf 123709622509769)) (node (lf 115457138711704186097745982) (lf 7969885227341442498568) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 2080563215) (lf 13423108168) (lf 2080563215) (lf 2080563215)) (node (lf 1564735) (lf 1008905283852566580) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 738675560569667598) (lf 15101321431) (lf 15101321431)) (node (lf 3244321) (lf 891795194289455126) (lf 3244321) (lf 3244321)))) (node (node (node (lf 145136138895364) (lf 3490139) (lf 1071986461069115440) (lf 145136138895364)) (node (lf 26941055131661) (lf 900818891184865332) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638143177) (lf 7822284274044454305838) (lf 15638143177) (lf 15638143177)) (node (lf 128108541313192) (lf 1130538757541249062) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3154370575) (lf 734173611149213724) (lf 9445804952201567518828) (lf 3154370575)) (node (lf 8929043885775664726162) (lf 7379481341585722294300) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443416787) (lf 9298122883533751631926) (lf 16443416787) (lf 16443416787)) (node (lf 16577880243) (lf 138005219033168) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282224791) (lf 1008900880973979692) (lf 12282224791) (lf 12282224791)) (node (lf 106115288703145) (lf 8264925058224903012382) (lf 106115288703145) (lf 106115288703145)) (node (lf 614427) (lf 10402881584) (lf 614427) (lf 614427)) (node (lf 141304157438144) (lf 9003074032256896827400) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 319523) (lf 14362632278) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 112161461354572) (lf 12819226783) (lf 12819226783)) (node (lf 140752589652184) (lf 1130538755930636302) (lf 140752589652184) (lf 140752589652184)) (node (lf 3506477) (lf 7305658340891777351716) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 90117) (lf 3506479) (lf 972867685371478052) (lf 90117)) (node (lf 1400995) (lf 15033172035) (lf 1400995) (lf 1400995)) (node (lf 4362543153) (lf 15033761888) (lf 4362543153) (lf 4362543153)) (node (lf 942183) (lf 1130494775867523092) (lf 942183) (lf 942183))) (node (node (lf 145140366778372) (lf 3490145) (lf 1153052355081388080) (lf 145140366778372)) (node (lf 59926672416805) (lf 900819990696493110) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 864786794422992942) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 108862053597232) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387271) (lf 783715955829489692) (lf 9445840982098098176110) (lf 96216999387271)) (node (lf 29140480991253) (lf 95667980976156) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443482325) (lf 138550679928886) (lf 16443482325) (lf 16443482325)) (node (lf 68727329169461) (lf 1130534362850115672) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532435) (lf 810743601377476654) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 98966650126366) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 698139315229851656) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 9445804897225986129928) (lf 3187075) (lf 3187075)))) (node (node (node (lf 729663413244969092) (lf 3440955) (lf 9076689887159191650340) (lf 729663413244969092)) (node (lf 30239724199943) (lf 1008892088102420508) (lf 30239724199943) (lf 30239724199943)) (node (lf 14295867593) (lf 7084369473998944649260) (lf 14295867593) (lf 14295867593)) (node (lf 7315726437) (lf 137998776008726) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 3342709) (lf 1062958370958999622) (lf 1006739467)) (node (lf 1062944631225090188) (lf 1008918476381487180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906480269) (lf 9298167915131978907694) (lf 15906480269) (lf 15906480269)) (node (lf 139104127393965) (lf 135250333057072) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731932296) (lf 1134992876326379548) (lf 9731932296) (lf 9731932296)) (node (lf 134702859460773) (lf 100066027552796) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748119) (lf 117660629778496) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805928259798) (lf 1108015261108060268) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 14564139145) (lf 918833285130903604) (lf 14564139145) (lf 14564139145)) (node (lf 1466523) (lf 116558836432926) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 1062934733338279944) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 7969732108252646506510) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 9445831934216913190948) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 105564391735360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839052807) (lf 112161729380396) (lf 5839052807) (lf 5839052807)) (node (lf 1892455) (lf 90170355744804) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121271134789636) (lf 3383707) (lf 1108004263508508752) (lf 9887797121271134789636)) (node (lf 91277957943850287122169870) (lf 8264852999531353325596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 663629) (lf 112162266251316) (lf 663629) (lf 663629)) (node (lf 16040935598) (lf 138001997496390) (lf 16040935598) (lf 16040935598))) (node (node (lf 10182981059645553156100) (lf 1008893184392585246) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 65424633258023) (lf 918820094346887196) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348821) (lf 954875279644983372) (lf 53332287348821) (lf 53332287348821)) (node (lf 114852565098911132447113276) (lf 738665108900970504) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286173) (lf 954868679756505152) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 1135001675372658732) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 85221547048972) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 6789140490831622602772) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 127550328799280) (lf 10134560903)) (node (lf 1044936279962452104) (lf 94567664697388) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333810761) (lf 8264952088618760306734) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 91269867634726) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552966797) (lf 105562780491840) (lf 9445795934007196483672) (lf 112711552966797)) (node (lf 4362477615) (lf 7084324429206577840156) (lf 4362477615) (lf 4362477615)) (node (lf 64327403610195) (lf 8265006136212335362102) (lf 64327403610195) (lf 64327403610195)) (node (lf 7047094321) (lf 138004279394384) (lf 7047094321) (lf 7047094321))) (node (node (lf 30238650327059) (lf 810742501865848876) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 783718704742776862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 1135023662786642004) (lf 14564368585) (lf 14564368585)) (node (lf 70927023841345) (lf 9445624753240890982408) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 999903581552459926) (lf 963882476215304259) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 12215189558) (lf 4228309039) (lf 4228309039)) (node (lf 6510321745) (lf 1130504671069667342) (lf 6510321745) (lf 6510321745)) (node (lf 3260709) (lf 891795194960723990) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3375413) (lf 1098968476816900132) (lf 155659)) (node (lf 10773132750418740527108) (lf 16912449603) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 96718788228421268288241712) (lf 1376382) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892581) (lf 1130512368053829652) (lf 1892581) (lf 1892581))) (node (node (lf 11342520455) (lf 3309923) (lf 1044936275599687736) (lf 11342520455)) (node (lf 90671650296583557193433100) (lf 900825488254632000) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128656552321162) (lf 7896125293534955274286) (lf 128656552321162) (lf 128656552321162)) (node (lf 1941613) (lf 118757658394672) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 819744752848519196) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987297813) (lf 7379508363183486566428) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 7896107289032050409536) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 1130533264412213352) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782210711) (lf 918829986596020270) (lf 118209782210711) (lf 118209782210711)) (node (lf 417835) (lf 7527136360068471586846) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 1130494775062216712) (lf 2056415) (lf 2056415)) (node (lf 3260675) (lf 76971183046668) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 1071946878650286116) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 774706006990356510) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15369576581) (lf 7379562415175108132908) (lf 15369576581) (lf 15369576581)) (node (lf 7315693605) (lf 85222218137622) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 3342711) (lf 8560262136579375169606) (lf 13624254603)) (node (lf 26941189349415) (lf 14228258900) (lf 26941189349415) (lf 26941189349415)) (node (lf 7449747527) (lf 1135002772065714222) (lf 7449747527) (lf 7449747527)) (node (lf 1135037413930401964) (lf 140754333728816) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12013707411) (lf 92369916772382) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 7822284264148849655836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 1008911878103760960) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805122822326) (lf 1108016358136594459) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 972878684649324680) (lf 864791194952532022) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 2056347) (lf 963857190132301854) (lf 2056347) (lf 2056347)) (node (lf 6241755165) (lf 1107970729612066824) (lf 6241755165) (lf 6241755165)) (node (lf 3391755) (lf 8781397854696597929998) (lf 3391755) (lf 3391755)))) (node (node (node (lf 1006706695) (lf 3490125) (lf 9003074048749571244070) (lf 1006706695)) (node (lf 101716168335497) (lf 1376400) (lf 101716168335497) (lf 101716168335497)) (node (lf 126458200129735) (lf 8265096202707324796972) (lf 126458200129735) (lf 126458200129735)) (node (lf 7449927751) (lf 90170356006948) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049483) (lf 3506559) (lf 1108013059601662032) (lf 95118293049483)) (node (lf 131403384971431) (lf 783718704608559132) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 954862085505450036) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449976913) (lf 1130531063107223622) (lf 7449976913) (lf 7449976913))) (node (node (lf 99516339626131) (lf 89620801896478) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 954848891365916700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054346977364) (lf 9298167931624653324364) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9445872513900345000124) (lf 891787497708060680) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572181645) (lf 12885450816) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980123837) (lf 900815594260594734) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 1062934733606715404) (lf 6510338079) (lf 6510338079)) (node (lf 3473693) (lf 1107966880113098772) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3178841) (lf 140746078945328) (lf 11208351879)) (node (lf 11745468587) (lf 918829991159496750) (lf 11745468587) (lf 11745468587)) (node (lf 12101460473106039095304) (lf 7896026214343152943150) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1621353597059760200) (lf 1130531060959739942) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7527046286980976582794) (lf 117657408552995) (lf 9076861061328427384936) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 7895981168451274506268) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262711230546) (lf 109963377180726) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13577380159482652917808) (lf 130852286480464) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 10256777031044682629126) (lf 864785697394393132) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 171528109367350) (lf 1008898686111711262) (lf 171528109367350) (lf 171528109367350)) (node (lf 761939) (lf 14362329174) (lf 761939) (lf 761939)) (node (lf 8658067553) (lf 1071931485487497224) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509813789) (lf 112158642372675) (lf 6509813789) (lf 6509813789)) (node (lf 8523341871) (lf 12886278208) (lf 8523341871) (lf 8523341871)) (node (lf 106390194929471084095537232) (lf 972862741193359374) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3260711) (lf 8560262110191096102934) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 828752496758816804) (lf 1204357)) (node (lf 95119098552453) (lf 138546921832515) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231151800) (lf 8264925065921484406828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 1130531059751780372) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499205) (lf 3309929) (lf 8781695115361749106744) (lf 110510650499205)) (node (lf 95119232770189) (lf 1008911879311720512) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249052440094493458444) (lf 116559910174766) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8389501005) (lf 129752774836272) (lf 8389501005) (lf 8389501005))) (node (node (lf 783713206245908614) (lf 900805692213452828) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 99517816152213) (lf 98966515908636) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 7896125303430559924288) (lf 65426915254295) (lf 65426915254295)) (node (lf 1103514964915290292) (lf 1108013062084804712) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12416376981) (lf 1008901980485607470) (lf 12416376981) (lf 12416376981)) (node (lf 1548459) (lf 105563719991326) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 137997836484616) (lf 2056395) (lf 2056395)) (node (lf 3457285) (lf 9445804899425009385484) (lf 3457285) (lf 3457285)))) (node (node (node (lf 9592469058911473827845) (lf 3522881) (lf 8560262117887677497380) (lf 9592469058911473827845)) (node (lf 127005338443943) (lf 900806796556959774) (lf 127005338443943) (lf 127005338443943)) (node (lf 116561924391044) (lf 8265006130714777223212) (lf 116561924391044) (lf 116561924391044)) (node (lf 1908965) (lf 1130531059885998102) (lf 1908965) (lf 1908965))) (node (node (lf 1155085) (lf 3375485) (lf 9076843028238220197958) (lf 1155085)) (node (lf 61026184060967) (lf 16912613500) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449665551) (lf 100067638165556) (lf 7449665551) (lf 7449665551)) (node (lf 1040495) (lf 1130522266074546232) (lf 1040495) (lf 1040495))) (node (node (lf 7748434236364146507923) (lf 819741998096760862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 9298023790048298139676) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 112163608428616) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 1153059509289091182) (lf 1040507) (lf 1040507))) (node (node (lf 237595) (lf 1008906378532118582) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 138549069316126) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 698136016963354636) (lf 16980386013) (lf 16980386013)) (node (lf 3244301) (lf 8781478919489890746382) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3490127) (lf 1062950674377408560) (lf 1543626759)) (node (lf 128105521160357) (lf 810742500590780460) (lf 128105521160357) (lf 128105521160357)) (node (lf 126458200121478) (lf 9298122878036193493036) (lf 126458200121478) (lf 126458200121478)) (node (lf 6912794663) (lf 1062939682415673380) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 86871082819614) (lf 1153051255569743952) (lf 95117487743109)) (node (lf 131404458745999) (lf 918826693429919772) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 123157382692916) (lf 5839167571) (lf 5839167571)) (node (lf 7449944113) (lf 1130534361642156102) (lf 7449944113) (lf 7449944113))) (node (node (lf 12147990677) (lf 105564391891008) (lf 12147990677) (lf 12147990677)) (node (lf 135802102669463) (lf 963856090620674076) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509781) (lf 1135019264740130892) (lf 123709622509781) (lf 123709622509781)) (node (lf 115457138711704186634747998) (lf 1107960283043069960) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 990895282651873420) (lf 105561572532288) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 11678318638) (lf 12684992669) (lf 12684992669)) (node (lf 1040479) (lf 1130538755796418572) (lf 1040479) (lf 1040479)) (node (lf 3490079) (lf 7305649325995941199894) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 1062977062656868400) (lf 13356032135)) (node (lf 15772016811) (lf 11678122030) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 819750798149206062) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108541542568) (lf 1098969578946330662) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 25840603750411) (lf 1179715) (lf 9445831971600308535400) (lf 25840603750411)) (node (lf 12282388627) (lf 774704906270769180) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879316) (lf 116560447045686) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662547) (lf 138005084799056) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159251) (lf 954857689941966892) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 7084324430306089467934) (lf 106115288719529) (lf 106115288719529)) (node (lf 778267) (lf 1135030259856408672) (lf 778267) (lf 778267)) (node (lf 141304224555201) (lf 8781623031379431981064) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 158336117096476) (lf 14227767363) (lf 158336117096476) (lf 158336117096476)) (node (lf 12953575583) (lf 1008918477992099916) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942040) (lf 1071941932995690510) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391789) (lf 9445804904922567524374) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 7969885242734605287460) (lf 1335431)) (node (lf 8412490009117514285188) (lf 783712106733486108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441906360) (lf 8264952087519248678956) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925283) (lf 1130538756333289492) (lf 1925283) (lf 1925283))) (node (node (lf 13490069641) (lf 3408241) (lf 9445804923614265196600) (lf 13490069641)) (node (lf 130303739076749) (lf 963880281084444744) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285802504204) (lf 117659421818926) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104127639757) (lf 138004682096688) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 79724123619464) (lf 963856087936163868) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973625493) (lf 7527091322972686172188) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 7896161332227578953792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975031351) (lf 1130534364192292972) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14564139159) (lf 95668451393582) (lf 14564139159) (lf 14564139159)) (node (lf 1564843) (lf 8265060166213724373022) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 137997836746760) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 738668407435853838) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122437) (lf 3260743) (lf 9003074047650059616292) (lf 1122437)) (node (lf 6715398561535624495238) (lf 10604380190) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 7822320301741961707564) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1130537656955863062) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 3473789) (lf 9445840960107865620550) (lf 42334217805837)) (node (lf 61026049777679) (lf 6346391615862070296604) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879407022094) (lf 105565196386356) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 8523735087) (lf 1130537659237564472) (lf 8523735087) (lf 8523735087))) (node (node (lf 46732801122309) (lf 918821190502998046) (lf 46732801122309) (lf 46732801122309)) (node (lf 31339772698647) (lf 7822338307344378200092) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 138551887888456) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 8781289765007005958152) (lf 2072701) (lf 2072701))) (node (node (lf 1286299) (lf 1135007169977540662) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 918828893258481708) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 747682759690207244) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 1107963581578215438) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764917767) (lf 3424597) (lf 1071965570347876400) (lf 4764917767)) (node (lf 1044936279962468516) (lf 954857688666898476) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120453641) (lf 1008900882987483180) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 137999849750566) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552868493) (lf 95668451541038) (lf 1153056753127964752) (lf 112711552868493)) (node (lf 1071961176664260750) (lf 1134999475544096796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 12080627764) (lf 14295916691) (lf 14295916691)) (node (lf 7315726385) (lf 1153059506604736582) (lf 7315726385) (lf 7315726385))) (node (node (lf 14295670933) (lf 1376419) (lf 14295670933) (lf 14295670933)) (node (lf 9076653869361651925158) (lf 138548935098396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 123159530176596) (lf 15101272279) (lf 15101272279)) (node (lf 115457101795695841518534718) (lf 8560181037701221892104) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572064459407374) (lf 13422362691) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 12080971828) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 747682759824424974) (lf 15101321375) (lf 15101321375)) (node (lf 3277089) (lf 972859988790083606) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188989884648439812) (lf 3539291) (lf 1099008059235991600) (lf 1188989884648439812)) (node (lf 59926672416811) (lf 918833289694380084) (lf 59926672416811) (lf 59926672416811)) (node (lf 14564270217) (lf 7896071250339426730030) (lf 14564270217) (lf 14564270217)) (node (lf 128108407095464) (lf 1153012774474874918) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 9961448981879698046982) (lf 711654507528044572) (lf 9076897092324469669996) (lf 9961448981879698046982)) (node (lf 1482805) (lf 7527055294175667142684) (lf 1482805) (lf 1482805)) (node (lf 14295916693) (lf 963870384271835190) (lf 14295916693) (lf 14295916693)) (node (lf 16309182643) (lf 140754333728848) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429708439) (lf 11544059948) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 95668115193886) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608356753915930) (lf 129752774959212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304157438144) (lf 9076861008551869251592) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 352291) (lf 14362001475) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 14228455508) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 1153059502846640142) (lf 843877) (lf 843877)) (node (lf 3522861) (lf 747687703466000420) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 155653) (lf 3522863) (lf 1044925280483147812) (lf 155653)) (node (lf 1466531) (lf 1135030259721961539) (lf 1466531) (lf 1466531)) (node (lf 70922862534705) (lf 1135030262674980960) (lf 70922862534705) (lf 70922862534705)) (node (lf 843843) (lf 85222083657748) (lf 843843) (lf 843843))) (node (node (lf 9731907719) (lf 3514795) (lf 1108019656671526960) (lf 9731907719)) (node (lf 33538393350157) (lf 954863186225037366) (lf 33538393350157) (lf 33538393350157)) (node (lf 630859) (lf 7896107279136445759534) (lf 630859) (lf 630859)) (node (lf 15906726059) (lf 138001997414448) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938927759) (lf 783712101566103580) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638464533) (lf 9297942725255005323292) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832803989) (lf 12214845494) (lf 14832803989) (lf 14832803989)) (node (lf 13724904574675183108148) (lf 1130538760896692312) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782145171) (lf 810743594935025710) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 9297969747952281223198) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 698140414741495816) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 9445840926023005159432) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3473723) (lf 972867685371740196) (lf 1089541)) (node (lf 10846928735012479320070) (lf 10470162460) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758963845) (lf 7896026213243641315372) (lf 13758963845) (lf 13758963845)) (node (lf 7852597349) (lf 1130504671606538262) (lf 7852597349) (lf 7852597349))) (node (node (lf 80396297311661228071944203) (lf 3162487) (lf 1071965570347958342) (lf 80396297311661228071944203)) (node (lf 1062952877763674252) (lf 13691387980) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464460) (lf 1008901982499110958) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135037413930598604) (lf 135248185573424) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1204243) (lf 85770362970140) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 819740902544556060) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653084887) (lf 963875881829974080) (lf 135804653084887) (lf 135804653084887)) (node (lf 135805928259766) (lf 1108015258960576620) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 101165137297544) (lf 1008905279020490804) (lf 101165137297544) (lf 101165137297544)) (node (lf 2056371) (lf 9298113863140357341214) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 1071941932593037320) (lf 8389369941) (lf 8389369941)) (node (lf 3260681) (lf 8560027918612425900046) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3391821) (lf 1098969576328527910) (lf 1220741)) (node (lf 101716168335525) (lf 109962438246472) (lf 101716168335525) (lf 101716168335525)) (node (lf 98531217821732469624815622) (lf 9298077842039919706156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 137999715532836) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321394720907) (lf 3408255) (lf 1153040260453302352) (lf 86321394720907)) (node (lf 91277957943850287122137102) (lf 86871887822876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223433) (lf 9298077846437966217268) (lf 6510223433) (lf 6510223433)) (node (lf 16040902830) (lf 972886381565771846) (lf 16040902830) (lf 16040902830))) (node (node (lf 10537312403) (lf 10940039198) (lf 10537312403) (lf 10537312403)) (node (lf 65424633159703) (lf 7896161312436369653788) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 117661435084876) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304224719085) (lf 738665111048454152) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946329101) (lf 1008911880586788928) (lf 1946329101) (lf 1946329101)) (node (lf 12953559221) (lf 94569275310124) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 972862741059141644) (lf 6510338135) (lf 6510338135)) (node (lf 3326231) (lf 7305649324896429572116) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 129749620490288) (lf 11208302727)) (node (lf 1400875) (lf 819750799357165614) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 98967723868206) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 137999850012710) (lf 16577781927) (lf 16577781927))) (node (node (lf 6346382602072256233604) (lf 109960827043907) (lf 9076870059731589120088) (lf 6346382602072256233604)) (node (lf 4362477613) (lf 7379472334386467536924) (lf 4362477613) (lf 4362477613)) (node (lf 64327135158293) (lf 105565330604086) (lf 64327135158293) (lf 64327135158293)) (node (lf 8657707057) (lf 129752774836304) (lf 8657707057) (lf 8657707057))) (node (node (lf 47832446984211) (lf 810742495423397932) (lf 47832446984211) (lf 47832446984211)) (node (lf 1515577) (lf 864783498035593246) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 123159664394326) (lf 15101272265) (lf 15101272265)) (node (lf 8658083937) (lf 972852292208951304) (lf 8658083937) (lf 8658083937))) (node (node (lf 999903581552459918) (lf 1008918473160097859) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 900825489865244736) (lf 4228309023) (lf 4228309023)) (node (lf 6510288977) (lf 891797947900542990) (lf 6510288977) (lf 6510288977)) (node (lf 3309861) (lf 8560181045397803286550) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 1107975676205858852) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 1032227) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197744825) (lf 138549740421244) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 85222083919892) (lf 1925349) (lf 1925349))) (node (node (lf 13490004103) (lf 3178857) (lf 1062950674377605176) (lf 13490004103)) (node (lf 90673421238059478307651620) (lf 918839886764146752) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 8265060175009817395246) (lf 1679437) (lf 1679437)) (node (lf 7315742797) (lf 138003205521456) (lf 7315742797) (lf 7315742797))) (node (node (lf 711647915559436422) (lf 864776894657355804) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593337364) (lf 7527082315773431414812) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 109964048269376) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135041812513980628) (lf 1071984265065775208) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118209782145159) (lf 954858784151855150) (lf 118209782145159) (lf 118209782145159)) (node (lf 94905178124558540946620442) (lf 7822284265248361283614) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 74770012135432) (lf 1826971) (lf 1826971)) (node (lf 3285391) (lf 1062926485121794060) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 1098968476817162276) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 783713206245113886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369674957) (lf 7527136367765052981292) (lf 15369674957) (lf 15369674957)) (node (lf 7852564517) (lf 137998776270870) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3449251) (lf 8781623065464292442182) (lf 11476787339)) (node (lf 61026184060971) (lf 116557897252948) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436399631) (lf 7084369478396991160372) (lf 5436399631) (lf 5436399631)) (node (lf 9298226494919463764140) (lf 1130512370469748792) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013723795) (lf 774706001822973982) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 7896071240443822080028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 138551351017536) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 1108016360619688046) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118759605059720) (lf 900819985864613942) (lf 118759605059720) (lf 118759605059720)) (node (lf 9224227824150015983770) (lf 123155906297886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 1130538755527983112) (lf 8389369885) (lf 8389369885)) (node (lf 3490059) (lf 9445480641351349747726) (lf 3490059) (lf 3490059)))) (node (node (node (lf 1543577607) (lf 3359055) (lf 9076861025044543668262) (lf 1543577607)) (node (lf 128105521160359) (lf 138549740568700) (lf 128105521160359) (lf 128105521160359)) (node (lf 117661167575174) (lf 116559775957036) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449927719) (lf 137999715794980) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093899) (lf 3539327) (lf 1071986461069115472) (lf 112710479093899)) (node (lf 105015105872015) (lf 819747501627588636) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448841) (lf 8265105214304626065460) (lf 5436448841) (lf 5436448841)) (node (lf 7449976881) (lf 1062958374113345606) (lf 7449976881) (lf 7449976881))) (node (node (lf 117108525670547) (lf 86869874860062) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 8265105201110486532124) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549287205854937160) (lf 1008918475173527628) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 9445872513899808129212) (lf 74772159791112) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 846763051944411276) (lf 1135012670153392192) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 918829992770109486) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 1071941932861472780) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 9076861015148939018260) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3277145) (lf 1071975465952673840) (lf 13355835527)) (node (lf 11611234443) (lf 954858788178526254) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 8264961095818015064110) (lf 14564270279) (lf 14564270279)) (node (lf 128108608430249) (lf 1062940781927301158) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7527046286980775231620) (lf 117657408553027) (lf 9445795942803289505896) (lf 7527046286980775231620)) (node (lf 3557187603) (lf 8264916049926136627228) (lf 3557187603) (lf 3557187603)) (node (lf 12544200349672429731860) (lf 900819989488533558) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1990771) (lf 130850138996816) (lf 1990771) (lf 1990771))) (node (node (lf 10256777044238822162438) (lf 864785690951942188) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 171528109367348) (lf 11275583518) (lf 171528109367348) (lf 171528109367348)) (node (lf 761931) (lf 1135024762298269782) (lf 761931) (lf 761931)) (node (lf 8658067521) (lf 1107960283043332104) (lf 8658067521) (lf 8658067521))) (node (node (lf 6510092319) (lf 963886874261880899) (lf 6510092319) (lf 6510092319)) (node (lf 8523341855) (lf 105564391587904) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490649) (lf 1044920335231418382) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309863) (lf 9076843001849941131286) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 9002839860469435924516) (lf 1335429)) (node (lf 99517145063557) (lf 711654512695427100) (lf 99517145063557) (lf 99517145063557)) (node (lf 1153027620231151800) (lf 95669054717996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1062934734143586324) (lf 1990887) (lf 1990887))) (node (node (lf 11342520453) (lf 3342697) (lf 8781713129760258621496) (lf 11342520453)) (node (lf 130303739125901) (lf 12886081600) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124497688531386380) (lf 9298113871936450363438) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389500973) (lf 138004547862576) (lf 8389500973) (lf 8389500973))) (node (node (lf 783713206178758790) (lf 918823944650850332) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573477) (lf 9297969746852769595420) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003847) (lf 8265060184905422045248) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135041811574325428) (lf 1130538761970434152) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14563860629) (lf 11678277678) (lf 14563860629) (lf 14563860629)) (node (lf 1548443) (lf 9298023791147809767454) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 891797947497889800) (lf 1663131) (lf 1663131)) (node (lf 3482023) (lf 6051198666989325418510) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 8707836070477622345764) (lf 9463472261)) (node (lf 100616656707719) (lf 918821195066474526) (lf 100616656707719) (lf 100616656707719)) (node (lf 125358017413252) (lf 105564659515436) (lf 125358017413252) (lf 125358017413252)) (node (lf 15638241445) (lf 1062934734277804054) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143932939) (lf 3391869) (lf 9076861042636729712710) (lf 42333143932939)) (node (lf 61026184060943) (lf 1179774) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920488879407054918) (lf 7527136372163099492404) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8523735087) (lf 1130531062167699512) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220629) (lf 864780749256523806) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 864776898818342940) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 116561655005256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 1130538762775740532) (lf 2072827) (lf 2072827))) (node (node (lf 253979) (lf 12215148598) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 10604232734) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 698139315498287116) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 891790796914212878) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617368583) (lf 3539279) (lf 1153022668266995760) (lf 2617368583)) (node (lf 128104447385737) (lf 864785696119324716) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 963864886713696300) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1071946881670430756) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787525) (lf 11275624592) (lf 1108016358136594512) (lf 112709673787525)) (node (lf 855780147877691534) (lf 963862689703706652) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7718215763) (lf 9298167918430513791028) (lf 7718215763) (lf 7718215763)) (node (lf 8657952817) (lf 1130537660177088582) (lf 8657952817) (lf 8657952817))) (node (node (lf 14295474325) (lf 109962438402120) (lf 14295474325) (lf 14295474325)) (node (lf 135801968418967) (lf 123155772080156) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441764553) (lf 117661971955796) (lf 119311441764553) (lf 119311441764553)) (node (lf 115457138711704186634747966) (lf 1152996279987863560) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8117414155484147122316) (lf 918844280247222339) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091053) (lf 819754099502661684) (lf 16980091053) (lf 16980091053)) (node (lf 778271) (lf 698140415144149006) (lf 778271) (lf 778271)) (node (lf 3178785) (lf 738672807629848598) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 1071984262045827120) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 95667176325166) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 7379562416274619760686) (lf 119310502125705) (lf 119310502125705)) (node (lf 1049465172316979368) (lf 1130537658029604902) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2080497675) (lf 138548129792067) (lf 9003083094431732973676) (lf 2080497675)) (node (lf 16308953267) (lf 6715398554930970476572) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262711230484) (lf 9298113876334496874550) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16443662515) (lf 135247849717787) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642899) (lf 954857684640227372) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 8264916051025648255006) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 16912466044) (lf 680011) (lf 680011)) (node (lf 17249042656) (lf 9445705818034183798792) (lf 17249042656) (lf 17249042656))) (node (node (lf 158336117375006) (lf 1135023662652096579) (lf 158336117375006) (lf 158336117375006)) (node (lf 12819292335) (lf 13691584588) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668572) (lf 1130534357884059662) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440941) (lf 747687701318516772) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204363) (lf 3309881) (lf 8560181053094384680996) (lf 1204363)) (node (lf 8412526037914533249156) (lf 864776900026302492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 98967589650476) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1153059503249293332) (lf 1990819) (lf 1990819))) (node (node (lf 110512261177481) (lf 3457393) (lf 9445840952411284226104) (lf 110512261177481)) (node (lf 130304812884109) (lf 1008916277358231624) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480331) (lf 9298122879135705120814) (lf 15906480331) (lf 15906480331)) (node (lf 139104127639725) (lf 134150821412912) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 79724123619464) (lf 1008895937198424092) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025317) (lf 7822239228152575868956) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 116561118134336) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798732086116386258998) (lf 1099008061853302892) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12416360585) (lf 95665967882286) (lf 12416360585) (lf 12416360585)) (node (lf 1564827) (lf 112160789856286) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 972862740790706184) (lf 6510321741) (lf 6510321741)) (node (lf 3424519) (lf 6789140487533087719438) (lf 3424519) (lf 3424519)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 9076861023945032040484) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 86871083302942) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5839069255) (lf 109962706092076) (lf 5839069255) (lf 5839069255)) (node (lf 2007269) (lf 1130538756467507222) (lf 2007269) (lf 2007269))) (node (node (lf 9887652997285959254020) (lf 3506557) (lf 1044953867785797712) (lf 9887652997285959254020)) (node (lf 91276186993368266130636814) (lf 7526983236581629083676) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322920488879004368910) (lf 9298023803242437673012) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16040935654) (lf 1130538758749208632) (lf 16040935654) (lf 16040935654))) (node (node (lf 10182836931262867980292) (lf 954849988058832926) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424767508519) (lf 7896125283639350624284) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 13422805064) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658419772) (lf 8781316786604770230280) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1302683) (lf 100064014393398) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 963864889532268588) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 85221546786828) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 9076861011850404134926) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3473749) (lf 1107994367903711280) (lf 4765048839)) (node (lf 1044928033423917192) (lf 1008900884195442732) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745223) (lf 138550008840236) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 1130504672680280102) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 95667175841838) (lf 8781695132953935151192) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 92369446748188) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 1135006070600597556) (lf 14430134419) (lf 14430134419)) (node (lf 7315529777) (lf 118757658394704) (lf 7315529777) (lf 7315529777))) (node (node (lf 99516339626117) (lf 11275624574) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 10470015004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384969) (lf 1008922873220038740) (lf 14564384969) (lf 14564384969)) (node (lf 2105473) (lf 8707754990291166740488) (lf 2105473) (lf 2105473))) (node (node (lf 105014031999119) (lf 1135017065582231619) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 900819992307105846) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 85221681004558) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 1098960780235505686) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188989884648439812) (lf 3318163) (lf 1108015258624950320) (lf 1188989884648439812)) (node (lf 24741897609229) (lf 12080775220) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012041) (lf 8265006131814288850990) (lf 15638012041) (lf 15638012041)) (node (lf 1925227) (lf 1153059504457252902) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365067) (lf 92369916755996) (lf 9445831973799331790956) (lf 87420906365067)) (node (lf 31339638579237) (lf 7822203199355556839452) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443449557) (lf 123157516910646) (lf 16443449557) (lf 16443449557)) (node (lf 9224480056519836713138) (lf 1044953871208480856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 11543273516) (lf 12282159239) (lf 12282159239)) (node (lf 12416622761) (lf 7084360459103108497438) (lf 12416622761) (lf 12416622761)) (node (lf 1827037) (lf 130852286586990) (lf 1827037) (lf 1827037)) (node (lf 17248813248) (lf 9445795890026731372552) (lf 17248813248) (lf 17248813248))) (node (node (lf 417827) (lf 1135024762163740739) (lf 417827) (lf 417827)) (node (lf 35738222010417) (lf 14362673238) (lf 35738222010417) (lf 35738222010417)) (node (lf 942181) (lf 1130485979774369812) (lf 942181) (lf 942181)) (node (lf 3359023) (lf 828752495148138532) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 1062939679261065252) (lf 90119)) (node (lf 1351717) (lf 123153758814275) (lf 1351717) (lf 1351717)) (node (lf 8657575993) (lf 123156577632352) (lf 8657575993) (lf 8657575993)) (node (lf 843811) (lf 1130504671472320532) (lf 843811) (lf 843811))) (node (node (lf 92918464454791) (lf 3539297) (lf 1153055653616320560) (lf 92918464454791)) (node (lf 59926672416781) (lf 1008906381753581622) (lf 59926672416781) (lf 59926672416781)) (node (lf 614411) (lf 109962840309806) (lf 614411) (lf 614411)) (node (lf 16040943819) (lf 10402529328) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911371) (lf 810737553593761820) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 783712105525526556) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443416725) (lf 1135007170112225334) (lf 16443416725) (lf 16443416725)) (node (lf 139104664576213) (lf 1153059507812696152) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615985488007) (lf 864786796906020910) (lf 100615985488007) (lf 100615985488007)) (node (lf 516139) (lf 810734802801426462) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 738675560167014408) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 738667307924226060) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3506491) (lf 1044925280483409956) (lf 872488965)) (node (lf 10847144912193109418018) (lf 85771571675164) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15369674953) (lf 8264961094718503436332) (lf 15369674953) (lf 15369674953)) (node (lf 7047258149) (lf 891797948437413910) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 3252619) (lf 1107994367903793222) (lf 9597722763)) (node (lf 1062952877763625100) (lf 1135019265948090444) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436432455) (lf 138550143057966) (lf 5436432455) (lf 5436432455)) (node (lf 1135037413930598572) (lf 138005219033136) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1543675923) (lf 89620667678748) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 7379562406379015110684) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 123158187999296) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805928128694) (lf 1130538762238869612) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118757323341960) (lf 12080930868) (lf 118757323341960) (lf 118757323341960)) (node (lf 1400987) (lf 117658348077086) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 1130534357481406472) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 8781388847497343172622) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1351813) (lf 3440973) (lf 1107976775717486630) (lf 1351813)) (node (lf 92919941079177) (lf 112161461502028) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023060679) (lf 918828890439909420) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 891802896575283236) (lf 7047274567) (lf 7047274567))) (node (node (lf 95117487743115) (lf 3441023) (lf 1062977062656868432) (lf 95117487743115)) (node (lf 91277957943849737030778894) (lf 9297870667660967264284) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 663625) (lf 918833288486420532) (lf 663625) (lf 663625)) (node (lf 131407344877742) (lf 1130522267014070342) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12147925139) (lf 10603749406) (lf 12147925139) (lf 12147925139)) (node (lf 93694038668630720082395158) (lf 116558702215196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348809) (lf 963882478899740748) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224653533) (lf 8781388844198808289288) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663780156267462668) (lf 1008911876090257472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 819750800967778350) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 1044920335097200652) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 738671708118220820) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3473751) (lf 130849266335792) (lf 13355786375)) (node (lf 3154485291) (lf 864786795630952494) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 7084369475098456277038) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1130522264866586662) (lf 15503777959) (lf 15503777959))) (node (node (lf 7526974222789667537028) (lf 112159850332227) (lf 9445831962804215513176) (lf 7526974222789667537028)) (node (lf 1369129474381430828) (lf 7527046286976412385308) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 64327403610133) (lf 864791192469504054) (lf 64327403610133) (lf 64327403610133)) (node (lf 13577380159482921549872) (lf 138004547862608) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 47832447049751) (lf 819749701120606252) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558581) (lf 900812295054622750) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008925627905638600) (lf 1008923972731666518) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 8658083905) (lf 1044909887320621064) (lf 8658083905) (lf 8658083905))) (node (node (lf 8191210140077751713934) (lf 13690830915) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341879) (lf 918839888374759488) (lf 8523341879) (lf 8523341879)) (node (lf 8657838169) (lf 85221681266702) (lf 8657838169) (lf 8657838169)) (node (lf 3162407) (lf 972859988790345750) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 1153011673150652452) (lf 1106053)) (node (lf 10773348927598900822020) (lf 1335422) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197728441) (lf 7084333445201925619756) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 137998642053140) (lf 1990885) (lf 1990885))) (node (node (lf 9731907717) (lf 3211625) (lf 1071957873766563896) (lf 9731907717)) (node (lf 90673421238059478307651596) (lf 954868683783176256) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 112161863598126) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742765) (lf 127553751547952) (lf 7315742765) (lf 7315742765))) (node (node (lf 783705509597364358) (lf 864780749122306076) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025196665124454420) (lf 7896017197248293535772) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426915254343) (lf 900825487046672448) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980596) (lf 1130534363923857512) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7896026205551422750854) (lf 963865983540813870) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 7896071241543333707806) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 85221278351368) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 9076861010750892507148) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 1107975676206120996) (lf 2483134469)) (node (lf 100617059377319) (lf 819742003264143390) (lf 100617059377319) (lf 100617059377319)) (node (lf 14295867525) (lf 7822284272944942678060) (lf 14295867525) (lf 14295867525)) (node (lf 15906709733) (lf 1130522263792844822) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 3187075) (lf 9445705852119044259910) (lf 13624270987)) (node (lf 34637904994343) (lf 14362476630) (lf 34637904994343) (lf 34637904994343)) (node (lf 7449747471) (lf 7896026217641687826484) (lf 7449747471) (lf 7449747471)) (node (lf 1135037413527748780) (lf 101165472284728) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161207443) (lf 783715955963707422) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 8265006121918684200988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 12885934144) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056315) (lf 1130538762373087342) (lf 2056315) (lf 2056315))) (node (node (lf 118759605043336) (lf 918834384642531382) (lf 118759605043336) (lf 118759605043336)) (node (lf 1548349) (lf 9298167906335885885470) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 1153006725885853704) (lf 15101305045) (lf 15101305045)) (node (lf 3522827) (lf 1071934784022118414) (lf 3522827) (lf 3522827)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 9445795906519405789222) (lf 2617319431)) (node (lf 128104447402121) (lf 11275468926) (lf 128104447402121) (lf 128104447402121)) (node (lf 126457260597382) (lf 954857687458938924) (lf 126457260597382) (lf 126457260597382)) (node (lf 7986798663) (lf 972867689868099620) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835723) (lf 89620667826204) (lf 1099008059235991632) (lf 112711552835723)) (node (lf 131404458746023) (lf 864783497901375516) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510223437) (lf 117659824472116) (lf 6510223437) (lf 6510223437)) (node (lf 8657952873) (lf 1071965573368102982) (lf 8657952873) (lf 8657952873))) (node (node (lf 117110136283283) (lf 94569275613228) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 117658213859356) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549291054346977352) (lf 138552156323916) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9335178535360133824700) (lf 972852292208689160) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 990878240020267148) (lf 1135012667535679552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 963865989043896366) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 1130534357749841932) (lf 8523604055) (lf 8523604055)) (node (lf 3522845) (lf 9076870022348193775636) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3342681) (lf 1108004263508508720) (lf 11208417415)) (node (lf 15772000427) (lf 963865987433283630) (lf 15772000427) (lf 15772000427)) (node (lf 15638012103) (lf 100067235512366) (lf 15638012103) (lf 15638012103)) (node (lf 128108474212521) (lf 1071947981182058534) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7527046286980976582788) (lf 123156242235488) (lf 9076870068527682142312) (lf 7527046286980976582788)) (node (lf 12282405043) (lf 94568469331996) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 7896125297933001785398) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913395) (lf 138004682096720) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256777044239291965446) (lf 918828892922937388) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115288719541) (lf 1134999475678314526) (lf 106115288719541) (lf 106115288719541)) (node (lf 761883) (lf 138553498501216) (lf 761883) (lf 761883)) (node (lf 70926889394241) (lf 1152996279988125704) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6510092317) (lf 1008922871206674499) (lf 6510092317) (lf 6510092317)) (node (lf 12953575607) (lf 963880282695057480) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474265) (lf 1130531059349127182) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326247) (lf 9076861016248450646038) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 9076626836764408348708) (lf 1138823)) (node (lf 6641602578041397330052) (lf 92369446895644) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750441922748) (lf 783720901618548780) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 1071941933398343700) (lf 1892515) (lf 1892515))) (node (node (lf 13490004101) (lf 3285391) (lf 9076861034940148318264) (lf 13490004101)) (node (lf 103915460010125) (lf 1135012668878323776) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 954858786970566702) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 130852286480432) (lf 7315497005) (lf 7315497005))) (node (node (lf 79724190736521) (lf 918820090991370268) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916265447589) (lf 810733703289798684) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 112163071557696) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 1153059508886437992) (lf 2023543) (lf 2023543))) (node (node (lf 12416376969) (lf 11677491246) (lf 12416376969) (lf 12416376969)) (node (lf 2056381) (lf 109961766567966) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 1130512367248523272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3514795) (lf 6051207674188580175886) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 8707908128071660404772) (lf 10000343173)) (node (lf 100617059360903) (lf 954849992085504030) (lf 100617059360903) (lf 100617059360903)) (node (lf 125358554284164) (lf 864785694911365164) (lf 125358554284164) (lf 125358554284164)) (node (lf 16443613413) (lf 1071941933532561430) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957888517) (lf 3416479) (lf 9445795924111591833670) (lf 24740957888517)) (node (lf 25841409253391) (lf 138548129808508) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322848423588385046542) (lf 7896071253637961613364) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 909359) (lf 1062950677531951160) (lf 909359) (lf 909359))) (node (node (lf 46731190509587) (lf 864777994370547742) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772796951) (lf 109961632350236) (lf 31339772796951) (lf 31339772796951)) (node (lf 8191327264458147414166) (lf 117661166649416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 1153059509691744372) (lf 2056435) (lf 2056435))) (node (node (lf 221203) (lf 12214362166) (lf 221203) (lf 221203)) (node (lf 8389140541) (lf 810742502201393196) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 698140415009931276) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 972855590743834638) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764852231) (lf 3375445) (lf 108857020432432) (lf 4764852231)) (node (lf 128105521160329) (lf 900814493138354220) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852103) (lf 123156845821996) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 1153059504323035172) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 94568939913260) (lf 1153052355081388112) (lf 95118293082253)) (node (lf 1071961176664260774) (lf 1008898685977493532) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704933395) (lf 1008905281033994292) (lf 5704933395) (lf 5704933395)) (node (lf 7449747505) (lf 1107994370387132486) (lf 7449747505) (lf 7449747505))) (node (node (lf 12147925125) (lf 112161461657676) (lf 12147925125) (lf 12147925125)) (node (lf 135801968320663) (lf 9298167905236374257692) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 9298122900026426048596) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634616894) (lf 891787498379329544) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1302559) (lf 954873077803057219) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 918833291304992820) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 1130485979371716622) (lf 8523603999) (lf 8523603999)) (node (lf 3211553) (lf 7305658333195195957270) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122313) (lf 3473755) (lf 1099005860212703280) (lf 1122313)) (node (lf 1417261) (lf 864790094165835828) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 7527136368864564609070) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 1107976778201088038) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3154239499) (lf 9664708675) (lf 9076870070726705397868) (lf 3154239499)) (node (lf 16308920467) (lf 7084333436405832597532) (lf 16308920467) (lf 16308920467)) (node (lf 14564368595) (lf 117659958689846) (lf 14564368595) (lf 14564368595)) (node (lf 16577880275) (lf 135250333057104) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671546503) (lf 1008900885470511148) (lf 10671546503) (lf 10671546503)) (node (lf 12416639145) (lf 94568603549726) (lf 12416639145) (lf 12416639145)) (node (lf 1007691) (lf 137999849668635) (lf 1007691) (lf 1007691)) (node (lf 17249042624) (lf 9076842994153359736840) (lf 17249042624) (lf 17249042624))) (node (node (lf 303139) (lf 116556688949315) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 1135019267558703180) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668568) (lf 1107970730014720014) (lf 140752589668568) (lf 140752589668568)) (node (lf 3457325) (lf 6789149506826970382372) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 8707755005684329529380) (lf 1335435)) (node (lf 8412526040113556504708) (lf 900805697045331996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 9297969755648862617644) (lf 614467) (lf 614467)) (node (lf 1089999768121016482) (lf 1130494776001740822) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 13490266249) (lf 3482023) (lf 972886377069412422) (lf 13490266249)) (node (lf 846771849111306380) (lf 13422952520) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871693) (lf 963865986225324078) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590605) (lf 138005084799024) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731948684) (lf 10940022812) (lf 9731948684) (lf 9731948684)) (node (lf 134702591025301) (lf 7896026204447548293148) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 954868682575216704) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798700558169410289718) (lf 1130537662727225452) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14563844233) (lf 864790095440904244) (lf 14563844233) (lf 14563844233)) (node (lf 2056383) (lf 9298077834343338311710) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 1044920334828765192) (lf 8389402717) (lf 8389402717)) (node (lf 3178761) (lf 7305649321597894688782) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 9445795905419894161444) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 94569275457580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6912811079) (lf 7822338316140471222316) (lf 6912811079) (lf 6912811079)) (node (lf 16443547813) (lf 1153059503383511062) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797121270128132100) (lf 3539325) (lf 1062968266563715152) (lf 9887797121270128132100)) (node (lf 91277957943850287122169894) (lf 7822131141761518780444) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436448841) (lf 109963242962996) (lf 5436448841) (lf 5436448841)) (node (lf 131407344877742) (lf 1153059505665212472) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10182981046450943836164) (lf 963857187447791646) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65424767508503) (lf 8265060165114212745244) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 116561923440716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 6124994647185017716744) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269907) (lf 918839888039215168) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 1008900885806055468) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 137998104920076) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 9076870019049658892302) (lf 3162391) (lf 3162391)))) (node (node (node (lf 79187223900077411688054791) (lf 3539285) (lf 1153030364848504880) (lf 79187223900077411688054791)) (node (lf 8560118005452542083208) (lf 11543904300) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964745) (lf 11543756844) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 891803996086911014) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 98965710725172) (lf 9076843038133824847960) (lf 112710479093893)) (node (lf 35737416622125) (lf 6420241642551826022428) (lf 35737416622125) (lf 35737416622125)) (node (lf 1089988771796639890) (lf 7527136373262611120182) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8657903697) (lf 138003205521488) (lf 8657903697) (lf 8657903697))) (node (node (lf 7822230220957683957892) (lf 783720904101576748) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 1134992876461064220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622493385) (lf 138552693194836) (lf 123709622493385) (lf 123709622493385)) (node (lf 8658083965) (lf 8781541966586139164680) (lf 8658083965) (lf 8658083965))) (node (node (lf 855771350710796430) (lf 109959619084355) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 963870387090407478) (lf 4362592287) (lf 4362592287)) (node (lf 123160269340830) (lf 137998239137806) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195173) (lf 1107967979624464406) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188989884648439812) (lf 3375457) (lf 1153051255569743920) (lf 1188989884648439812)) (node (lf 59926403964941) (lf 1135006071808557108) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906121) (lf 105564793733166) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 101165472088112) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387275) (lf 774708756574732316) (lf 9076897093423981297774) (lf 96216999387275)) (node (lf 31339638579221) (lf 7895990175650529263644) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564368533) (lf 9298167919530025418806) (lf 14564368533) (lf 14564368533)) (node (lf 2007157) (lf 1130531064315183192) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 1135001675037114412) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 7527082316872943042590) (lf 12953526441) (lf 12953526441)) (node (lf 1810643) (lf 698134917183275016) (lf 1810643) (lf 1810643)) (node (lf 141304157438144) (lf 9003083039456151584776) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1351843) (lf 117656200593475) (lf 1351843) (lf 1351843)) (node (lf 4362575929) (lf 1135024765116842070) (lf 4362575929) (lf 4362575929)) (node (lf 827459) (lf 738675560972320788) (lf 827459) (lf 827459)) (node (lf 3408175) (lf 891802890870849572) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p33321 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21f43d3926b809a00160b6800500fd49a632286ef0e3e499e28585190a264064812807324cb199c2368450a4c70d1492852618056009c7c4525f883a11140b5923f1075497632785190889496e91680511126496603f925790fa1e9a1b0c66300ce11421afc35f07320d8292ac05303b205aa929c6310ced472e0fb91caa4a307e4923524f85521b0a926c52908a1492e0fc8229249347e403f52478c920164115524583f2049c19d822b248705b4920c7eb247f225c3e0433180da113a196c33107220cb291ec5af247717642f8517180e645c291cc17b0bba14e291bc1550b76142291ac5270895307e1db83b10766307a919c1ff007e085a38ac703168d1c462d7855f0be11abe38a860f0e211aae357860d0d5548c645d87f7913e1fda917c7770bed1fee41a87faa45b191c335522b84ce0b0a914c641043d22d616188b5116e1ffa913c6810d7d489605380e4a4471bc438740e9814e03a42d892112415423e1fb83f9048542361fa8358a117422c84786c92119448616187332241485641588948fe748543f9420d83ee00bc144820ca443029c087521f814e042a833c129014e008a395c6f10e251c9e39386150e55418e83290670d92418a90ac8b7118905360a69214a43b080433282428bf30fc48c145f78bf215f42fb521b919a20a61c68835105148661a588c7102b22b440a52178cba1c9290ac5bb220d484e392872306ae14da0e9c1bb03a548462ed85f0a41f029c073520d838206ec073520b814e0432136c20304da008a904d1ed0101481e19e822aa40b0ac4533520387e21042900c01b0c3d47fe20e805d088947f610086610c3d47ee0fc834500f208ac8fcc6c50f3d148e097852309bd47de23e8670a3eb092c3308065047d47ce03e87df8fbe22c43d04807914e201a8f8c6c5111947be03e91ed906e47ae457879ea3d3006400e810ca3cf119c22c8d96a3cb09ac16a51e389d6478645c885b915a216a44dc7311135477e23d91dd807610da37bc61f0e6e1bdc2cb51db88f219c28ecc6550ce5475e2648ad6a3ab0f7420551d3915e20da8e8c1f704191cf6398873ca39f076451451cd8caa19c2379c7370de6165a8e5c3050c4e00c410751c986d21f9c4578816a38f1c2c3a541e7890a167424940ef82f617740f340eb81d60044077512b87ee44aa2b6c3c10d321d0224dc883110a20c20f1c1bd03c5125624a856d093547162cd85490bd5470e2d48693113547063af8d70a37f35cc695875f1a5135ce3b3876d1ae51d362de874ca37b13243b286b321ad46ee39a874b0e9a1bc431b861e883707fc01c863f063a094410e441988360e3c20c51b9808a10ca3c3c00d0f0e1e128c0c071230146de88b887ea30314cc8c051b58c6610c240dc635049219d23c6c201069e093412045038c4e083227cc4f90a06165a3c1c81710361e0c3c688a5112246ce38f85fd0cd546c63188672a35f0bd41d651a585de0d6a40cd19d103100260048001234a0da28d6c897103546ae0ff8047004546a626c8596a34f0c5419183aca34b05043dd8818a34711bc8cc51a18c72128421c4df584d60a7a3ddc8b10f7537ce6fa8df30b2d467e32080470869467645887dea3371bc439451998cb2113a8cbc12b075902c60e080b090db225c43651958cbe199c16b51938426008a891c39305b521468918850a3231a0435e518f8cce113a8c6c6650481462e10082428f9b16d43e6518987a607428c3c14902b2008a8c2c6190e1d460e13582da83a316ec0e851818cc6114a8bfc37f229d45f63338452a2d706ec8b5517b8402199c12151798792105a3d9c8a70f6545de1bf8c0aa2d306ec8b451758fe22136461884c8f7b225c3de48118de21c323ccc799102145ce39a874ca2e3199c1204861918621828b7c7c911011e563ca8850a2db22dc3f9486990c2230c4594865910a21a23c8c79110c9458e0dd9162a2d716fc8b4c3c903a5459e1e3914881c716fc07151638b82458a8b2c1bd038204328b1c3d703a5458634086a6a2bf2304374515d901e22b445c515b84d60b5a33dc6570ce119e633c860b0cf5456630a86190d79455e305860d0d7945563459148918323044618898913b1e5444e513d877e44f28a9d1171165454639985d30d661d4a8a7c3c7082145361bf8410a21f0dec887514b840608141d6514984d60a928a3c4890b2d45161c982d6a2871cd41ea86a30e9d44be398912ea2670f6c89947c9916e1f228a0d1390815203645b880c8a3f134c28f513f8d2a0a3a89ec5ad0d2a1d0289dc2ef04d60f341d65139a23220ba89bc3cf02a6441a89ac0f9146544ce175834aa2630ddc0d6512f8b5a1cfa896c15b035d44ae0de817903c544a63188670a24f18f421b46c5915e1f9a361c6c30c261b12088c111002e044a892c8cd081620ce3cc8832900b1e644025121a2421d62891c89f119144864648801913e200288fcceb06ce32fa3fec8c30ff94476094802283cb06f40f2511b89b2142244dc6e90e82226c88cc8b711691f4646187d08fa7232c44287d2a22f230c460511588220e441ad479b918223243cd8795116621443a091138ada12e2888c379221f0f14208510d879a0a82885c8c1118620b2071c1bb01c61f361e981d28f2f1e5c3e6510994be02ec55241d1837605540e8510783760742882c09f035d1bae17186b70dd5) (ReplayFast.packedGroup 6 0x7325eed0132002100c5ee92bf17c94b1e0b08e4b1f42077c0ec8a3aa58b4af404f92c381322a7a960c39305a94afe1f783590722104295ecbf12577026c52552b98cb6093c95bc47d240d4ad645787bea5670cec1154629808218a2958d28f0dda02060fc8080a5130cf419d9289205d4abe093816ca547075c905524d8cb211cc92652958c2e008a93fc2a9021d49d620e834524ba1eac376d27f107919f6317804108de18a62518434848718cc33e4083a04e020c121460180a24a3a2ffc36b07f6101481882338e8a1dda041c6210106196433e40838c0217ec80c80510106196c32a86571ff640ac94a929f00fa1e9c43e87ed251a08a2041c0830c524a52041d0190bfe188431482331ff601443109001010601f40129261094649d421a40838c0217ec3d3887d0fda08a41548082846708043768201204a40640288077046518a631091da8bff468c8148629205a188472590190bfe185432b929508f213f45068437236a1c343898fc7008216f41e88f8903aa071459b45ff80a240a4314902d0c4217fc2fd92af204a00043d4882b107e4a3c81786f10bfe17ec3d487a7105621f441f87ed088a4a64285851125463fea957c05100ee392c94f847909fa283403e8437236a3f1c3d4804110563e2441f84450a16159c2d881cf038a048c50f40058c9e0012956c82b11554a861008240a413196423792078c6619da444c507063e1c4a002c051083a14442228837107622bc44b879f0f82001238cc01d01d9090e81391a30485020e15992272055020632892068003020400080828ddb404c126867f86a2090233ec46f0ce1090e81382431ff640643298051083a19fc809867d00524a7c7e390250d73482428892a08cfb194c0fc8051083a01f43d087a90f4e22c4415887d111220fc3f684450f5608a415486ed205e1c64304867d0d7240ac954c6550d811bb632981f904520aa420e86ec8cff40643298051083a19fc94f929501021ea43d3882b10fa20fc3f684450f56142c19987268cff194c0fc8051083a01f43d087a90f4e22c4415887d111220fc3f687ab04520cf415492a88487409c32d867f0c5e090c809824d0ce5090e813865b04024064028867f0c5e01dc9569025046702043d4882b107e4abc1208243046619c2957d28f205e196c20e862f06ae3f5428884450c9640ac34091d9045e1b02956d0270cb619fc31791daa557100c1b552a9a05e1bb632b92990c321bb430486b9254f1b0481542cd859a1a92952c6f10e8a1c32951c72906ae3f5233fd027234619fa950c1931fa94a361599000a51314cc7ea472184e60eb238ec1c902bd180e39086030e39485e0fc8651068a08aa33fd029204e406433f928c941b011494e47ab83f2194c115478d8cb61e32347c7ab014919fe028929f00fa1ea4415883f083a19fc7fd9217205e49747ea868f0cb61e348098051253e01f43d3887d103a0ccc404d28906d51a3e33f8ffb0cb6014494f807d0f5220ac41f841d242e40bc92e8fd50f1a404c100824305524004028929f00fa1e9c43e88090f5220ac41f841d0c9e111440e87a111622224201836b05ce1c6c38c868f141a182290bc051253e01f43d3887d103a1ea4415867f1ff620fc90b835120260ccc1b5835120264a262019000a42f196c90b92890c9645648155289883a4a24222467f80a24a7c03e87a710fa1fb43d4882b107e10740fc86530cfe40bc92e822b1faa0cf40cd9012a53f0094014929e8cff194c0fc805101021e9c33f887d06661fb4115529f9f8e13fc319929d88f210da33fc6570cfd4a460fc833b04564a443f3529b856208a290bc41d0e52485c285902b0c96111294cc41d03f2194c11584450666142c39452978a22482690484448cff194c0fc841d0f421ea43d388b1105621f4444883f0fda1114114850b055219fa94ad019204a01448179209251d4a46457879f01014a3680c9029251a3fec32981f9204a014420e80810f521e9c415887d107e1fb49478445045608a4817850b06660aa480082b3252119fe39486190dda1b04304867f20554a4e15484b3252349e4815528da04a4064100865b251a09343c682411faa0d44288853b17f94a3632d8201204a40640288077202602043d4882b107e4a3c81792911faa0d5c1219001251a048436682d120554a460b081aca51f1074327850f08894a3632d820106ae09041218233153d4a2e20e81f91faa1f9c41b924724c61114199902f2513142c3935287912619aa942c33b061247249285267801e499a941c79f00fd4a060fc833b02d24904115527f90fa1fb293ec1a3033a40947e38511024e497a93dc6230cd549e632e872d0c321b1a93bd1d3111949d622a80808e930acc11442cd8c321c32119c233045e120431990011e8a0aa422a8e4d1c9611bc23c9019204a107402892752056192c20180810f521e9c415887d107e202422282e70a16143c25986cd0daa09dc8178fa1205240c439482cd0592186437c86a70e920eb293acf4500a202043d4882b107e3d14028841d24ea1114327902f22b21c9293ad0250a16143c939c727205d49c63598ab48a7b11c48ee453b8a76161c29e526f80e6463a936c4d90a7149a6378863d0c3d229631e84fd23bd17f64529269205a17f422a8469204a499e27e91268bfb22943df864524ce1c7c2fe866b1126)) (q (ReplayFast.packedGroup 6 0x45f2514c02900fd17f635c80051e8a090c334901304c64b4c2fe92e91fa917f6022800508d228a47fd820122e24b84199902f000247ac2fe4a29809a00142348a28a5c3198c97052d38d724b4c974c071000a1b4c81592e58cbe114a969c2430a8206aa963cffb1453192494846b9800a3d1412184690a8219a480c84810c8e014451492c71ff609740fc8bef0a1e40bc35c8fc7005201fc3d3887d0fda08a415992d320554b1e028800508d22f7494792c68d7301440028647083a11a435c52df8a221112514cf45000a090c2a08669090211a41318bf08f7f199c32f8ffb20561d260fc87488bff197c22842438bfe40941218f4514524b7c28585270a5240bc7ea92dd03423f1c0148127000a19148fd80791ff61e7c1009171115e0ccc3df816ca5bf3d1481292df08aa28a40d08fc70052090c2ff92dd25ca3f54973c07108994b9603c87a710fa1fb497184510c86198c333902f23f63fea971c00500e601b47fd92d51f4128a696f84550bfe409412190131452149c294902f1faa0cfc5f1926f06bd28a6809800525be11542ff9025048628a47e392e300e2114432f86d320554b8e8098fd525c611443318667205e0d7c19f8be2a5c7001403992671ff64a148164a29a5be11542ff9025048613fc0228437032a182c228806d14514b7e812824325be17fa96ec04f25ba08047fd52dfa5be4092970c07308a54b7e2368bf0a5bb013c0268ffb1faa4b661a79170a5ab1924903529f80da114a2ffd0250bfe4062945c62524592226378863d111119fe332867e8bff3d14028800508c2191c1218bdd253e1ea43d3879f105621f445788950fda20742ff8ffb25aa404c0cd928aa5ab07e411482b32056020481792d38cba409a2ffc0050c8e107422285ff2026066c7ea8519258f4b1c81745ff84020014323841d258e40bc92e922d0da649ec7ea8625205640a4037902d0cc217fc1998240a58f1994813529f800a11840005027800a1b6c3699029232240aa121c0050cd2098c121819b1fa9090e121846d204d466e31b86810e8a1a92813c24308aa3d1402680050cd2098c12e9019083a191c5ee925d088a40bc285866506a2466a121cf45000a19a4131825d04860ccc94f9026a42b48543d4529f809a001420e864708c22f7492e8445205e142c332919ba33640b431281a11f8e00a492d4bdd800a11845ee4243809a06847e38029024e4a7c80c80730cce11442858242a53f0014230837719d5409e9379018800b409c1188004a49b01c4926529980e214cc228524580b24912949c5b70a114a3632c927380ce113a8e4c87d103908b619e91c90101001680c8005204e49cc94c902508be4a4c7a28ffb04ae4adc0fc805d0ca6195432b8197033a40ac8178fd51f8e143c093834502da1f0444b87eb251a08b23dac8af0f694a660d19001204e3d14028929f2532190c32d86551ff640ac0fc82b304524a9e3f388af0f3e01e2921c051024e490a94dc01d0229490e1a2851924861eaa939d019202649cc7fd90272002017494c8657205e0cf494b8080a533001422a9027141b18cc33848a38c662832382c7ef0e0a20ac45152978fce22bc40b92aaa5270014813845f25723d12939d0270c6649ca506c4ff141949ce813800508aa47e632d8670903f230c40f838c848705b403c87c1112e1e92002d027000a08c632c8242810707e4158800123f20892002c083204e4064118800500ca3fec030806300923e847ea865325a9001681380050105481e0fc929a80171bc43914005a0323d141188049000a066c0bf817d032640947e3802900f61ea4415883f251e49ca002d019000a3fec7a280491faa002c7a290190ca6107494b902497bb20dc11ec8af0f3e0002005d29f001601fa07ac4790ced002e7ea841d0f5220ac41f925d205e195c32987a710fa1fb40fc82292532400415482b30c324a9a002c2310092006c037806b20323f547a28fa101ea4094126865b02420014199823d0552002c325902b059e4b1a002cfd51f4207647258005205e0d4411e8a2f07f2077a07ac24d0cb64a7c0d08fc7024e01ec07a850b0a3240bc1a887290f0b183c339423184620194031808d01163fec8098fd506762f72292c5110a49181e317816b8d021aa207ac79f115e1efc3d4882b107e1e844588785083a11140b5860701ea0032118d019009208c4037806902fe05f47fd90131e8a3e849039025256240bc32981f900021e9c43e87ed252608a2903c653253e492c15890008a4b10749694231a032149480982311faa01247a292d91ff601ac514cfd51f42076472590010242100c5148a4307e6077a118cfd51e8a404c20e804925b200047fd87a9046220ac41f8479204a1444222864b0d8640aa292cf452026406429280491faa4b647fd865b240d4b6632992908a4b14940d652d38ca64b4c96d45258092404c7ea8f45253e01fc3d3887d0fda4b6c7fd806b1f4210743d4882b107e49748178e4b25b2048429281d903c228ca96dc33b0f554b6611a8726a5af20dc457886b0a994a8e951816888ef196423b844ea58b08048b852b180ba4ac2041c083258a3d1241cc63123b11ede32b919a8017015c20e851103b2111492f88390016229c3db80faa5ab076493e52d38dda1112968c5bb039d4b3e30686c0a59b18c4965c6570ce54b2650f8a8b0792) (ReplayFast.packedGroup 6 0x2214410478b910a1e2a429c8851105212e44288529057221442547a990561ea23c7c87d0f1d20f643e883c8067227c0194849913e212202fc8ad00bd203e456880e8f5f22dc3d74793916e1e4a347c8b70d1d211645b88449047230c4114871912e22a23edc8970fb51f6645387d88f6322c43d84781915e1e02304c88b0c1115ee43d857a904f21d42bd482590ee15ea411c8710af5208643c857a8f5f21cc2bd438d904e0e323d6c82307191e76412838c8f2720841c640a58f5e02923c5c7ad0149017e3ce805e80671e4c019400d8f1600323c4c78900191e063c0800c8f1f1e3c0064f458c321a9a5f7c1bb25a12f7632f844a915716d4908481b8aa648f23d5c05d0f55180622f86008fdf07fc914420d8c560832077c1bd01dd1d3639a874c8fcf0fc48a747cd8cb6206a3e1c1bb0f9904ce0df81328dfb1cdc37e4275840609d211fc201047d07360dd81cc839f06ec0e741d58376075210fc1ff043d08760ff821c843307fc10c421b83fe086a11dc20104751d2e39a874a85f3081417c421783fe085a0f0c1bd03c1077e0de81de8e9f1cd43a7478d878644ba3a8c06f1e891a6e33192988c0701bc3c6444380e645ea1b5c5bd22850d861d0839b06b5044e0e28a2480130b4436140058012406434d805d1ff60d84121800500ae3e84031836b013e026c08982d120561b4c80041138402044c0bc823a86d7090c002800920321a6c02e8ffb06c20664812845d0076080402b8fa100c60dac04c844302ea060401180ff04750dae1218361032e404c031800920321a6c02b8fa100ba3fec00281910332409422e803b2002100c1008bdd06d6029c2a5c1710045110e2218bee86d7090c1b081972026100c002800920320664812845d03221a6c02b8fa100c6482c5ee4009a11e090c1b08063231e090c1b08009032e404a004c36b1ff6423c121836100c611349448361048606447e3908f00c611340ba844f0c16185c298803b0a7a10d4011848900110dae7fd908f04860d84031844d2512113c32f902b0a524094305850b230240bc04087ef0fce20ac457886f1156205c29e860306d613843a883fb0a9640c4153c5e10ef905be0ec840302de0dac8e487c285470a8c1c982a69fab04d40d4436186c2090c7ea902d00b640640328667089e423e2388242a05b423c1b0480988e2113a1b0cfd51ff6202402c869b048611c481690250486016434d8067000a0d840ce8fc722e201640fc92af2482491a8b8c345205e44ee331844ea05b016434d900104860014369902d20550d861b0824290133f547fd90130676001492887e7115e205c40443618a16144c1b0902ea11f423c12188370d35423e121809f257540b623a902980ce3e2632f844e906f019c8c747c58c8a3e2493147c188ea149c1b046298d021a92167c6390c510b2e1fa913a8483092c032820123ea198416582cf04811e0e032824b0cfd1b3e41587ee8d371f0400290190c8e107412187c5204a11740ce819120263f542888445107a21f43f6869b0bfa3fea34dc2430f821f14812901903223f54288800508ba191c20e8445107a21f4449819d2026080480084030f0640bc002845d0c8e48b4945927b0d36188481690290cba141c95286ce8f8b090c0cf87c0869b1224252424184820d341d647c1800a4064847845d22e23fec3e28fc70c8e107412181971faa144493e8445007620dc41d88af112e21ac3e0854d0a9e4abc27084e703da0d14816902f0c7a1bc421b871301360dec54a508f8486423c812416d8dde14641a2816ca31b197439151718f8a3f1c002901904860194125867f205e45c4812845d0a1e4a3c41b88af10d6153427084e7205a18f401d8437032e026c29d8aaea2e3090c847c1a30f8b40643e2908f000a409422e8bf12576090a847c24301324414812800508ba2a7a3e2d0131f8e090c452902d065a0c245ed8243013229f20b6c16d0e3e4ab43e2502781023e268f8866a9e8b08041ab918c8f07191c19f85190f060daa726c201211e077a725c22f24412f767e38e4b1f120714964467f840219fa44ac66324692166440881d916e21623dfc50f1a6d1b3e81886cf205513e620e92de8013393472584e100120c2427c902c8f4f1bcc2cb812f09bd1a6e02280050cd649ec3108625205240b4378850724d210e434d870c8487090c80046b98c4a19aa115c1f9045517f60fc86492565090e7a282430bfa20745ee80050a161ae480c88951ff64b742348001000a19243d3887d0fda1efc8134895800a11a4100917125b20ccc44a8fd510561ea43e2926a97bb3d1412185fd000a19a45ee825ca36701140114bdd8a161ae480c8667204d22564558895000a0ccc1a8902f0c8a46ca40ecf45048617f428586b92032001423486692026098c40e8fd50a6640bc5ee92c51ff64a248f54bdd800a142c35c9019202620747ea8533205e1914234833317b947ae3228bdd8f064aaa40ec00508d20134963850b0d7240640028469040245c400083330f4e21f440e92aa8d730014234841d0c8e01445ee84448bfb00147a2824308d21ae42fe91eb25ba4b4c7ea92d91ff64b843f388af0f3e28a40c98fc6a5b3080496c52d3a5ba001423492d31ff64b8411ec23d0fcd4b86002864925c61efc22952d3840245c41a8902f0a262ff28f5c6b9000a19a412e917d80e6))) (q (q (ReplayFast.packedGroup 6 0x205c84b825721d62a4485a853b08ba2a6e2888a9a95231b4c8a14a2f8a22115c222481780c200d47f785fd014e28bc40b86c51f462a44875824f209a016493f822495230d94030907d0cd2096c7258a909f47018483e8333067641347e39015149243aa517ca2f06663e8c19d90eb049e41327d1c36500c241f4334825b15234054524c6d321ed28be955907c8bfb029c0308251048e095484b904d21d601642fe833b0fd648fc8d58125254500367f7907d001a3ef43c48a2f149209441238255212e413487580590bfa0cec94b4a49816641f481e82a30502297a517c061007602823c4c789145711c485a4789a1c23fbc04f843b0a2214ec52443378dc64342006c00d066e1e2404f80f120fa02340ce8fa303be425c201904d07f20fcc9024789813e3f3483e80f1016602347d181df038a41341c783f90562073450d4337801a3fbc04f91ce8597196c31a92a1047e0874165821a805b190410e400da0fa03c40598fef21c200347e68037033a425c20181d90f1228c420c875d005a0a161e38411017b0e6c152402da0fa3fbc0ec8403146202f481e80f11e423c94016828504f20cdc88787ee866f0f641f883ef145a28bc51e82b5066e23ae90d87548f13077c0f091c307e617745458a930a8e2a4205ec0f10166081c14082a3005b29547cc8a2a801b41f40518fef00a602cc093802d1faa0714006903d054607dc14088d9017a04fe3d98788801b3fbc09390e104a200e420d80a121f6019c27390b50a7604fc20e851111d600328a1cf8921ed44fe94690b488ef019c23b5033914a067c0cc9032a11f1ef43f15039807611f40504bdf86ca0d7c19d8bdea0673fbc7e6928521f540be0a983cf0b7e441a409c6e320f90d2e409834aa047013c514501f8ca60174362901da4fe08a280dcaaf1562405e2a18aaaa02b0b44330918a9ff70b447fd4169824e05a227cc05b09f10a561ba841081530a5434280a8a0271b8c36890088fb7199411f427384e6187a3dcc7db0f71141e283843884eb184c35240a9815209d2808d15723b13e7e32a8ff88c9f193c7cf92baa003049c92a4ff98c5e19ca7ced28f0a1e3e727fbd1590e593f4e1c981d29f8b18e421c4fa580b217f27cfc09f0c9d3e5e43685509f2b474c446922c97cb1a0493446ed84561bb42224a8389fe10da519d0030a26403244bc6330869193e00288970c9e026451986791f4928ce3718f9a8c9f193c54f48979f2e068c8b8864f227e00d48178897146602647cf8fd320223ffc0ec8be49467068c0028fc7095a3f4c8088ff903b20cec5198f9515053e8e0ef83f707f208ea44bc005033e068c44b8f9f895a0012457c3c9220d225e7e9901d1f8a4044029812703b222bc7fc8065112e02647ff8be588062d9c5f28f9987e6077a44bca33112e19848094f97a2e23e647cf902f1f2e3e8c2888ff70c9e19e404c8a9a9fef45c4327902f000a3e647cb8fa523b63e8a7ccd1710c9e40bc7cc8fa981322fc27cec83b10da153a7ccc0052066076480d91c314653e561fb81de8c9f40bc002864f1f2e3e548478f9f204a3e9a7cac0671c9a3e8481c8fa51f32067c0d188a51f2a3e749428fa89f8f093c03280a09f87195c005464fa27e0b3c00291710c9e067c80f4a878402008a327d171227e00d481780051f8e068c45290230c6610dc2b0863320664ae432780990cee1954800464f83b2014c8a181df07ee1c9c54390111f86405c7fb9015024e193c0b65033895a3f4a811d171227e40cc0024a87898a12b4543833f20453f1e8b8902f000a06a47e391f184ae19e28f5c5890be1476e7cf805b0a22191c222883b239321b48e3c5e50a9d470e2ed81e0a31f049c01680a30f0d44fe89f811f153d406e54e84ad0bca406a8bdc507224d45c6033844ca29f34dc0b38ceaa00312b48005143898a28e289fc4c7000944f624480b09c93391c7248596a05f00ec031844d205e00140cb8f9d095a4042899c05525a944be3248228a11f3e9422c8f9ea067423c1679032a11f3ffc22c9004a0733e8c2318fa4a06f1b8c36b9038a06b18e421a50338dc61b7481b502f80c61134817819917e20284002811f059e407e80f845720061b7481a501fa03e3ffa817d02f258540c60628022a05f40bc1278063089a00140cc8fc6a05f0d9412d800500c611348129012a05b45648c650258caa4092815c8c5223220d2813c5db03c940968ab8670a04319548c8501f8dba407a80cc5b5039d404e8098fa7895a12ac7d350139f3e400625790209f8f3f1c80d845920653fee330823e801b1ef40064fc788c6115c80e4fa18cce1142726c65908a103ce079878682df014c0b7479b8e621e6a461c665242522de02691fa9163016c92f48af8c924a02456c04f249522a6230925a914f1cc48e1489f8c92409a44bc1bd1c9908b6027822c8a4b0174292488b878244fa442c04b25a9220e027920690fb017493a487b883a497243cc05d25b5140e0fb85028adb1cc42b648778e6a471a0f3c4c103cd21d631991da8e871cc43a1420b83ee082a107c1f7041d071e0d981c690e70d9c89941db836a076a112c1f90449111620e8444845307e4114422783f2089a3aac7330ea91d6e399875a8eaf1ccc3ab47538e661d4a41ac73122791cfe398873e8e831cc43a047598e661d62052c83501491f3e41a87ce9043) (ReplayFast.packedGroup 6 0x194c20e804f03f20ae407887bd0d623c8479282fb06360c747e690fb005201fc3d0879f0f761e1c362814104521b8c2748269094e0b0c402857a904b1e54412508f8f7a0ae47fd904d0ca63fbc0068f7b009e4a4484b501f8c6a47643de4ffb80d63fea7dec6490cd51f3601e871d02be452c81845fd8c321c4a282c3c9082113ee0258078857349443e6904d001a3dec7de804b1e423c9427d850521c2228c87585fd207a00ac87b86270056192402587a10f3e46743628503041e2214897822b05d60ee415b82b9102f207c3f8828e8bfb4944022850521c23ef43208a830bf91416928881721d6434480f8504902f00347bd84690a0b473c3e6904d001a3dec7de879f0d8a1414875888520f914163d2886d24a201147de87bd0caa18cc868901f095a42d4237843709c2112c285854c89f7494402287cd209a3ef40068f7b09f643ac324881722f643ec312850521c211a4847450589f643ac9288045102e45ec87d87cd209a19240068f7b1f7a13fc21b8641207a49643f48504a4b300347bd8027233a3e540d09096902f11543e6904d001a3dec7de84fb21d619248ed879f0d8a1416441907c89f713ec40b90b489f718cc92888a30f7a1954022846f086e13ec28285892332112c03885388a0b4944319804508de10dc2828837016612920b4c03f043503ce3cf92b50d8a1e840fc88b10676049c302822501e605a292ac305041549467e6925121d6495483e513f8c8244fa92ac7cd209a00347bd80291f7a012c89987ed24ae43de87b807ca4a300347bd80291f7a012c03c87cd209a00347bd8fbd00961e7c362907d240e194c11890b4a48f1fb422a9258a47b1f7c107523580863f523e6c78921d63ef43de8661248e425c91e903d246a1f32923c6330f7a09348ec52418492087291ec00d1ef600ac02580790f4246747ca90fb0c6219c491ac46f0bfb17f485a471d807a1c72914c0430c7e0c9410e522190c6146a90fc04108652a0e2368a82a42714c422952058c4e29228fdc641008e10e28fac3ef221d423e84791db804e012c03e51cf801a00047bd51438a52499289fc047086d43de23390d0953b2a74107508fa4ae4a1a81cc89324ae0002819c04522f5407e0068f7b08ca228c87047498c9a1d2280ec145004540060068f7b004a00ac014903d1f9a3f5612986351f8f0c6c10e4f95860e3e527d1c071233128ae326802714553e56316820e9c970bbc1ae481990320da254ed08f02812a4631980f494f319340278a2b8576492a33bc65908e619da41bc46f08690db60068f7b0287116c868400d801a050c0d19096828700340a1904d06da43ac23f88370ca644fa41bc83714552926017828123a120de0068a49207a18b441b4a4986da43ac0a1904d06ca003412a81991fde0d7c19d8be294570db48758143209a0d945248fef06be0cec45887e9233a28ac81e825517c528ae1b690eb001a229445190fb1f9a0c245154a4983320032515c031041d22c602c833b045521e62949170906f229487d436d801a050c819904c866f216c4134143a0fa050c19b90ea859718fc10e4143828600347938f2308fe093c165865b033e40f49298fcd21f60c2c5ed4143801a22941b28143065a067c0064143a0fa3c8c79382cb21d6091c032814306da4a820a1cf231e4e0b2c875907d048e01940a1823f06db1984524414385de0d9400683f503320d72006c36d20fa00340338143152243aa409c15b22351f8e0ba8132801b003404c90e1216a050c875845d06da2fc20a1d0d1028640f412a863506da41f436b86750caa43da165c2550072019416547dd87e244421b6c09b0019050e83e90d102864384006836d21a2045c10382a320fa3e3c14087dd216a115c04c8bb88fbb01842388f890f7b41f486886d721ed0db67de90d106da1e2487584ad227d1e2640990d086db41f40a1c47d0dc643aa074c5870be1003601d90e110f242d4006845721a10036870800d10f242d441b878921d640f4031907d06da17ec310862d21f611f4458917b1f8e10dc7e6904d09c200c402e80e904161f743f186c50f7a481c0a18fbd038a407c0538f8e81d3438413b82811f1e434425685e51f7a03a454e436d8f1243ac81e8a2b207a41f417d8191032e3f3484b803108060db41074a2b88fa29e4458c0632072095c0c89097060a3f323c4d03d0c8e11743138197212e19ac447919d23961e2241bc00d21c222c487580391456027c41b4a2b80c64aec05048b190f242d412a863521a212ac8ec90f690f30034870847100c620dc8cc90ea906f43442318a9e8f1306447e6436d90320db2006c8b1216a019c00686430f12113a0b7d1530eb1003645890b5001a142c2389170801b3fbc0068fbd00a641f441b904d056208a43f5923f10f241f40ce9097067605ba41bc8b1216a11c44588837216922c6006881690f340047e648179f7a17f625690d0801b00347c780351fde438403085fd0142115440b904d00b211c485a85110ca6111441f86cf10f2425c0ce8fcd024e22c40eb921f055208a240bc0610bfa3fec0068f8f006a028440b847d21d5205e87b86d320f917f60068f8f1fde43842fe903d102e1154515904d049e43ac3138471216a016c28886471f2a1112515c4551456016405380610a22194c222883f0d9e407240bd0e11fde00347c7806120fa)) (q (ReplayFast.packedGroup 6 0x4a6a187c30f254a34341e992a2a55b036c25252aba5463432952c30f25324a9468644db89b604ca952d29b254707a459b529d8d661d6294dc5b50f794a6669c81ed1a194a5e06b81cd054a0a7c0a89286a51b0a7c943c63b04390c3e1878d3ca4ff0dfc04581aca453054c195430f878e0c3c914841924fe1dd293ac21124ea1d14150527584220ca2187d229250e49d41bd8375078e105c1cd830ea5130f1c8005287878e49fa940c4d90a6d49fe54f927d0b821ef2187cd3b061e1d8469c430f861e49f293ad229078e49d493e8a9f01ae07340ce8122a4f7035c8b152758eba34ec93a927b24fb34e40f58b36a4f70f1c20883ef07360c3e0e88d3919d62a7c65f8d350b3e035c17583bd0e06073414f873f026a081c45c880f061d49d61e38d39153e07ac59b815324d7035c0e65229a452497420c525b8bb2156c2f95229a452496a932c4850971497e8f584a4a4b71dcc3ae85d707da0f1c59b8d3b078616b454f925d08221f9c1cd8c870d6a496a92ec37f17e1496e3ac88c522321d043458693054a036c699525980d6008a928c6b522bd48a62f180d7153d47b61558348a39f018408a51c9917a471e42985eaa34f036c152515fa2be1d627fbc65d1fed45ee2ed912aa2bb48c4146511d90020afa81ec7330e360bac81e50fb879640027a4c3f91e9143de42884b4a1d7174c24290b48de71bcc38950e18d761d627f8c6bb01f23fc41898fbea1a3457418650b58eb2214425c509788220e6c150508f9056232a83ec8211195413642d84eaa07b486c3ad501f887a42e2800c3f1082d3fbe1f882da9faf174c21e871b0a8a134c28d4fd58b6a22ba7e6c71b0ead3e3e175881e9f130ee42d180bb1ef704e40e34f49820a409a7a0c5610b5e17ca79fc37f08313c9e8a9875690ab041416d4805900a2152432c86511953c9633192729e4320ac45e4a298916165a40cc8bb0fff212424b47bd81ae074a3ddc29f04de1a923cec5090f17011481a46198c6e1c3c30c86a48f13140435742178086085a376c22f05a9183631a82188bc716d48b444e58b6a074a200c3ef06ea10521b6c36d0802017402d8f3e88030db47a480591e810db6026804f00a23f5a15cc04f08be194c0e5c07f23da11120a1cf95060e206207ac7df000100b601e815f0376072c2cb400d8f7a0ae427280ad216a050c07a802d080219540068f7b00fe1e7c36285e30d821834338402d8f7a0ae427280ad216a050c016800d1ef600940158029004e400481e8fcd1f1e425c0ff82491146029c1b6904d21c214947f7868980d24472272c4e508aa473a272c14308de42d43cf86c509ca178e20082b90f7a0aa4168904d09d3194c11444e58d861ef21b4c30506d1110e8f98a4888031ef40a18655057200347bd8049009a013c0288fef209a42d41688443071b06042294323814e048a190c12b05f107d60359014814b121c052878b10aa15ec1c684b90bc610040fa431380d24a6c0c741418c4e00ac3d0879f233a1b14281820f225e0ee4133814084d300ac8f9920482871e2487541418c92013c8978141045500b6016907c82830bac1f1813d858620043ce402d81ea00347bd87bd05723fec826804f005a40f4015807d0f4a21b409e806d0cbe114c28580ad21a21b8c8758473238e438209ed0b5027a1ef415c8ffb209a194c07a800d1ef600b481e802b009e03c43588f211e4a01f43d0879f233a1b148e8820f0f5608a41dc82eb07c6099c3c987ff05c20b0a09ec02d207a189c87587bd0c42476207ac2b90f7a1154056836d216902b60368f88805b1ef40068f7b028200b422a8f89028642d2016c0ad1f9a48a487d800d1ef61ef415c8ffb209a00b485a81411f1211bc87586250c9240e433540ad828200b485a87bd0cbe0ae4229850b1f1200347bd8ffb209a013c23690d121c228a48e487a4805b050415c802d21d618d407a80ad027a0c5c023821b235609b405382a4827b00b48758635027904be01f8122815b03d40068f7b015a3f34014802d21d618d43de865505723fec8268653028207fc0278f271e46004c10e8311063a0c5c0978fef0266136c03f879f23a613e494e90e0825f007409786fd0c3e1a241d682d303ba045207ac7bd001a02b401690eb0caa06bc31a80f4815b00b487586350f7a05040068f7b05723fec826804f00863f5410e821b211e0c4c1908129015a1e7c134807e8637142c19986ec815b04a43de82b91ff64134329800d1ef6013c7938f230d8a474c3d584450666142c0c781dd04da0eb2016c0ad06463f34021831b00590c8e056800d1ef600a418a831d21f6189445443158c8204f6023821c815b1ef415c8ffb209a194c0a0800d1ef6013c7938f23211e13947e6802900fe22b43d0879f24ae0aa43dd86c523a6224c32087ab088a0ccc28586b921f6011c10e821b05f60c54191813d003a02b40ee818e827b00347bd802905723c9c79181152356077409283ad027a0a4c0e28f8e815b004405691a7043913960a082b9001a3dec914812921f618944548269804e3e3c05391aa82830ae4034806d216a00347bd901f21d6118484787bd1ff641343298fef009e4344274831b1f9a00a403f879f0d8a08a409387ab07c600347bd8461009e0c6c7e6802900fe12a43d087bb063a43ec17d814109ca09a2274c00f005909a60068f7b08c2) (q (ReplayFast.packedGroup 6 0x1e843cf919d23a6474410592050c5a0bec7848f1d08de11e47668f010c021c4c3788f22a6fb1154000537b872a06ec1d18ae7187e2eec09c8c1906fa0c9a9b8c0a3017d29261ca83a7054a23fc5249371050e16542c2803b26df12946cc848f26dd292652486dd1b854dd63299362949329249ba848f0db63b829bac5950b0a12941438077072a0e9c152936ea6e7115423380ad1d914dbe0918a5894934dbc47f802526e618ac52487e524ae4dd49bcc05100f14dd63158a490fca495c3f087b3050e00949bc845500f2001c02580bf091e4dd29bcc62b14921f9492b87e10f660a1c22191db000e02fc2478de71d8211bc0565377a6ee3b042328ec4a6ef116c22f8edca6eb379c0568ec0a6e706fc0e091ab0dba00129b8c03b1afd4dbe36686dd1dd54db60278748a55f0134957535ba6da4d6c6e5536d85020a1c729536ba6d60ad41588e6ea6d716542c685850b22376c1598df2a6d307040de811491ff0e541d382a50b2a161447f8e931b7a4d942528e43051225bc2478e86a6cb06fc0e091aa91ff4d940df81c111fe0a0c1439367a35636e29b1c1c1037a0454154924a92df06fc0e0896f00454d768b281bf03822a1e0118099129d23fe9b28395074e0a945438595037e16140e091ab0046185c9b384a512de253c9b188ff013a235a47fc455037623fc34884c31b8636640028ec101724d729b3c1c1037e008c30885950b0a4d9a9b2c1bf0382372c01181ff1ca60a049b25367894a10d29b2c395074e0a942ca858526ca12944b7536589863b929b1c44f26c311c4237825c950f06fc0e08a86a6bf014403e535d80a2110a9adc2831b7121de2dc83d110ed4b5e28792d7251d4d66117837704c106ae0ad837d03554d5e2a48a9e8313458c01e93188307060c0c48022983f172439981b30b421eba192c325183d4d562ce92fa83170fdc2ee818b03c54d4e30a860b0e254d461fb817903bd4d3e2ee817b03c14d3625b88678f2a219a9a5c5dd02f6078a0c3c3f7030e077a50eca1d03d628c299ec3f30ef908d611a835ea5331a0c2454ff187ae1d2a3e9c3ed0fa50c3e7f88b97061e4a6297fc5c125fd4c662e0933c851f0ecc16f828ea55702640914c1f8c7e087a277c5c1183d0b7637f84ee85b30b741cd82d89f5305545f74f27879e4c622b6c59d239215b2147c267051d2c2e059811a861f3fc46868b971fe24aac1878d3c90431abc8434361845e0d8416b430f8b6a0c3c99b8d36861f2e5c54f8b0b061e208469a81550ac23ea2410cc3d268232fc2eb83df09a63c9c38b871b19d6208469980d922c6139480c8d3b07220e3c3b185a525da0d74459816103221f440edc1db01e2046a410cc3d268232fc2eb81b50b461ccc9a58d3b090a1d8c41092ec9e4f4d0465f8f27269634ea793c7630b4a3c9c976534ba2c603649a38d32a69318d410f534785ca4d1634b934389864bda7d4cb0b1f5206ba585cff1172e2c2c95593418b6a44da99fc8c70ead307e0a9933c96173fc45cb830f1616307a59cc0d922c52c2e2d98d0d06ca2c2c99e81a10bee1d7469e83df06ca30f41d982e5267d2c2e0f48ae516162ce41dc82e507be1d9c99fc40b25f220b299ec3d7220d4cee2b0922e983f3fc45cb830f1a1a48bc60f83650ac234ec1ef8c3d0eda0b9434a840b105e44643a085a51a694ce606c81cea66f17642ad85f0a62f16cc98b533587e20b5a999c70306194cc61f8914ca65f0f2414a532d87961dcc200532b834217da7f8cff1153d4ca61e58773082d4c9e2ec855b0a7215fc2f853138bae0fb438d9312a64b0b84133869701760a3a97ad2f511714c8e35a932187da175c3ac531b85fa207a93ec099023549761ba92029fe32e5c1878ff1187a34e493e85cb07924c0c6998697099e34f41f6925d0eca4944643525da4ba480a3cdc6b30f364a7298cc1530399453e267915e9fe32e5c187931b26320f2c3b99001190e4c641e58773200210042fb86c30ab6453c69b872719d634f438d8ff0900b03e425cc2c3100a12e298ccc3d166e34ec69e875f263220d298fc3f1221d4c761df8f890e061f3c45f8742a6370f240e893030b6a46e488345fd8c6e17f435453199166445c97053178ee645ca98ac5a90e81205e1338816a4a30b84928531382ce1d6c3e9c7d303b54c4640f87f105194c3e18181c6a61b125c2b885eaa61708bc16b530987921052983c8bb0fee4c02982c63f0c761d3a981c0d922d543c636190f0a603099c170828e8e871a642d48742a5ff0f5c8b952f9a22e4a72407c5a90ad91fd61eb81d0870b0ecc97c882f08160e1c1c2828f061a203c3fa52f9a2da203497c50d18e06434297ec13509d94bee2428496a5ef1d9c97b52f9851e0e2c18652f787c21acc2e9915ea5eb216c27752f3846e4232978c08f02454bbe1f08756a53b174c94e429587de0a52976c3bd0e061cfa187c30f172d4bae1b98410a5d30f4c06b81cd028a0544042809904da4a5a971c5b10be14b7606992dca5c317541f6929ca5bf084419352dd818e008a3ffc0b30ffd4b6e1088258a5ab036c351925ea5a7162425252d18c7210da410c82111794b2611a8358a58f1a4c961c40b22721d0295cc6b322bd4ad67908490a567036c09152a5890a124280ec5b50f86441c01e80cb203943461de90d10e7d4a8e31e8434861f0c3c54f529b87a6) (ReplayFast.packedGroup 6 0xa7c72480270c5e12ac72a86071832296a6bcc65b0ce5296e0288d7883ef02fc1408277004e001c27c8137027e18bc52d81f709564d9472a8607183235e672084ad0ca64d8c6ec4c198caa06fc0e082010046109433841f7850206fc0e081f694b704dc0df81c100a207de8d58e46827f06fc0e08dc71af2371c6cf8ee11d9206fc0e08c190986014422d8027038206f4255807d08863c343d085fb0f624dc46f69363022a0b44734413789f202fc8d18ee1026e1b5c7864137800e1a0427c91a31b8e07040df8db90402008c05f83a7072a18e48d5829f1ca207dc14086a9008a38446cf8dc7004a06ec2468425085e02b408e8ded14b6286446c804b01464dc409b813e9cef01147064e05809e4a9c3a44db9a34610ec27c80bf074e06fc1ca81c11b8e367c7708e69004e013c36b8f0d23560a7c728825d050228fc08e9373088617ec9b14d79850230668d58e5097ab0b5c9b44a4998662b8c0f58b728dfb1bf417182e114a91bf637e8a508fcb461435346fd85ca299a356c02b004e36e2192c043064917fe02891ef0c0113ee124867289f3001c524868109f2115405f83a7037e0e541d18591038218e48d5829f09f635fc6c38d99050200bc902845908c61f846ca8d9d0f66197c05685ff1b020474293937111ae123430f84310d5a1c1c37e44fb838206fc27c91ab1492115405f846708c2370c93080051d82481405687e51bce495c27d4a4989f202fc52486d31b49292623386d31dd525569bf8e2a91ab1e8403c47c5824645923c1c425004513e605f84f90e571b8c6cc44f9817e13e43718dc289f313e40e081bf23561b8c00244f981ea48120e5c1cb0cc2197473b41cb9e5a1994737416b8d0247f205fc0bf1d1e05ac0e58e7f09f2363c23480010f42495c8ce8893037e07048d58d791c86008c31382010cd6192472c44f9817e3a3c0b581cb18321cac0ff82011c86396412d86270c922554335888d09f211c4741472b8e5602fc747816b18323c72395c1bf0382025c01141cb82d602fc7478dbd037e07040de872b18320c3c0e5819d013e38140e28023037623f20e5c0bf1d1e05ac3958c191b7a1e0c75181cb1c4206fc0e08d8f009a008c05f8e8f0402396432481ff1c8636f40178d8f04ba4d8c08c88d4839706fc0de819706a6363c0c780270a1614cc741864700a2072a3c1c1bf037607043c18197032638140e2802303fe080412e88fc8f073a3c0df81c11c42008c0ff82011c86396431387c48e5705ac2a080bf1d1e001c2c685911d3a2f5472c872b1d461e0c29c8a4908aa11747d08e8294933a745248ea88f073a8c0cb8d8f08d2450c000472b9d3a06f43c18d8f08d200043d0919d0c721cac214830e9833118c7434bd597aa11a401d8d8e97ab192474e866b1493224c92b803b0002363a0b5c0bf1d1e05ac524803b1b1e119c7434a4982d600ec05f8e8f02d63a745ea80251d16363c60c8a4900f93a7631380471c8529263d0919d22863a8c524872b804a011c0228e431c0a083c17d830b0e563a72524d19d004a011c7218a49041d450e92b88931d5319143354d79808e011472191cb1c093066028804f009a3a0c72c91431c412f5631c800682d705ac7454a4989fe13f4702830b1d3905ae00380bf1d1e07040df80230c22186c1ca83a703fe0a7c7218e8707461b7c3538ea90e8a3a740b58455086e13fc702832f0616269a0b5ce871d1e1b440ff8e43040239646de802f1af206c40b58d8f04ba013c46a807d023a03c40a0416b837a11ec18740bf837e07040b58023017e3a2c0b580070c5e36f40ff8e43072a06ec1d188a308f2381421b84fd1d3a0cbc18581c5120d02fe6de81ff1c8600bc100816b0cea001c05f842b08aa4d8423e8e831b1e014427c928291ff25040f489c4817f02fc6c7816b0cea4ada27cc2011cb2017432981bf037a1b148e984f9088a3884285818f06661eaa05fcdbd03fe390c01782011cb205ac33a800700ee013c05f845511aa047423793751d0519d60df81c1252908361d3839d038206f432a865b05ae04520b5c0070c5e0e9c1ca80470076011414f816b08f20834338448f99b21d8c66d442b8c5e19c2106ce051b1e196c32c86571cb23a0c75192431c42066c7518e591c0a390c1ca839d074639fc193825906b60c1419e8bd482d705ac10642b98a1e0ae20b5c62f084a11bc7438e83095605ac74b420d8076363c7458e8708ca3c7205fc62f0ce9001e47f842b1d2636f452480471c860a2401d8d8f004a08343f087e50f66495c60c8e8f1d0e123c23380bf000e01f260cc047008a11e46de8e931c860a247028395074e0a942ca85850746129474391b5091e13f474e832f06163062524c03b1b1e3a2c8cc845508be11a452453798fbe01e28ccc03b1b1e011c72180f50419292674791991d0510ae47f8395074e0a94524842a9e3b06f418747b7838206f40568093021910ae6e58025008e00ec022935b1ca6368c70a842b0f6e3c74780937f1c6a4de4784800100f211840278ecd228639b29bcc02526fe38d492693791d994dfe02680789e3b00042328ee48f6f372c3d0879f233a474c8e8920524aa17ec310862d1e123adc78e937f1e021edc1188ecca6ff16542c284fd094a10c23dbc05108be18045dc84451e460ddc28587b6885700ec6d180471ca60094215842926fa))))) (q (q (q (ReplayFast.packedGroup 6 0x30647848007004e013c03e879f23a61b143d0822103f216542c280b3094a06ec0de806d00d23b3471a8443083a194c3d5844504a6059c0b28b69157202d43c34c198c0a05041978df10b2a161405984a5037e070433491ab233e47ec03682698ac612020a0c6051b46009c1978d7b0362394c60c8f0908ce30ec736804f0da201f4134814098770cbc6f880b300d6001a60cc32f1be202cc60c8c399cda01ac0174c19983220de3028da3016620da60cc6051b46013c013832f1be206f403e879f0d8a474c1878bb7837a11bc23c8ecd1e02194c3d58a2f088a08a41998e350a160aa41894605865e37c40598bb6865f16542c280b3094a18146d184ad1d9a019c01d832f08e2184421a460581661814017807317ab12b476646058166181441bc5950b0a129422d84671d9a3c243198837001e001a302c0a3009639b43028e35004e476c3cf816305623a4a302ce6d00961ed48ed879f095a3b345ea86c504560ccc3024bd58c9219447848f2308de1a6a3dac45b08ce11947668f09249a3c02302c04b00ee03c405981bf037616342c281bd095a3b34038818f0a5214cc00680811d6e064c08d85f11c2a00dc0e2837f23ad058e0fc87b50d8a08a411280fb0c0a058c3c04bbd8aca156c2254bb98cea113a5dbc061000d2d9e036936895cb116c9b94a87801e045252dd35b0512390a52bc1eb171525ce035811492df2fa456b81e916d5258e5588ab50ed22a52404ce871dd61d2473147e18b5a0f0c3a047df837a048c08847b7979603e45b347b38cfe12bc3c1c4ad1d9d1cae0de86068dcb4424512467f8b2a16342c285911bce37cc2558de4806f06f40dd80370cfe28540f68a228cff07bc0f48a38806f06f40dd8036888739b471a8ecd1d6e3b94329845b25210a1e6c78395074e110c1528d7f1b460a1c2ca858526dd110e6c784431b4a1b5c6cc4443a04208366c7872b1b3d04fe0f48a24826f104437e4037943a2a4a017c137005e0804197402f805e1ab4017803722c902fe23880ac806f00bc05f813726ca0e541d3829f027e00dc0fb809b015907de2ca858d0b0a16446e082811c9100de0dd935d006e1edc0488e0903ee3702017c13f072a0e9c9b2829f026e02fc003839d05aa0834221936b0dca1e0c01782810f8a48143f087b30c7200ec19788d70cfe027421a848d26e2379401d867510111f166f682b11cd11e0e72082b11bb11b9634092a8888702fc106839d074e0b5409f839526ca0a7c09b84430c2e257c14088091c8d110e09b832f837e070401d8022841b0e741d382d5027e04dc05f8dc11b7636cc15881bf038200ec33a8023089e254404e88da827f04fc106832f095a36ca197c3a7041a0e549b2829f027e04dc05f839d074e0b540df81c1007619d4011861b0d824dac4af82811f4d08361ca83a726ca0a7c09f8137017e001c221820d037e070401d8023065e3c7404d9164865f0e541d1845508b2115c9688e511dfa13f427f82811e223844197830b12c5083600381370c5e08348fb46ad874e0e745ea444388761b8c6e3847d0416110a303c09b061d04fe09f81bf038246ac6e18137017e0e9c0df839503820a7c00282810c0e2a1a33fc1bf0382253c0114607837600dc0488e0d03ef0714564413fa2ca398c6e18137017e0e9c0df8395073a070416a8de70562236c0118039053e00141408a50826f0e9c1ce81c1037a04dc0fb8ec10c0e3bac09f82d7022a13e62598de6827f07dc6cc81371d82014435680bf1b8613e409f83a7037e0e540e082010dca0a7c00282810cfe09348d98eaf1c1a4de492a467f800a0a04760865b040206fc2c685910382008c3c186030cfe14fc7158ef70a322ef23c1c00505023b04028839507463abc3c1845524a63bc41948307176d1e0e140807d0f42467492a8e768dcb02fc27c8137027e196c30383a7073a092411f87c505b5181e37280070d0202fc27c8137027e195436081f71b323b0402886ad074e0e7430382d526ea398a303c007017e13e409b813f074e0e543038783053d181e3178c190c0d1e0e1248f9e8dcb04dc05f84f9027e001c22a820a83ef130c0fb444388863702356c1bf038246ac35641f7837e07040fb86e52356361a372c395074e081c14f81f71afe02fc140800709f204dc09f862f037e06ec0e086e51b061e0c32a86071832011433880230846253c0af837d04b11e0e6ca84ab1b491b9605f86e50dae3692372c395074e081c14f8d7f017e0a0400384f9026e04fc31781bf03821a0432a86070d4e19c42118479084a367401189730dca139c6d787451b51082e31791cc83ef001c05f84f9026e04fc31781f708aa116c36b91cd1d9d07de05f84f9026e04fc0fb820b1b81110e2558dcc841706fc0e0936700a2001c31780bf074e0e54103802b053e1b5c6e68607183236ec256865326c636ca0fbc1f7017e296c1ca83a7040e0a7c3c181370376082c5738a5912de30e408e8045085230fc9bd84431c11082e1ca83a7040e0a7c0df81c10416008c09188d684170e541d38207053e02fc013813703760114212842f14ae2b9461d811d0886382409c80010fbe082a221c027038206f402884ab088601f42fd87a1233a082c08a93630272380470b822f20291e0e0df81c1129e2eec3c18bb894b702fc27c8137027e001c2ca83a7072a16342c2859126ca) (ReplayFast.packedGroup 6 0x90c07280f10d5a01a403e87a10f3e1e8c36291d30fb2202422284ab095235f47378e3703f213a43d58517055e0aac1a0816502ce02943c340e5887619fc3d980f51cc501d611e8007006e18bc340807509461a9203ac0370caa001c340823d00a201f43d0879f0f46467436288070d820aa42748075000e072c11e80e500ee048203ac2a9000e072c05182d100ea09dc14d82e71c8210248e88e7b0c5a1d1473940758376070403a40e58376070407386a301c908f60038037204208f42ca858d0b0a164427c8df3095a3baa27cc4ab09f1090e32586531cdd028e743800701463a0c01b84ab20423a5a051c0a308aa090c0368ddd006e001c1058e97095e3a1a051c24300da37741ce81cb0c0a0e9c16a8e59009e00dc32c8007014636f451585fa8147090c1ce81cb0c0a0e9c03682d51cb2013c01b8659000e29e403f879f0d8a028c2fdd2271d2d090e01b80070cfa00ba0e5c00f02c7010401740f5809e088403e879f0d8a1d243c18808806f001c01b80f508aa0b3a07ac03701ea3a3c00381bf0376070431c804109460b3c21c80ed04ee0a6c728802b048639a4100860500463b24024806b00de01f46f68e310f421e7c8ce91d323a212cc43d862d1e1a3c4c0e58162848700ac03b804f00fa1e843cf919d0d8a47442fd862d110608a47888ded055213f45b3848081eb00dc03b80070376070407a8885004a00ac2518242910b03d45b18037110a2b940208604910b0124039806d1d0e22147314ae59cc6013c743864926c622166f39249110903d601b8041006e001c2518b6317aa00dc0dd81c101da09dc57280f50a052b9600381c1037603b414d86051c863904027807d0f3e1b144428ae5225d2f5601b80070dc629e2572cae505522d9a5b1c03700ee001c5ea8b63004a00ac01484a303760704076829b1bfe18e4167843909fe1202121c0ed0536090a5b1c6e30082001c0dd81c11d82014403e87a1233a128c07682770a062d8a5eac00703760704741805114f201f43d0919d17aa128c5f2c04101d92f5600382770536140c7214a798376070453c4bcb801e45925b1c4a303760704076829b00092b960dd81c10fbe376253cc0250056390c3efc29b00eb128c076403780ea00dc11ec02f074e0e7403582d70fbd00de0038681005e01d4034806b006e2b945b1823d1d9239a4718887d0cee3c4a11ec03700ea2b9411e803700ea2b945b180070d0200bc034806b0cee29e472f8e2724c63b5a53cc02f00ea01a4035804914f2009c03e879f23a62f2c3718e631c5621f477b4bcb9c4221ec7514b63805e01ac02482a916c63b2472f823d225d2d8e017804916c6371c73480270ca6492a5b1c02f00922d8c11e912f0dc639625b1cdc31cc6009c924912e95cb2b9477084611d8129e66e38db71b763744230887c8fbf01dc3ef4075806e01d47648e830c9b1b8c7604075806e00bc024864d08c201d453c802700fa1e7c92b91d311262f2c33f806f1baa377435886e316c52f2e017806f095a12cc7158b638092006c43d82210396001c7758ef70d0249a49458ef080eb01d40138a799b6612b46e14075873a0e9c16a8077005e01d42308049000e16542c685850b2201f43cf86c514f237746ed87491be61a045b186771bed2d8e03e879f0d8a17fc0408deb0336378253cc461005e012403e879f0d8a12b474384ad2266398a326cded095a3b820b1cbe51e21028e326874904520aec6ee403780ee00bc0398b6304c201b40388049023a29e401b80a31bda119c6f340a39796119c7158dc31cc6009c05182b102c52f2e6e38e311cd21f1401380a302c7058c3cf937e81e7379c7158dc31cc6000401380a3056203ca01bc58d0b0a06f4187846d0be20dfc01b4a79873a00bc03683a700e60b540038e591bba3a3c6de8e87004e119c53c8e970d022ede32f86be96c701dc017806d023a292a54ece630562379a45bc03f0c760a6c10d4837822e00ba3dac00f006a00ba33bc65d0d81001e0038ee4828318b41858a9c81e7058c3cf40838ca222da003c1411be22f540038dcb0082020c23880671771020e0a08083000e372c1d38395054204840794605837e070410080730045110e1a88726874747cc8e841419d26020c72980071b960e9c0df839503820a8407981171b4600ac0a0806d0746008c1008e6d088611540568e051e31110e0de830f08de110a1d1c0070082372a0a0c0071b9606fc0e08ecd028239b4100806b0082008a0a0c0071b960e9c0418395054203cc08b8da308b606f41878e5300560174302807c81e706ec0e0804101c9020e0df81c12356020c76683a31d2601846d180f3037a000418781411cda03cc02486058f3e1b148e98bb708871b8c78443a3895a37c2041c0711c6a01b46f880671b46012407981411cda0e9c1ce81bd07463a4c16a82b116c62f2c2248bcf02ce020a1d1c0f302820e8c78486e31d250e8e71a8df11cda0e9c1ce83a308de094c74982d51d6e0d64158833b18d103ce0a08e6d26ca01242218da308b6119c23287b51d9a3c247808e3500da228c6f88e1500521814129937f01e63ada302c6350ced110e9b28455000e372c01f83950746019c766845908ae3c2478082550c6a228c933821d065f068c1954141a6ca01ac0398bd51be1001e059832f1be220dc61c81410c0a368c1978df10166)) (q (ReplayFast.packedGroup 6 0xcd415b423f8cca01ac11f48eb8cae1c9215bc3e3067a0adc4754d8585b60b543308d8380ca4a826c0c4550cd535fe131825b00ca48726bec5cf0e9935ee13782a098770edc39f4c39876a0ecc5764c1987a249d25eac5d321c12f3e0308069034d2ee60cd81e296cf05fc224853a8e330e6438c4b638afa4b4a572c82b09290c2e18582be8a9705dc2a54a9d8d2a099c1464a9b82e2136a050c1af0352018c0504a838aae136491b49558aba06b2084c10912a929e63ae880e94df081c1934a698fee1f2a41bc1e5014e20da0aec70d0655052e0a5815d004529461ee83df16f129160c181e294831a041504a2f891220da515c60b259d09ce1d08393074e09ca4aac107004525060a3802291531a5462048858b5216b459f488385ae21ec16d4273a29609cc1d6483f87ba20fa43dc06b254120fe1ed8c6c900f0f34403483783c60794034810e9013010421c480785420c4618883ac8fdf1fdc14747df8d264c523e2c27104851ef641587f88f6f09ac15047b587d649423d9c34325d113e63b284f8847b1d9c11e478388be4d7a2ffc45f0bfd1d562d992d48e9b0fac87042878b8a0a1a3a1c6251d5101d631680748e5713049aa471d80524dfa38cc3cf24511bb623490228d9f0154903468f83721a3a257c5d7095d10ae1f3842a89d3017427446ad8b4a4bb233fc65f242519f61e087428ceb0f4c3de464d808a2a0a302c635248117ee02d887a8b2b0fcc813459187920742052c63d014916161e593168af717047f8457380e63e8228fc0470fdd145e1f9934a8a0f176c2b085f289f3172426492b88967467c167829e895f0fb43ab44a987a2056c385832a88db08bc846442b8b9e3f321cec3d320390d0e06b8f26868303647d4430ba22e1d643aa85730686207a173c39b071e0a82166c3cf03a10a1e2a1851e84870fd4376423d87c21ad4171915e841b12142d1857a841705e41fb835883ef079418741cb85ae0b6c0539258839316fc0e941b18d461d320b2c49d0942165a08ec5cd09a64d3428e40f58056189c45440f3807a072438c871c81cb013c89740a5808a141a051c637059901d6185820e809301a40c7403780d20452017c1e91a29001e0038037005e0a1c03a80490cfa3652024c02f006e366402484ad1b0101d601b802f0419012601b802f00ea01b46ca80e51b3a01a46c2806b1b12194c02480071b32115c2558a2f10fa369441f8dab0d9e197427482a9244d01d60728037005e3674143858d0b0a36642f885e500e9021e1bf825880eb06fc0dd81c1037a01048d58023040203d2017c02f00ea018441b4075800e0394051807500ce021c7628deb095a3b72043c007005e028c03a8065010e018c033858d0b22039429b839d074e0b540528ec101e638ac2888bce814b1154003845708c63794764820b095e3b3a03ac45500e9028e395802f8f6a001c051802f09464832051c08d01ca0e9c2c6839d0b220294017806700ca018403182d50a6e028c08e81b11d1e3a0c7108e8b02ca2a6a0d8c0e5014a00bc1ce8065074e018416a811d0146019c3e28165011629120b2c0f308b2118c762411d81162902051c0a5005e019c2c6859101ca018c29b839d00ca0e9c03082d5000e082c051936b023a095452040a380ce028a08ec02f00ce01841ce8065074e0b549b581cb14d229bc21e81f681cb0474072806708ea1ed45dc413781b61a9208ec0e508da0592072c037000e04dc08e8137000e01d407281b10c9a04dc0728061037a08f46f38459061d08f609b80e503620e7403283a700c20b540318049037a08f420e800708b2398c715863923be0b3c0fc913309fe370c3f4918f1c1908f63db8087226a29a20d8c0611d063a1c2568ddc81cb039476480371b3e04dc0038ee1036201d209bc47b026d06c603084ad1bd904de01b8007050e18e402084a30ac610e2079ca9d1d0d039623c80070c5e47e4003862f239a001c3178037074e0e7416b80e501e60594030936b014a04dc0d881cb874e0e545288a4104aa0a7a09bc395073a09dc33c808704ae04da0d8c0870cf1059601b8007023b0b3c14340f380ea001a072cd8f014600bc01a86750ce1028e7418e9700c212cc6ee4075859e00ba01bc007006e01d4051865b08aa10aa051c007006e01d422a820b00ea03949bb800700ea039407983a7073a0b5c22a80a3006e01dc16788a3005e01240b2811d00d2072c3f692570362009c0148db483971d24404845b1cbd06c64aa845b26fe389a0b2c1bd02221ecc33f84b31d8103ce767845b1dd5039605181cb006e001c1d3839d0c0a0394017806d05aa03cc9b5839d074e0b5403b811d14e5039603a8455014b0b3c003407580ea028c0728ec1014a001c810803681cb039401b867d000d03d64ac891d128209640f4837f138903ce32c922681cb072c0518075005e03940248ec10c0a01c403680f281cb00dc072823100ea028c01b800704160292072c075014600dc003846f2042029636b8ece80eb028c01b800700a201d40138029014a36d46e188a31b8a00043cf91d3251e374432b86d723223732052c007006e072c03a802b0c5e029400282cf08f2128c727843909c217940008f970f49029600381cb037607043ef407580ea08f421d80a303960294072867f0f6612cc77540e5840206fc0e09258814b02cc028841d0362) (q (ReplayFast.packedGroup 6 0x1ce439b81ff0c82187c321865d24aa49663718e64a4ab495492c86e31df24ac476152598dc63ac292ac6b924aa1b8c76f5255914a494e3718ef2a4a31b4c925c6e31ddd446e1e5911aa3a30a0c8e850c58ed24bba857c6970d2a2a9a854c3c903993dd60f1830e9edf176c1f981e29ec73d8c7b790af08b643127b7c45f08ca42a27b1cf751ede115c7b15249805601f2921c04f00f947fe32991fea4830aa42744f2387923c8a919c5d9250148a606d82a2a43b1a5c5e1475b87e61d6a88dc7730e95154e2d785532235486e1bd8d98a4330f1c14a52138b422892906c2e508151c261b3840a8d3f1a7c384874ea4171ccc133921b0e99481e356870325e920a61ba88288f0700ac3c14e4986ee392220ac3c908292a6e0a48a9a910b167c4424bd587d62f52283c5af0a0d01d601880748cff01c433f5205874e001c345839505491e6e3af879a839737940e551f987a64a5a5efc16117bd05b602e816ca3ef0f9c63342f7837e0bda228c52908a131ce1f083dd07b631ca8f9c32920660c9a868c32b071e0d7247cc8f921a147be00b800f01d91f8e0a387e2a3bf07bc5c94bab8b92172c2e28baaa3b713f4195445180e211428ebc6670c3d472e64a854319390c5e2518316a3671d4429a51ab8c1611428d4c3d10e9d468e1cc838f065146660ff919885e317043a7414f80260bc40a7821aa333080c150518f8b3a166c68851858d16001a3f1c4dd0fc545962ce859b1541457e14182811f1945363198436a2871c6c691513d8b4216742cd8b3aa2732e8c2a18ba6a26b35ac2a18d60a25f0cf45f14ecd86fa056c7664f6583fe3d92892c0d500451f8e17887e2a21307ac0f68b30a20b2e4c0f78ac4943f2a2c0f78a1e9487290c0f78a16901320240f681ef1571434649a81eb121d23e60f681ef11f142f604e8120901320245b24941807a25027b2c20104b12af684f90bd08c23d9252bcabd14ae2ca255ec1ed03de2af2404c1eb159d10c631c8430862f18e44044311862e0c4250ed0d11a45285650e81ef03da285280dc5e12035438630a860b0e19361e0ff82051b0d072606c81c89b0f18743088d869b2334742a48d0c9b1b36446c6881e9a83167c2ce859b1a8143462a18d1c9b8b15fc099415d9b8a057285ac5c50a3540f62dd8674a0470064007815e8fe74c043f9874ca03b02640904de19bc2232280ac2a500864a1a7f8c74d22a61f7a7e6d1530e813e9e1758d4a9f4305f411b835e842f48cc10b81cc9f2f07443894f8f8c5e45827bdc63f0e1d3c8e2dd81d282170dcc1bc82f88093042c0244bd997c22f641b38be88df303740a881cc86ab0d5437c4dc78022371a086c011001e0432085c01d0032042a78ec25b04b2027c33846f9825a1be210ac37d042a025412c46f98df20be211ed1730d1608f278cc3bb0b4e3dea789c4d30f5d3c4607893509dbb16fc0a88edc9c9305cc7244f0da24a10aa784c3b706ce1ab4780d13923a90e2e133838a9dfb0dd420c4ef782ce1f92522c17f00c206b23adc5dd14891cf61f3875a84fb0ee413e830705fa1cf2778c0b322c53bae15d90489dcb0ec41864ee180860a7a76ec0df039d3b5e631836718d93b3e1db87408def198c37b4a2f8b1228ba6a5c26707721e4a454c8a91a961a5c62c48a98d2622a20d8c3d503613b362b191049d930f541d64ec587aa1dfa760c29f0d0218ec3524eb787c63e3a37ac6f50e1d397e6938e5f19f93abe11783f522b53a8e9a587269d3b0fe430b861b0d7a3792706ce0d19f90bde39b82f707593a5e30b861b0d793a4e00e801301cd3a3e3ba92889d170fbc975475b8b9e1d6a743c5570a113a0e1de87de9cff1acc35b8ca49cf7084c07082a29cef00d40734e7387e64532737c2f306b939b6324822a9cd30fcc731c3c7082d397e1b38cd29cb30f6c1f08d008de31bc43924e55a662300a729c6590c3d394637893530e49393e1b38d009c930bcc2364e4786e610621c5c3e30d6a173c81e428b87160bf4145482982f24afa1a3c221068d1f961f3871b243210aa39ec829117e1cf231bc6370fc908fe9a88179047e082a720c2f3075938de1359149070f0a8401f82c58c6a0872160c2c5070e0b0271ac6310ce618543874e3182724cca43dc65b10f538ae2d6813921a1389e305870e9c430f9c94e4e178c621c3a165c2a5054200fc1654e1599fa38466b88e0d8e363592704c3e1253938161d9828c9c03198435e4dff85b60b5c035920a9bef0f4438585b90e9d37ce10d8039064d05a60a981691e4d37c630a86729bdb0f149014deb888e12026f3c271019a44f26f2c20304020b5a6f0c89d0dcd3776918873c84370c9c6e2821a9bb748c414848a18c761a9a3adc71b0eb51c8639c87208ff71fec4504dd98c261a9a6eacdd100de0b526e8c2db05aa373633092a09b9716dc8d44dc7801e043a0b4cdc502d20c9a6e2c3270c7e0caa2bac845103a124c2ba84ea9b8718ec8b0430b87d61ff41854dc184ce0a2a6ddcdaf1a4d36e61f586b5058536de1f981e49b6b198c3924db387e6443a11fc23f06b936be3b38d709b57170498c831f0e9d36a62e990b49b4b018403282d49b4705f49794d9f887247ec020829e882b0fcc20a47858cae1e143924d9d8b12032c0584d998eea10626cac3e725f1363e0f1806903c9362645991170855361e3868328856f) (ReplayFast.packedGroup 6 0xcf439a8ce51a061d8c68240bf872e0e7c39a84110eed017e39b88ea80b7091c128805b08aa02fc02f8f2502da0e941cf83590b16163c29b872682db115489f83a5073e0d642ab8726824f1404386405f817e017c02d845504a2091c2a682290b16163c29f913f114a138427f81271d7a39e471e8e1b250a3cd2093c397074a0cac930839f06b2193472e8e251d5a381c75d812702d91936930864d1c3e39847018e75067e14641848cae8c9b0cf43268e3b1bfa38a431283090dde1c143d5464d9f4a1fac438864d0a323b549428e0a8c9b0cf439a924519f232bc38f87011c3108a62c5858f0a7e0e941cf835904523b1c7568e611c523b6419d851319ed153605f805b08aa162c2c7854d0a7245c22fdc2b318d5153605f8251072e162c1cf85830822078c320853d0a66441c04c85610a5114ce320864c827f04fc54a4529942a28e454981e9144502fe02d8455017e14cc29492e68a670e941cf824704a2016c22a80bf0d360d6c1d492830cbe0b5c2998e671d1a3acc782843b1e0514ce12380bf2506197c02d845504a21a6c02f846308eb0ea41cf82d7074a0d6c77c8e891cca3ac4777843b867a0ff61598c6e817f017c02d8199017e08a622e822588b23b7a05fcec708c63b0a02fc251048e095475a8e6b00be3b2c05f833d1e2a4a0c32e9296817f3a4475a8397073e02fc208840319c902fe73583a9073e0e941ad92830cba0b5c7878e9105663ad41cb839f0822100c63f405f84aa3a441238e6b00b61154128805f017e0acc1588f0f015a37ba05fce6b1d6a38cc19d83a5073e0d6422a83a9044a02b416b80be844b39ac75a8e3306760e941cf835907520b5405fce911d6a0e5c1cf80be80bf017c12a82471cd6094475a805b08aa1a6c78a833d074a0e7c1ad8e9107520e5c95c82d7017f10442018c6680bf095474882471cd60acc95c8f0e80b7095402d805f017e3b2a02fc05b04aa20f436282511d6a091c7358e9100be38cc8e9805d0ca613a43d591ff0e921b3c15483330876142c93c8f0e817f0954123825100b64954748405f8e720164458833b0e92190c11292671e1d016e41e91d30d8a09441238739073e0e9405f805f06b2016c324913307fa08a439b858b0b1e38946eb806108ea38f495b8e290a6e017439687490cba38e223ace2f0b16163c38b833d256214e41138e2905664b9471c43fda26619241fe8e251bae14cc71e833d0f56089c71482b308ea02b471c45338f8238a402e84e923fe1d24154850b24f238e21fec6490e7208a602c88b124c608a43a48eb91d7a0aa433b405b848e0e941cf825100be0d6441e91d30e6e387c1fe92611cc2016c2fd84451cf2142c396865d0a990ff602f82471c3e094472e83a5073e0d642c5858f2506198c73c83fd1cce14e4289833f013e33a21fec58b073e11d47ba405f80be0ce6321928280bf091c128883d017e1b1439b805f067244cc114822b05520ccc21d83fd0cc614cc39643fda3a61b143a4822b066608a415487270e72142c22283fc88770ccc41e86c50e92474c128843b1d7a3ae495c8ead251e0664759443b907a1b143a491d304a20e5c2c5839f0b0602046fc8f2f2572104476c840323fe142c0c883131c36441c04f8099164e20dc0e28dd28673017c123883d23a60ce473084450a161cbc94a843a8e5f39842a6ce710956399221dce79251e06647334339848e094441e80bf24a2224443692830c1611c429e84e125ce142c294854d1ccd017e02f918106710ff633b8ed28673091c128883d017e0ce41cb839f0822100c04f80991515017e1238251107a02fc02f8339074a0e7c1ad83970822100c1fe8e7919ca027c1878d0f0e3605ec68543fd80ba3b6419e8ce486733ab402e8e5c855b399402e8ec280bf0e7c123825102c220f405f8077072e1cbc21d8ced1bc603c443c92b914e2088c1f18e5d1aee39e402f8e71250e0ce415687ad07fa10446864a71873e0ea416b887914e2321c943ce671cba39941cb858b073e160c94352b98e72197c35e4a7190f24ae46438eb31d62162c2c1809d0be2179453852b990f20e5c2c5839f0b060cf47828ef9190e4a1e04e84110be217942018a929bc733b41238251107a02fc3629259226637e419e8de299db027c1238251074a0e7c1ad8cea817f1b141cf83a51cb63a04324928706b63a9c19e80810f56089c02a8e85017e377a43cc47510f102fe23880bf19da1aec74d52878d8a474c9438e85256f198c941528789d21eac8ff82a90666142c93c8e9b09563a2241ec251048e09540ff888d107a3a4472d8e81250e3a9c32486b91d3e1ce4934865d25533a6c953c6d11d114a1e32486b91d3e4a0c4528e8d1d124ac493ac6d11d0a197c74d483d911a0944123825524a23ad473592751d9620f4958887d1dfe0664719483d84aa091c128888d24a239ac93a8ecb0ca6017478a928704521fb441e91ff0a164a5c94ac65d25294a5e78784ab1dc54a5639b8722a523182c391528784aa3c541238e6b0e720aa415986771e1d4a0e39c873703fe190430f527584aa091c1289254a4cf0aa436352559cd63ad439c83a90b261cdc1d5858b073e160c1d281ff0c8211c437b861f1e2a0d6c32f833d05ae3c3c1598c68a4a31ce439b81ff24aa190430f865f24a13c7e36d86b91e3d495692a9250a4c3191c3248e60a4ab)))) (q (q (ReplayFast.packedGroup 6 0x25ba072c41908220f2c3ba405b8b66446a013c1ff0e6e1ce402d81950c820c5494182fb004e05b476f82291d62091c2708e8901ca3b8c15691fd08750ab639c85930756162c2c18e65055a14f437b8d9b045a3be2156ce651d864ac43698ef90cba3bba072c02704523ac40b68edf2506065407286570cb63b0c77c92b11cc9091e013816d1dbe4a0c0ca82471dc6039432b865b0559091e013816d1dbe4a0c0ca82471dde197c330865d055b3b0c15692d71df1091e35886d4845305b40138edf00b60c5432085830b1e0c741128ef30a12383c2738bfa82db05b401382291dc505b60b6805b062a0e5c1d28479114613fa114c02707fa3bcc312816d004e3ac4941805b062a06541cb83a50dfe0cac2998ec31d121b4c77786610cba39941148ef882db009c32087390e6e05b48fe86b9250605b432d80271dc505b6013805b02da3b8c23c867882db05b4013805b1df20c5418e8ef31cca06543128fbd111a1b14931819b1c5905b6941865d0cae009c744843b1dc5009e013805b032a4af2013c0272506091c0b68ecb1d0a195436b8ed2848f009c19c92830cbe1802013d283004e1ce439b864123fa196c30084ab1e1d009e94180271b26091c36b8da10caa369a013c55f2506065402d86c90dc61b5c3218f0f1e36195c45b86651e5e009c2ff84c91e0611e4258913e8c874a0c321819500b619547858e6b116e3724013924f11591b26028855f2506016c0ca8e951cb622dc6df80270d923a44300807d0f3e1b1492086c28d9319542558e9a8d7b1c6c60546658956373a2afd2830db21b743658e910caa3a6a202c2a9080912c65f8855f180511d62588822865f1cdc33283510e4909262c5839f1ee908a602e889e844b010c7e34195832a115402d8678832b08a41128249032a3682114c2250492479c6cd84611d85089602d8397074a08941148314844b115402d82490cf208941978ec308ba3b8a197c46308ae3b2a112cec7044a3bfa124c32f049205b402d87390b260eac1cb858b0b060e942c781ff0c820c54941853d0e861bdc32f815b0452142420d860108e908a64528228865f0cbc0b6c0e502d90cbe23392830cbe1ae2124d2830cbe369c0728da10da2366a114c19f065d03960ff86350c99016e072822908aa49bc114870101ca092402d8d971d96119c76142298e0208a40728e8504923b2c39c86d31c023b4a114c1ff01ca1d0c31d8667049208a47488e950e721b2435e8e9a84530394124822903fe1d0c31d8ee30c7f1b6c77342298e02039412481ff045218fc3a18ecb06731b8c742422981ca1c14114868b06721cb438080e504923b2c3d68e8484530ce4396870101ca07fc39786410e8608a476a47ada0723c7a3a1c7390e6e475a397c70101ca092439c873703fe3b2c78586670c76187a396c70101ca016c6cb87058cce4a0a380c70101ca092439c87370c8247f494b470181ca1ce439b864123fa1b5630086b988763a22300c6e30da23a6a2fdc7370cca0d5c3964229a0721ae20aec73702b903960728e5b24b208a2293c7371b690396072805b1b2608a4123c6e31b35057633185270e45039611485fb08c20394362888d02ba091c300928b1d3d18060ae822901ca1b1444685fb08c2091c114922d0c4a494a2fdc229250617ec37192748bf73a24761865f08771b4c77740e5809e08a4072845508ce118474491330e923bbc76180ad1bd1101639c8bb6848f1cdc39a824681cb08a40ae87390b261cdc1d5858b0b061cd40ff864101ca10142fd86f71d4e1d0c21d45fb880a1cdc39a8e85251610ee1238e9e880b4a0c44691d3254e3a6c32f865d1d0a3a9c93186011c46066c74640e5809e08a43a480e52495094690a924281cb08a492780e4848f0c747bd422982ba094c7488ee304521b5c787422982ba094c77182291cd60944123928304a63b2c02d8da103fe197478a887d1c66011c20285ff03363bfa202c069004e00a46e490671c25094639c83a9073e0b546f786c7095a197c765422982ba094c02d8da1045206560ca8eca84530574129816c832b116c771416da506197c7878e910dae3b8a0aec15d00b609820aec43b0bf608a41cb858b073e0e942c781ff0c6a193494186570cda19541ad816d080a14d405f841304a21cdc1cb8735074a155c0ca815c880b02fc39a8ceb1a7634f469b875f0e363ce2128d11f1a1905b61d2839f06b607fc31a864d227e05b41288ed882db0e941cf835b072e117c22d80bf08263bec36a88a309fa0cac380816d1cb6380c2028e748e033a9c70d8f35080b10141848cba8dab3c140b68e668a03175c3e9443b8a0217ec02d8da12506362c6c983a9073e0e9432b865506b636b416b843b1b4d1b3e29587228637194c02e87370e460c6c392464d8e721cdc72943fd8c821cdc39a83fc8bf74a0c2808eb50caa3a0475c80bf0daa3afa2a6c6b31911140602d866904c113fe8ed913e87fb13f438642478cbe4a0a114c3a5073e0d6402d83a90b16163c130805f2506195432c82d70a7e08a475e8e791d4e38f4797833b07f908a61cf83a506b208a4123825187520e7c16b8e851cc210ec769424787520e7c16b82471c3e39c419f851918de1ad467d4247867a091c71c8c6f0566388a123c33d0a3233da114c3a9073e0b5c1d283591d0239747128ead1d720d1428c85fa82db) (ReplayFast.packedGroup 6 0x66c71f40f58e6e020632b872280ff01f478b806500fe39f41268bf080ff01f478b87390e6e01fc79986550c66276430f407f8d6208841d4839f1d560b5c159854c80fb01f403f8f3280fb005476d807d1e0e1cdc2c5858f010239f446180151db601f4783845d0b16163c79c85350f7d020622e80271cae189c02e80811e723aa493b928e810311746fe407f8da63aaa03ec07d1b62005407a8eda80fb068c03240158e721cdc03e8f0704923c5c32c86332402187c72680150aae10da03ec07f0cb23c5c040807d00fe199c32c81271cfa089c0a18db0824f3ce473e85410b160e7c1d2858f1c7e14e41b18513068a33da03fc54100fa3ce40138e570b16163c03f8f170c4e049c754888d0d8a094471f853924c615cc73e425180fa3ce403f8f17004e395c31381271d52223c8ce81431b6200ac28182271cfa08043a1863914e1089e0138e571e723c5c3138ea9005609420a1c19700c9049e03f8f170103118c77d407f8e721cdc3199201089d01f603e8f170cc644ec39c87370c66480203ec66300fa49cc6d8407d8d3638fc032815d1e0e009c72b802b009a11a403f879f0d8a0cbc2938e7d066639b2032c0651b62050c0408f17024e01f407ac02701ea395a093cf3901023c5c0a180651b62009c72b80f51db6049c13192c4824f3afc0138e7d04be44ba040cebf004e395c0328db1072e0e940408f07024e3ce41138f3706520c1c65f89a7045a117c19d8e7c844f049c79c80651b62020478380271cae00ac39c87370c62089c30f864d0cb63b6c15c8e7c844f049c79c80651b623afc0138e57040239f4116830520663872093c14300bd02060a1808100be3ce2040cebf0a4a050c01387390e6e0e5c1d28127065232cc4d3833d010239f20a1c0651b620c6c10082271db61d0c0138e571d7e00ac19981430c7a3cda19dcedb0c661d0a113c31b04021ce439b8227004e395c03280f51b610c6e1998ebf004e395c0328db100560e7c1d28e7d06b60d6434d8edb0f561fa43f6919d24ae3e543c18f371e0e1014295820f1f86189c78b407d8a4e3b6a032cebf0752162c1cf83a50b1e3aac03e806100ca019c0318dfb05aa39f476d8e3f06b20ac419d83691e7214fc28c8c6a80fb3afc03e831b0a4a104c0138397074a049c19485fb049e2f6a2fdc737073e0e941ad83590cae1b3a093c0270e6e0e5c39a83a5024d14960138e570e6e1cd417d83071c2e3cda209c31b00fa009c1cb87370e6a0e9420981278c62049c70b441380be3ce475f8027072e0e941948bdb049e39f419e8cb2880b009c72b873505f60c1c1828f370f12387218dcf1704933aac3718efa80fb01f473e926f0e6e162c2c78249118614d2124cf071db60c6c12485fb0f7e3ce218dc2010e721cdc22e82279e2e020632d86330c3d01f67838ebf00fa38fc1138edb01021492113c39f074a08841ac85271c7e088478380271d7e162c2c78f390a72144c726825b17bd01f611080271d7e3aac1cb839f08260e9403e87eb10e2089c34d8f3906b6194419e831b04b62f8a18dc7390e6e393432c850b0e3e1bbc79b86310c3e100c4d542279d7e3aac783807d0fd646b41108397073e104c1d48edb0636089c79982d7056602042018c7486d3009c39b8bc711d635fa18dcebf004e395c79c833d03220da470e42278cba0c6c040c4571df501f639c807d1db60174274874901020aa479986771e7101f634d8f390ca20cf403e8227080a3cca6fec65d063537e615282a1014e464a55dc26b04860fd41d6846d000e01a434593650541292655d8a4915da07a45ba4def819244925cdc0d12061295e31d816a805f295c5cd802f167d2dce34b8aec95772aec0f581ed15c52aee55d81ef16e537a60a992de9bc70fdc0bc83711c95375e97e93189ba704149a84dcf90b6211a23ac5cf0e66134c2cd85eb10fe445c43087570ea6146c1c484749b930e548c291729b7f1df40d8485587f221526dac5c91b5b13446d3c6650e9936862ee81fc9b37160c2c585f499d30fbc674436f86de46926cbc5c90e99362e7d88eeb210535de1f8915a9a1f0f1c9984d0b81ae0a7a676c761101d33a61b78e4a995f0fc42824c898a8619925dbc3eb24152c9e8e4833895270a24140906495171dd420b4a719e520a0c755487d875221f2321c6430d4928e68a9880e84830f1c1204a2386ea1f9a093c127064d25be1e38e7283fb04140fe48b19f9a4c82456c393069e0b5244fc1a3024522460788b0a90fb009c15042418c0209043f34879804e0ea41cb82a0907b0bbc10d4819887a12d2404c76f18751f4e04d81208f9f130c24288188e5f072493d872e8f5b130c97d472f8d524bfa0eac3d703a91b561e286d48e5b16fc99c470586f61062380c3bd22821ab237bc09b035d1b56177836f06551b26260856c8d7317248624665a36e17aa106c7cf04190eae1d5830e8c87038c35346418bb214d2258c4b120b118ae2ec853681df0fcc077460187e247922c9c62b23a1157e1fc934a8a6715f488341fd87f207920fdc1fb03fa1e4a27fc5ad256a1f82270c3f903c512c683785191fb510ee30586130d5101f619e82b3044d012e025846700f90e8e028802b07450ff61e490008757176c2f9433987821a542cf8740863b45ec75142ada5461422123d16f0bd508a60f58b6c832b16bc2f8416d9012)) (q (ReplayFast.packedGroup 6 0x724354874f11861afe35f887c918724ac0f68bdf12b11afe2e0874f0c2218744fc4385871e0e1400f80870fb623c435f81e9076a256c43e836523aa20b488b877d0b6623f4461894a91fb1f6c5ea46bf8c36185c35f838f070a23c4308891512ba23f435a927b0392253c35489570d2e41e248ac01f010e21f41b289150b661df248ac8f1122a49ec48f4915871e23c448a81c9123d2456043801f0efa186c1c783850c221aa43a7897b125e2f7c48a492f8fb60ecc8ea882f22da1a5c30d86170d7e41e41478ef115210e163ed88f10c3618444a8892f120617048b1931924f6072405981350e3e257c354898906ca1d3c6d586970dfe0e144c1492f91e207bc0f48991125e24762d988c38bb617c4392c6170c2208040ff80990aca24720eec2e5129d020e4a982e312a101f617186b72105007e4ad87db003e23c41c788c31026186c30b86bf210618741fb87252112080482481ff201e02647aa802b01063f840ee807c91871cbc04388f10c2218743df85b30e96266c38f837d1185266e4a988fd03d224aa00fc8f1010e0e3c397801f0d83254c47e82e303d22544409892a803f23c43ed8087071e1cbc30b8611040207fc38f809906ee0974338801f10261efc15ac5650bed007e00f812080fb080415a899a803f186c30b86c10036187400f811503ba1c9403e8bc705c6266e359899a80fb08040ff904120a23e0c7f9807d220527e66d58f96936b16cc90847db8fb61d9450747db9afe28044da89c90fb625124dac9f90b661d7492d89b493f316cc3ae8dc8936b35fc3ae87351392283c4fc83cb21f61acc8a5899507de03e498989b48e5f23c430d86110e5d35fe3b38a0e98eb0d9c1758ee497bf184430e93411f2d2f1e4c386b513a11f6e0de87350fb5234646888ef03da2382548c9030d6a249a538cde12641296e3b0842a94af14e448f878d83de280229cc78d0ab6176430b861d11fe45ec0bd87250a7228262bf921091ff23fc48f48b584ce1adc45a883492cf46148cc478d923e1e348bd88ff83d22512446c20503fe259a3c6c78d06ca22323c6ca0f11fe1e344fc842b13691e3647f891f03d21e344a248ff8ec628223c6c8cd1066231488c83e1123e0ed42058a090f1a1fa62d7856124211e3648f88f11e920fec3c687e903fe080c3f0868b221a23fa4f8c5b12421259e193815b1b0d21c6438896693b315642fb48098b3e20224dcc1610a39204e100820307f2204a4d5c5c90eb1267e3b68a08923b19c412e46778cee280203ac0751f9107562e081d491af238417288d691ff23fc4af82e5130d23fe17082e312d523e63af874c91d71aec07c931291871c4c2b085f6856b1ac46c582b505663eb2447c2eb176d22364ad887d8e3e23c2438c6951371204650487e98fd2269a043c811010e256a409c10505a920464ad809911e11fa638189f0810f08040ff80868fb70fcc1e5914a8f7f23e447f891c8f13442c8ea4783933e3a0c4df47498b62497a3a1c1610fc91a9630d861101c60f4c35291988e3f02647b246ef91c207a446746cf83761cd41eb914a86b30e3c1ac469b939219de3b78a088cd7130c9324661812a084c12c464d8e16204a31fc659253d18868578a590d2629822fdc0070d16296a2c7c6a30ee9153616d8de50211039e00b800f01cd14fe1f9932888a3005c007845086570bbc1b8832a8a571cc42d287ae8a4f176c15c452587f2409a25dc43d0975140e1fc810503bd129e16f91d488a3176c2a5810103c1113e3188810880b0f242da84e5080a441a209c733094e12ac3d788c50ea510167b783690b290e7e135839e874b09ac8c1839f85aa452452b829e872f02640d7408d812e02340114369814e00f4344435383ca0cee1c781d2865f16cc2ed83d7220e13940c4902703c6029c344432980da113218dc3ed0ebe4a72182c4d30b8a147215cc5b10be909460b9817d1bdd093e0208317087218f43a740ab8d0602ac245424b88b60002124cf49061d08ee26982278b4a481a0fac03b086505763ed835d0475050e45980bfa22e2f52025d153095d005602580bf0029049e32d824f1b0503d6028845f1f3901fe027924880cb009c722404b80ca01fc748804b00fe0194954858b073e0e947488e5b1d1203d40938463015a197c7468ddf02ba11440f28ea706c6388c0ec8345171103d674880271c8a189c72d864917e234f4335825d111a1b148e980f520523a1207ac73700ba11143d5850b0e364634753404b80fe0194113858b073e3a44744804b01ea07dc23381a31b2503d62c5839f015a07d4093834f1ee9012e39b873923fa188407a8e891d1a118c6ef804b028612b4742404b88c6009c722824b1b2600ac025925711263aa41978ea6844f01fc03292a91d21050e2c5839f25b23dd2093ce911d12116474240f58e72198416886c680ff019403f80f51dc61b7478540f580fe1b8c31f407f80fe1ce439a86390d4d01fe01383a9072e0a7c167887c80fb00ac0414065802a19e439a837f0eed017e35b86b3193d005603e8f17002a01942c5858f00fe195c02f80f506a614dc1138a9080ff01fc00a8edb0b16163c09385350a7e06640a14227802a3b6c03f807d044e3c5a093c12700fe2ff403e8f17002a3b6c113c06504ae050e6d8845b1df5049e03e8f17002a3b6c032850b01ea3ce428785191e0e) (q (ReplayFast.packedGroup 6 0x241648289ca9217203c34c89099176212424c4907903a13b2482c195128e101449049038bb616d42fa4871928e06565088195056a1dcc4e5819510e207a447989e716722482471c9e31672246a438c5650bee1d742eb841d083e21c246dc41d083e238c483852b062121c626192e10a571acc87b45218842107438d8520832b282c0ca88710aca17dc211852a90e3240c39881b50842107c2ea89050afa21c44e088db13a521c639881b50842107c48589090b5a0f0c438490ba2d202cc4f387310842107c2d4882310861a4c24c49098e6206d4210841f122e24a446dc5a911b5241648185d50e6215940da8421083e17c438885990b6a208c3d788e11166231448587df077a0f0c4848929263e1d34482490b91562442470c9e1122e0f0c47049078986239a481c56511ff1d742fb41958aca17dc2ea819491fb026c09148e18e62108420f85a510e3208c45988e0832b1d7450587310aca06d4210841f10e2208c4598c3b0dfe06544f986ad13524d044784195832a161c91b88f183d22482477c09b034d23863ef89e691b70fb446bd07d253914ae3ae81b50842107c4f985d5142214ac46292e091a316b42d48916919f107420f84b50d6623da455c6930fc113fe34984fe90e3282c2d485a513ce108c4f94813a09a209a2b5c6ff00b513d62ee928089e313c42b584f4902346fc408876f0ed235d2408d1bf1a5a1d84697478d883e10843d7475b80da3932397c5b30e9d1ca630e8fd301610f368af83cc8e4b051430e469b99a6356c3818d6e8d130ecc906436187ea0dcc1b0467782f24d440d280fd02020e1211bc0db16c5000623380008037006c11b464d803619321b4c01b06d1114600d8450811b006c046425180360942202c01b0809187e00d8df88c3b006c5cd461b803637ba30bc01b0d11184600d875a8a97006c4a0414b8036052a1cec01b0a95042600d81088307006c0c143858036461a102c01b25b9080e00d839c8403006c93441ff803646ea043c01b0c3d008e00d802280b3016490b40838682036403cd2d10e9101d60e681cf071e00862be81e2803f16d42f8401b8f1a006c00f808311e201d42f08087040607fc35f8813040a008203ac0830bc2007c043877f0c22007c30e895b0f1a020c478869b0e1e02642f080870cee08040ff900f20923d54843802b009e01e440887a102aa467403a428387d64482102c9c905be2652041c01b12b61e3450085b501060e3c8838205034222aa102c20103fe09640cf88aa8107176c10081ff03c648445dc819904b1007e00f878c804325ac4bf89770ede020a00dc95b0f1a0a0c04386170c22080430e81ff040a007c78e877f0d360ddc2da870f119e204400d88d70e4a48ba00dc6110c361a9c83d8871266e080482286170036008430e818f0e523f741a2908485071cbc14186110c3a1a6c3878a8302aa021c30b8201003600840ff8f1d06ee233c0c788d10132097443a81a68507184430e869b0e1e021c30d81ff10220814353838521fa410c1419086919f16d42b0815501d21422367c0d902450a0e1418082803f007c367489f8b6a4cda44dc56103291e3604389c914ae247c0f4895b128a23c448e878c911b0f3c0e447db8d2a13242cf889a8f7f099c6dc472f87ae1cba3cdc3c1101e1a648ae46c18b3e4724356469b879e1b0233bc69b0cee27123c1d2c523651c7e2de874e8ddf156491d46a984c200e412d45338a66078a352c50b255d0bc61eb82f08d3f0dd4393433b83c2077c2be833a8c9b06fc96e92048bf70c541514539827208ea1d2cbeb15b207a45b6423787ea09ac16a82370e6a0f541d292dd037e39021d2c3d50e6a0fd41359205235e0e9224fc09b03590f365498f8a87530d0c8fc4205840a1a92182c54306090e2e2ab864c853b0b8414e43838eca365a1b7c0b30bf50cbe367832e86730fbc1b743118ece382215dc5bd0d3d071e1cd81c68157127c05542898ed60ce213ec28904f90ade15d82b686171ccc18543038ba61e6a157c3b907150aae1e18e3085170e0c145429d87822a72139c0270621071e1d48272826f0f5435191a6810725ec102808312f61a9414e8137038e1f6c46d41c7838e3a74377429d8d4a0f1c0e3829d0d4a0aac47788e103de233a155c6a50d510a7635288130d521efa0e3c903130e07bc29c8990810725ec100820303fe0aa4043888d11e21afc171890f0366020c1028137139a0ebc1e687310b5a269c14e82a30166036c4df87830d2622cc45e904f207e1e5c15582af038e0c0c40f429d840a04dc4e681ff04061afc487868b053a1f8445991170e3e27146cb89d08e3f1c7c44f922e840b0f544b38204911b223447846ef91a21bbc29c8934911b021c10181ff0d7e22343df88fd233204dc3458007040923f60ff82030d7e0f54354488d83fe080c35f8087037a081435481bd040a04dc0438ec4840b080c102801f10fb1cd476447db84023a5c6bb46c186fa223235fc3d31a151aa629c89c8826f186c308820303fe0a7c09b9198870b267c4e441dd8aca484200fc08713920e3c478861b0c220e1400f927b0392077435486be803f0e1404388f10d820e14201801f11e21f6c48e933c8fb7021c43e87db0f7e16cc1bb837d266e25140f489271216241c48c88c385d63bda1c2c38f11e20e1440988ff11e2186c30885c124f6) (ReplayFast.packedGroup 6 0x72447b41f78842107c47f419592a6243c03b81f7032a17441d58167137a0fbc0b088d70b4e06cc4ae837508024cb41c88a1312ae0d721d5c8d70b4e06cc4878421083a147447888630e622074509856b09d5065646b81950a8a276a0fbc19513b6235c03b8545129a256c48788d7083a107c2ca8f6f01e2058408e4077921e235c210873303ee173c1d581b30b4e254442b807708d61514488891f09da13ac0b0871b026a04e437f8f6f12661b54498446b8b9e1ccc3c68863121e065449c8f6f02c214848bd89ac80ef06540eb830f075607dc46b85a70366254442b884112b6243c210841d0a8a11ac48884ed00ee058409a8139034a0dec4d443ab9242233c2d884f103ee173c4ae890f11ae065420283ab127215144ac43ab921e233c2d888af026a257427881f711ae065421081b512a2215c1d584ec919f13c40fb85cf12ba256c48788d7032a233c48d88fb13aa245c2a285b5080a256247dc4f103ee173c48788d7032a108449181b51202210c423886110b623ec2da8405115e24e409a854509d923ee48788d7032a108420e891311f615144dc8f6e920325744ad890f083e124424986990166178c4808e6911f5248e27881f712ba256c487841f12a2210c24884930d161a6405985e312020f1c05e8e629237243c20f89e91246178c20280b31292124c0da89511085233e0fb895d12b6235c0ca85b3119e0eae2a085450755233e487805b0dfe161434585cf11ae108420e841f09d6215c42e886112a2212428e81b5092205847b7893a89e307dc2e7895b083a107c2788857109a1acc25a44f189e2209e4ae896689e3235c2d28599121e282c02d86ff09e204d4457892083ef1ccc4ae895b121e235c0fb895f1236252c2da8405115e24fc09a88270b4616944f189fd1672016c2fb88cf0dfe1504427881d09e1209e0fb890f080a24fc0da85b5115e04d44ae88d70842107c413885b09da259e2a085f692bf1ccc4ae895b121e235c0fb841d083e06cc2d385d30f1a213c25b84b501e21ac435d898f07e2448c800495d83ee27ec4ae89211422173c399890f0ee61d7446b81b30b4e24bc4a8878d136e22cc4628a0b11f220d44cb8a2312f9257648781c30b6a101445781351422254c487894b11ae25742d28731032a108420f89db128e15140da88da92bb243c3b98a0a92b7065426389da92b3243c46b8421083a22bc1e48135080213b442b886112a2146c0da871b1265255e3988717123d254e0fb89fa92a3108420f87330b9e208a46bc8d71421247e210841d123d235e48788d7129f16444f948d791ae24824a5c1f70b9e175c48d8405127d235e4a5890f13e6251c2b083ed0bee06cc3ae8773141616b446b494b921e07dc7b7917b02c227cc4fd89b70a0e173c290875d0f22231c21549118e66173c47848ff8b46124c6e784ec919f175446741f78ab607da468c59113c107de2ec801f03ed1fe620f85a9256a203a0fbca110bb225140fb452b8b661dcc2f941f78ff207dc0d9852b0eba1d7c2f985b3124507de0ca88ff03ed1fe62cc87f90be514ae0d983890a56245a0fbc6b30ba61ccc20e841f0f1a235c42783d9097a12d407884c703ed1fe63fc88d10ee624442d589c091a3234449185ab13d125162ec92e2921f1fe44e548f1884210744874871885e008a3fcca1111e61fe44f3842111e215044a2872d1672072409a8a0b079e1d8c4d4822710e1251647885410e66108420e841f124206cc2ad887113f6169c2e7882710b61e4427684eb0a3a146c09a81390dfe058438b871b135226dc177837121a123c647987f913ce16c49088947032a23c4041cedd01050cc629b8663066124763998421083e24724a0c421126b1ab438191e2923f1e349104919a632282a46dc33709d91fe63fc8a110ece0f7c29548718ac227ca3fcc8710ff224a41f0891e8ff324648b180b3128e0cbc1fc83d9091a0fec0ca87f92536236a3fcc91f13be26744c084cd0d2e0ecc9808ae50ff1247e3b3852a86170c2c3f8452b883a107c26185d30a564a7248cca0b083e1a4c3b685a9076e1f7c45d884909861242438c947091a0fec43888db91b623da438c8710b5606cc7a4891f1e920654210841d083e1b0c48c83dd11ae1adc228893513fe11342e68ed10f5e213c26184b4926b156c4da492f8e66108420f892e923f21c42d581b3091a247c1f088d6925f173c83e842a91af1ccc210841f11ad2466210841f133a1ccc1f088d78ba6235a438c767142106560ca894710e216c40ee487183ba23cc2ed81fd0d8621c42cc85b50b66246448fc99d142627ac453c2e3076e1db426188a692331ccc210841f0ba61acc18888c50f5e06cc77484c3122d24562ac86ef0bee24162d98776914f1adc45348db8ba6236a470c6ff09d521c64798a110ba624144e588710a7e165407885db03fa284448a854125c617dc3ae891f07861c4448c88e0923f107c4974915942221c42ed89cb03fa16540788f6f02c214fc482841f122a15644ec92e30eba247c497c99913d21aec495c3eb124f130c6d4491f920a272c438853f1ede058450889150ba624141e189cb13b21d7443885db0ab24b8c29f871112322844470c733038606cc210841f1046238445987de923b2f542e9907c923316b42d389f4922b1ccc0d98421083a282c4fd85ad0ba6243e3c688630a39)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x167c3988421083e0eac19b902f1e4e02cc46981b510461794421849311cd0eae2a08499066f0eac3b085c90b3e1cc4210841f10460cda24cc1530fc63c9c30e817f010a069a1d5c1b5128d0cde45986ad135101d603a934f02a2051447b411d84ce0a0a077c6990ff102fe08e89211422065424c89fb11e603bc05f414b87a649aa05fc76100ea02fc2cf841f0842172439981b5104621fc2f5872d0a7902fe396859f0ec2052c0e680b301ae02fc47f414b8e5a0f241e784f11262209c49e407582f64d2c9a7807507320e3c08091071b8a1872077c7610b921ccc09a80ef008a05541d58827066e06d40a98145029624c21d5c9c303da05440a2893d029723dc9a740ef826a167c2e487330842107c98180bf036a208c19b88b311a233b498180a5008a2a0c981843923f625d431c80d7054502fe2cf841f260602fc85480b301ae034407740bfa606167c20f80bf016600f406b80ef818a184449d892d0d32242467640bf826a4c0c3b091690afa16ec1d5893b13c20fcc0778da1017e363c07e814a875745a42dd85c90ade24f426083aa8adf16ec2be81350ec2107c0c583f301de36846c780f101fa052c05f89b1131a0f9c35d84c11b5102fe413856f130a02fc42b44999242246424c89cb023a27ec5088733032a172409a892102aa145c4f98947036a1b5224cca11032a1da4490811d03da178c4fe88ed0fea238c4f684c10931178e2f1894911a61fd459c82f08bc705ec9a5934f07320e3c1fc81d10cfa05440a285e311ee237233ed31900ea441c47a80d10afe04cc47b45e3884204d40a8814511ee23a42cd846b17a90cde210841f0b4a0cdc2b7c4210b4a13b22b5c1ed128d15a62e386c88a7b133c4f344f18b76167c81e81cf016623fa25bc80f05be3c0224cc59d083e1264778849289331084423885b1bad107620e841f0b8e12da20ac4c90bd5047649088f309e201dc08e85910fea46240e88fa907220e3c06880c5060a105424c89e90b3a281224cc0770b3e16a44f24415816601dc210841f082a28144f2894312f21cc40da85d10d32208c4218498882b02cc210841f0b8a10540da8a0b0e6207b4411884310b114860b9817d0c3910564808948860b2a6c47b839d03bd04762788705023a458c98c8189018a051418284150a4224f447b88fb073a27dc7cc89b10e66270c38d87690bc5148698c9163026a02cc210841d09da215c42e8861109242d429081e71275148698c814522c602cc0c488fb0a421c6c0f389ae8a43079c4f54415a632051409a818900ee108420e89ef128613b447d8857140e26cc43085cf0e36146a182c077102627bc2d189e4823b01dc08e85990ad215bc6a0913711ae281208ec0770842107408e813502a205141828949140a27d447d84ed1376215c50988610e3642d2182c11d028a054409a8421083e1cc429e84ed10ae217442f886110921e6418280b301ae105449d85211259105606b80c5016601dc47b839d1f32240442c856b13c90c160a9814502a204d403b83051286269447d833b104e1c0c4d981930eba31d420a89c6860b05140a8841d060a05844a3833b91ee0cea29ec07713de24f447d89b10a7a27dc38d85e2823b01dc210841d023a27bc4fa893d13c2171433e90a9039a01d44e183d302c21dbc4ba851d10d2203a33ec0d1018a236c480411d80ee047450289e5128619f406880c50ad6236c4e3467d80ee108479381cd134a0f4c381897909d6478433e456b80ee107c05980d1018a035c1ce89790a061a644c984990f7a0a3a08ec8f110c625244f489cf023a02cc06880c5073a140c4cc8a130ad6242a08ec41d083e073c0e680750afa0e3c0b081e501e2130408e48638b8a108420e89011e4e07341e9890f10c614740b08075126e24c43b78826921f108440e911909d61c0c4d189a112ca1dbc40749018e62171405980d1018a035c47f839d0a0624044e089eb12e2262c3b785e304ce1aec16f871b05063c444d74901920225b44b089810ede242e0f3908f17a9240620f86990932212445d880f19da1dbc4e948ff883e24dc496893b0ede242a478d0a901a203144a388db873a0082382c4f10e0a0bc450548138b3616744f047058ba206d403b8421083e1cc440991371e4e0d0c2cc80b31046247c478884311661c5c0b081670e0a21640f689790a42279242cc41f12da14844e0470599d21c144d78a7912d1204e39d87310ba206d446b8d4110b223c40b388db102626a246dd32f1361235e03b89ef10262692278c0770b7e23cc1a0930301b244dc8b1872d1dba05141a984f1128628142e689ef134a06d440944f1826a235c50589370ede236a1a9c1d3071e23dc0ef835302ee13c41ce48f7820223da47dd351030e23de07e802291b7108449e82271261235e2e28859119f07b44e74859836a07b44e18813134121061fc810903bd209e2d2894090271cc4210841f0b4a1c0c40946d58842107c2cd88da830f04040c345e38b8a108420e90b5123e1e441c4933e8ad71dbc3b48a128a7b27d43b089f68a431a6424c44f18b121ca2178c3d70b82093c0ea8045014a10e431c82f088d7241c462406780ce46ac29e402187e6008445743ab8b3610848b190a9129204d43b081f789da21642f54195940601de413819500ee256c48788d7125216d42f188af079202cc09a81f713d6) (ReplayFast.packedGroup 6 0xe7a4adc09d024525663b28bb484bf08bc12f463b87a609ac06b863a92af09ac35f495381fe040c011495199b2203c60e494f8ee223d24a0c26b128105361e48f23029a18724a6c0d704e500d608f8121006a03b24a5c8531005252635b82e10b75251e0599306900b0b8413383e9090a1adc402482b8b3a214c415930c8ea71dd473446658b9219943a94943a4f62d024a0c3c901ae1afc80a90a8927f0fac3998fa6927b329c4078c1492772adc4078a6292731d7c7f8490184da240246dc00f11b50cde1f583368b771dac2dd49298eda24a248dc4c11235242636e89088f7f0b843df406788e2019a45ac26b048509ce3f3826b07e248141e38272900f0b8445a44138ba6104a13ec73104f90ade39982b688eb150c23a454d90f2201a0a0c3f90a9900c60188140926f03c4141493387ba0f7c5bd493181562962497c4c1098a3422496c4c11a2d24a63498ece92470c4458349178d2e245a253c3b3094d12de1db84b6922f0b8437441d589822a3201fc21f008600fc0ea45558aaa49b2363c9170d8d247e48f8a3a8a6b196429a491d87ce2472490c6bb14c9247e07c8a72923b0fac53244b3a33e12cc150491b8b8e499248cc26d053d245e1378a4092270dfc13048db8026084c46d47478e8e1a74514427384e60a7a223c4470cae14ea488d011090123a636690c0870f09844748258854b0e1c152490f84d60f1c946916684eb182c13a490ba0c6242486386d32199242636686db21911fe60df91968f771eec151472187e20f1c2fc86010ff245648ab872123f91fe61f8826b1ba217e400c87f88c770a9431d829e9203008c42c80b091ff2a543b78ab291eb1d94697438b8b720e2a0ffc4d90a6a01c493640bf817e07fa479c59b168d23c62cf85a1166523b62d0859b16550cc60bd85dd066248e2474c6350ce117ee2d0859d168103860708e7b0bf5239e01d903491cb00ec02281a691c71204319843891bf182c21c468789822a9a0c6c3d3220d02be34380af091506160c681850045237665d8d2d0e06347246dc2f90c2a4a8246cc4c11541235e5558ab30e0629f2469d2a31505234635d8c7e919f0f841f591f6815b49bc056915a8bd305fc2f4485981962162445c77d0af5218e2cd859d1731179e3818b9883cb28ec0f58a24815702ac0f58a250bce17840f2928910c61dd2434c4c90d81218e511931f07e21be413581bb2632458c43e81450395217e3818b828ec307b454a40ab815628ea308c4cb238917a60ba80228bcf217c2f385e90eba079407183d30b221d8420088630b824c648b184ef0e964bfc0a280cb1ca21064345802303422d9c30848638ed62aca42fca73156a02ac51d80e307562a923c4c4cf15491bce2608aa88287050c35643ab87d203e419b41e581562a540c1c1ed147503762e384c10d8102ae2ee885f07a602ac1fc826b03ca078c083818301ba3b840e640ab8a2e292c55a885f26960e641d5818b0bba17844b1877d15121e241be80ab15662a545398aab14fa0b8c78440ab837a17048b192ff0af602ac35086f28f132a244318a9514e629f41c182e307620d9c3c4486387a637a242fc517152a0bd60f78a2481030bd404041cb83964564190485d8d6636a2197c3f9065d216606e8022908f1adc91548278d6e19aa411d02d05ad204e1fa930a8ff3456417c410987f209ac1e986f90a662104084839d1b3a0792299c171028a14ca3edc60f1e89018e031818e8f7b09ac1e38315053d186630c82ca8f3320d4624478f8aca4b8a37cc3d30df11e36918888a8f0f1ad4141478181be45aa36ad1530d59182636a86088ec3054406e90a88eaf04cc011470597aa2d4a0cac195086d01de03b87808c1301dc30446d580ee1e3a341c0770f0d19f68858bd48c2310c485f45e38212379a2ddc3c10fb515ae1e4852587e22a2a08ec6bb0239137e1fc852503c605c4084442181760a3a20fc699101e1076790872a866f1aec26090ea860b0fbc1b98504832b004c26f40ef81e24d3a03bc077032a07bc0f589cb128e23cc28b89fb142203bc03b81950b4206cc497891d136e374c4cb40ef94221d940ca40bf8d0645ca03bc0771406248450885c90e660cdc07780bf0842107c18289f511ea166c2a4854313ba27f403a809b129206d43c68823109e210c20e89e92606233a20ec1e70982224420e4305866e02fc18289cb11e614f698182f0860b0c1447980750ad5037e06680df004513c630e9162875707441c7934a866f03bc3fa8a0a81df284405f833701dd0c164fd854313e503be4fd83ab0a8e150c3b085e5129e14f40f685bb01de0c144eb84f112ea035c47e4305a31207447d488d9060a24b22ddc9e11276239c2b7c1d11f520c161c8838f01a20314182453d938627048c480ef12d90eae4fd85470a860eac278842311c90eae98180d906a60eac0f68fa913850d4e39680d90b7e0d4a1d5cfa907550d4e76e814506a513c6476854311d10eae49f854312790cde3b085c90b3e1cc4210841f066e16440e891891f522a0c1c783af01661bfc9a5873f1166208c0da88ff01b2234a19bc7610b9202fc2a089f30a920cdc0bd934b269e01d41c783d907f20eac29e806d021e029c0e9857f09e248e229ec7610b9214ec278c7170eae231488c86ad11bd0eae9a7817b02a63c9c3f181a7014e02344ed43378b92)) (q (ReplayFast.packedGroup 6 0x23dc2a581328b831aec4a345bd834a02646f944db9e7e300a252c55709b2108c198435987220d62210c2f30292136a1e8cdd3194103de30d84a480ab015407b83cb1ca903de07b8c02877f026c2b181ae81ef01541e58f3f0eba39cc04c8d7118ae328407b8bac864b39fc5e88c070bf22fca17fc26705c22242176c09922610ade1df9324851f0efc34b80bb104e45d498041f985c2205a07bc2e104ce108202acd2718ae0fec1858055132e0414281817702e2186c93e8c02816f026c08d40559b5e17044cf8c390d86265402a8ca107a20bec3618d710d6a26d43f8889904ce0fec18585bd05ca1df45aa8c0322e602643458f83051e381437386e9000202dc313923c80ab39641fd8ed717b202644c989b50fe2174c35a826705ca30e43a682831192200415f81f900aa03dc5888cb103660ada07bc2e504ce1ad41418c3906ce2c840d980f7176e0bb417e830105160bfc05b8683064926563618e5905ca0fec4d3882d222e265413389b50d6e301c4d4837d0efa426a4d4c77d0d862d6466b8d0103661adc1758f31103d267e4cb8daf2256170c9a880f10316267a25dc4c70975267e4d4899f1ace1d3464c49a9919220046b887bf1941269e20591d507c23292192cf7f1e8e0c9479e499f9ae235f46504997932e2eb2252c4a5085f10bc24480229337026458549978b8226a203dc45500f517061eb81c91a920fec246830a807f0f5c2e09305007d26561888ca492ab026c4aa49478e7a2146428881886630cc49a74937820a0482480c4850d7624aa410c385034d1fce07e8099028e06923d9c09906ee19da1d4c26b0f660ea21ffd12b26a2170c49b430b9a9235c4185881107fe34a441087df1166445c3f98b910ba624e463e855f1ba634842158ce28fe735c4185881107fe34a441086930b521fca410c3bd07860f0465c8b2f068630ca1ffcd7106160ffc410894712c624045d7496384d6258a4a3c8a9120226c462c48219ae20c2c3bd8811104224062d48929107f26d445948219302328a19dc0d711ee0cec0bb890087ff35c418583ff03ae20444cf826b10420ea40b648218f6620842d48693076e1fce35988b08f670f4c37c80d7039a49f40a28952839f05440e743ff9ae20c2c2eb83ff0f3607a44a3479b81ae1ecc09143ff8ef6204439986ab1152266c1ff81e9036a20fa1ffc5d703d2251c04c81b507c21ccc1bb9099134e0ffc4ca879b0fe624e463149959e4e054c29081a48fe7328c62c8cd5133a1fca4a3cb5716020edc49c430b9a4e0c2c601492b8e66134c83e873c88070f84786430b9ae20c2c201439f85d60d9c77b430b8ece49ec185839f07c2265c56185ab090a0c4426186b312562314078884524fa124e0598492880735c43b3830b0efa26544a389b30abe140c6e987270ba6058470692ef2112231c1728403102a309c84e887306fa306a4d9d34716e9251e0f489b286170c2c93d89470ece0f843be89b716f21b0c359892b01e24d449a78c6d0e4e384488149b78ece260636189ae928f1d9c1f081e912fe2c02210c6b50bae2604141430b937226dc61c89bb128e100c5aa8ca10ece1ad44df8c5704ce0c2c21049bfa68a309a4a3c76718720f844a389bd936a20b2210c697084126ee5d6935101e232843b383e10d6a24aa4dccdbb03d2175c0eb8099136e30e45808a4916e60b8c35a826711231fcc4488282936f1fd427785fd8efa17f24dad117062126ce5b98aed13630b949a149af8d6a0b8c84149ada6a646c24b1c5031ba60fe4082817102ee258c102927c8cc308bc72488b506ee19824d4c1e916a920860f48b5688131a6c41044078812101a4d2c9a520fd101e2039052934f0b9462c876d134b100c84c49a3810a008a4d0c4c32549267e45486ab1ae61dfc62b82e520fd26760598f26928f1a2420582e3182520fe41f89471cbe26744cf494786fa42641ff8ca11ade315c5aa85a91d9e251c793499f99aa306c72f84b718c5267665083b105c6475441791190fbe31647d38cfe8f3735bc62b8ca10b5224a4133879a9337264483f439f8a060fe4082817102ee0e7a330c10301fe1984011499783d2265a4ccc1e91759265e93d8b548bab175446ac0f9104d1a0e34188d4828f051c0ab8022932b170489b87f50bfb4bfc2fe857a9327393c66b499185c62f424c7c39b07320df460c498d877a22c23d6c5ab0f591fbe34c87ef101d262e13382df1307175c4c149899b12203a3f7c7ef11751e6e3cd931b1165261e1e185cf1271249e24286b3124d1eb605d87ac930b1ad445844bf8b46121425f849292ff1ad424284c312fd260e35d80f9050520662e68485097e20624c0c0f1024108360d98f8909a608324bfc0f91b51201626185d5100925f62d78508889725f422542cb87aa1d3c6fb82ca92fb0ca432f926f05b124ae24289268bf312144954241848217e24bdc5a9125125e646588530f1217aa4bbc271004525d63b28a2692e31d945ae46138c26220a1c4c389182125b61458d4a92d72f5453945158bd621fc88b8bd516050e264078c9c848b1ccc24286b322a24a7425a851507121eba0b5c10507e60f1c13587e70bf218044b1915922ae05ac12287b692d3450c67249678982369a4b2c4c10e3611d24b1c1051baa140a4b0c42b17aa2bd24afc4c1238d25762158b88873f460c10283d522b2) (ReplayFast.packedGroup 6 0x201249dc9751432265451348059e4e02cc05588050f1a297a402c0ab100a2982498c37b0bc236641bd83c512621064208898f16d924c65bb895909ea2ed2148cab712761cc41e08699052113d61f5899487170f3c4d9838b03d613d44e5902f12e113d60f584f516820dec27787e3126126764a48b5e89eb0dec2f08d99133a40bc0f5837b139a13d457749cda05e07ac5ae8383119220041f482e104f9267681781eb0156289c50c898385c2099c4c14931954e2884498899d0f19272e3b28d509393048408f80850c351f8e3f181531e4e0314068861d0bd202140d2438b879e26cc0658a3b173a0dec2f08d99205e0e2c4e1895913920c3c2e384c9176a2e8c2a48da693930dec4e349a3811e268a4e3c55d0dee026c47e81210fef0da40d6478d84ce0b843c68288852322cc45d881f0fee0ba45378290938b047c8e78122938716842cd8abe937f023c0114985911a40bc50a47718d2a0f044c243cf81960f3c2f088110ee2270a1e7c0cb137e27140f68ba7138a07bc0f683cf158927166918b9303d62cc41e7c3cf059a0724793849901a2157421949c389de27065c981eb166126fe06585e1155e02ac37e8a1509de40bc355877f0c4241fa4dac4c920d526ce2bb8c648d931dac36449a9899e29aa476c5430a923212290c2ef079e054c79385210b7915de065857716f607ac5818a73068605a2268c59f051213448e44169a21e0e648fa837b078a054c47681690b7a0c4e04c8313024123b61bd83c502a642a42de80c501a217a237bc55d0ded15de0658b7b03da31fa23ac8c70e361e4423a43258b8a305c6558577192d032e065832518ca36cc63f458f8c2a389a192c8ed19b626cc47689a9064a26fc60e83eb132a252466289c117ad0c9647689b3135226d41f985e1138639a41e380db08221dd42c7836b064a48a24e1c8ed136a26cc5ea88c9100230741f985e10f7e03c47cc817102ee186c0728197023127061e58e72937f25bc5ed433b918a232419d8c1e92a3254466149bb94722f524dcc0850202048219dc795067526d64768a7c8df71c6c65942f98df60be24d9c8ed019632ea4d4c76519b515de2a18b268973212c401413d897215dc09e48ed819626a46d988ec8b7731542dd8d6c91db23b469748f59a46151c68648ed8bc21df447a83f70d8623b4393899192d21ad488148ed91ea152c2fc89910a8223b44d8c4c90b92369a4cac2e1132911d62d081b309a6150c28d84749353032c6d98a948a37104c28d49a7898a151c2f5484b90a6212c88985ea8ed3150c5a346f98e36132433245fb8e362a22286c485183e0cee28684b48197032c2fd8c64819717ec3b489a70bf6032c0f785c706761be45898cdb1986333c3fa8bd50b3a13046448cc88df31be45ea88c51626330c88c814b12a11be619d85c7162e331c6688cdd02961304610856d096e15042a1854706ca332c66081550ded0cee03a934f162e2c3407883368297052c33a86f9028a160419d49a781960d4c2fd81ef162526562e486b50d2e453a3b4c76919b526462ab85f88bf717ec065854b0fe707bc58143f787ee0bbc9a8837102f208fc0c387f290ef186c09145fb81960fec4c8894f132a49ec4cb899524f60fec2f085c903de1df40d88877070617ec5a08b471196133c42985eb0a82150c2fc8b4e933f0ecc16f8dc0932b13bc4ca8769132d26562778995132f07bc5ae49958b9213bc0f78aef05be099c35d828301e2407456c499187f6178440880cb03de152c5ae83fb0bc21dec4c0497f8e36132423a48ff92c21c12479c70514722cf22a5d1371e4e0344062854a8bf317e40ab85f902f6023c0d340cb819629ca17ac77d10ed032e53e80cb09de0bd20f0c5a111e5032e1fd88ff05ea25fc8178f27226e1be4065857d073a07840788aa5066e2ad24bfc3fb11fe40bc79380b31566297c3f78aa490cb1c6c2158865050d16ee35b85ba92534724494484782ee3e620fcc3b907d207e23cbc5ad0e620ee405d8847101e22cc45e881f0f2e4c3a1a5c2eb07c6352c1a548db81b24aaa423c6990176376c40742178792085a3abc08f033a1d5a40bd2270c164582180c7f7117620d217ec1731cdd0a363458b6284fb03e442341f984ce1a54398828d05fa09f40fc428d8e624c441808ddd05191bc61c881328dcf004c007818e8c4f3d9c55e845d1ead024e02284348023004454340898126022401144f5826e0e6c1ea841089b726445f4431f835a0c7c0d3430b8e4e1bc42ab866309e908760be817304090156185821d00aa106e35180db05460dac14283258836048a10ec30b09b60c2c6b8875d043a4c7c88783d907e6205a10ec05507aa0c2c14a8d710c4e034c373832504d60fc499882a1043a2246305915711050c9602a80d3018e1d741ea829511220c9244cc3ed12fd224602a896f22fe0f6440bcd49194225fc5d646e780aa1d741ea82950d160a6c00386e726621c840788cfd1a921fc61f389268dcf034c06387f1064b1b9c1ce8f9901e20c923f8c37f013225bc12c897302410b2e2dc82ca8c4f01541ea830b052a4814313875d00aa0c2c6b887f112de300a3f8c05507aa0a54373ccfd1a9232845d683e712fd0c2e02a8dbf0615189e13583f12662243c14f887d0026236c17c91591aed17e69a787e311ed152e1ce857f0afa078c0f083990202))) (q (q (ReplayFast.packedGroup 6 0x5bc0d9810701960f2c13c8e7304fe35843a68521118a24ec49f8cf284ff171c1dd81b304fe150c89a893b111e33da13fc5c718160fac125c24b00be12543ac424b89a61d3411dc13908d505be0838c930476041c06581390a2e171c125816f06ea05e413f8541093e23b213fc0cb0522032c2698227194d05be2e3827f0a86472c635805f02de1ab213fc27f052321a464e427f8272134c0fb822718e1092e64f84c9064908ee083851704f2324c65485c7193607dc637411d806608ec0838517049616f41c188c5223204745748289169104762de8383119220044629119019604749a880f10d5a1efc578411d8b8e23fc46291190d5a2d44264811c8497145c08383cb12b239cc125827987960a52125c5c715ba125447f423b820e2c0a111c5430475086e13382df04131aec1ff413b8a861b02019c107006607bc09d41f788ea10aa09dc5c7019604ec9a8818b01e231fc0fb83eb0d6a1d6446488cb1002214c3df8971082907de2e38d1f1a4a06de264813d8272150c26981f68277171c06583bb036604ec0db934f269603c41ec813d0d6a1d6446288c911961f24104880110a63c6405987bf11fa13248e28c2a827b171c6738c3709920bac35b82e104ce04f20dbc13b0d8606dc09d85c70366365c46288c90f9220041048f190166047c07887bf099225c46d34209985e24fc67041b78b8e0eec0d98d1f19ce30dc69283e305d6132435b82670a8617ac43f8eed103d04ee1dd81b31906319c6078c790e66233c17584c90d66388446288c90f921e4c44e8f1904fe09e43744077893617aa019c10700664d440c5817901e2171c03b84c916562cd457b8b2d023b150c6d340778b8e01dc10588c911962004429811d05da150420a411d95961efc56440778b8e2d2c5798b0716a6099c26482e507ba1adc2a184b9058500ce2e381070196075c08e8b2b15c624340f88b19166a2bdc1338bd50d761f543ec83e7118a23243d1893f10021e545678579036e06e480e92ab01e202cc1638da9097a088c1258077041204ec019411d820e31cc10d8291203a03c408e82e31605047663985c701962c0c15e811d15c10af61d883670cfa102a148c29115960b7c5644291959a032c1d88367081620b488b89ab0d762b2a10dc0cb076231cc5798925164a2c1c13382eb06ce0b7c205882d105e1ff48b68add0132407495580f102023634059861b057a267c092822300561a0c243868e84170e0c49140398072166489b92130072166489b859d0b422d0417d82cd019600e42cc91370b3616842cf820b05de0a441e2837b221e0a541cc821a8523178414842ef8072166489b81e0841717841fd81ed04150b3601c8599226e168498f8b3100724c7c0838599226e0b260f6910485230bd4478420b958e0bd455f41078912140c082817702e2186c08d403985f6041c065803902d304142448120820f05a408382cd0072082c2a084992271082e1488107205e13bc0b48bb30ad22e720abc4cf173d05060ad83be820f05a419c9104812f055c04b81ae807305a417d87e3067217843be803909de40bc35587890c42434a01cc339142a0fe49a5860722560bbc9a88de306e2368c0bc8587020e40b4105814704720b2409981a50016050401c832c8c0f0ce43038a428ec3289c0f78a988c0f0ce450a83f926962abc3038aaf2036151c7668a1e811302c404446f98b921254710466f88562c720b7c3e702dd0ce66d983388c0f2a2455a92710df115de544897f15690ce60b4837b06720bec98f83ab0aee142c2a085472272181c896457785f64c7c1d585c50aee05a45da85218e9a1256465885308290ce60b48a3a852305a45bb42878bd62204422849482d30a1c0b482910ec20ce416681ed1a5a347429081d7130a07b461a8ce5057e345c69184990a8215a219cc16903da34ba189c0b11392040c30d92f100450a468848169850e0c4c0eb85e1067205a417d85e106720eac2bb902f06f60f14148932f11d62a22148c1eb05222aa22dec99d15e50c4e1e2828703d6075c17d85e106f60ce42bb83ab144a443c14a83990cde086c3e28b1c84370bec1d5850b02b616f4373831304351f160f588eb169519be17d83ab03d612a65ae82bf16450ce61bd866f08310afe0b38864850f13bc88485e106f612a427781eb168e0bec98f857712ee13bc3e288050706231c46487911002099c1f481eb0b960b8435a828303b20afc14382210e2e1c6c19c8b22900b13bc402497785f64c7c1d547c583d613bc57744a989520e6407241ab813206aa10ac37d05de08bc7248da3042a008c07f87c48a430dc42904975989e150c62a4971985e150c61849598ed22d3a49dcc510a863132498c4f702c91de696292a10cb61202337cded0ef11226281817702e2374c08283f9011e026433740b184e203fc24480c90161022604481210246040c30d4929a32a4a7a3b7c45b215519be4bb8dd08cbf3f9c28c909e85ab19b43378086838f45f416c82d522b2455c32f81c6879f1dbc267892887570e2c1e789b301962e9c0f58aaf07560d0c5a743ab8756178490d43ab974e07ac2778aeb12e2260c5a9438b879e26cc06583ab071520160f58b5c85230fa40da8a2714c6054c793826701660a423f1c0cb14750eae49881eb100a0dec3f1897107562d72402c93103d60fa4055893b09de) (ReplayFast.packedGroup 6 0xce0198075155500ce03a81cf0496032c01982bc8587247421589211355092e12580750abe2abc019854305862acc06e8aa4858700e45298a7b0ad229fa019c03305e2092e12580330412032c0e78075057b29cc0a18ab2849700cc10481cf00ea092c5578517269e03c415e85c914ce295413386bb0dfa0a0a15ec03300ea073c1258aaf26960f649a785171dba458c066839d2632051406f820901960ec4161854105790b0e0368a450a760d9438b86b9119a20cc37e840a857b00cc03a81cf04962abc9a583d90b92166c20a887f222e49c44d5424b841213242a185c90b36369c53942099dba08240b885e3073908261fc884103c6051429981fd8b0e1bc20e7cab500eb00cc03a83530b8e073c0fe820904960af464982c31a7e31344dd8d5e85870fcc1e48533031213c447b8846857b28748c78c7912ce3442125cd61041300cc0e780cb00ea082412582bd04420af401982090496166c0e780cb0b8e0d4c2a1896717aa231488c86ad1a9d0af6104803300ea44d41a98d51039e0c94065424b839e01d464d81cf0196092c2a182cc8497073c1a98c8e841300cc1a982f083fb00cc0e780cb00ea171c1a981fd19260b1c6a0824b041224ec4b38c3e8413355413382df05860824679424b9ac6313c6a191350ad107f601981cf019601d42e3835305de07f449d82c7057907f61778033039e032c03a85c706a60b7c13382c703fa092c19c86bb07fe33da19cd135067107f613382df0b36150c0fe833912ce082467843399aa20c9606e8d7485df00cc0e780cb00ea0d4c1638c9b0a86323c166c0dd194d0b1e1fd803306a600e42f085fc85870b7c1d88367023a358c25b8d42857b166c15e8bd51b4e231426091190d5a311215ecc6101ba311a125c2df06ce3c24253867d1ad907f616f85430b360ec41b3811d1e12129c6a9895f1061073e0fe8503020a15f42c4817702e2187439481cf0045091601c8c1c847f23fc4b08afe83ef0f741f08b06836f2cd42158b1880ef0d9c591403380ee2aac03b81b7006644f40fb82c3007208fc13c82bc847f00cc89e8077036e092c0fbc2c303de00e43b08a5514ee2a342e48f890f9222040ea85ea836f01dc51240f384ce0f8c3cb4077806601dc07981ef036e07dc11f85171aa908fe6888d1b269e157c078833718f107de68f85171ab106de0798077006644f46b08d3f036e17940b481b70b8a12146498bd50d760cea0dbc5c5098217ac43f8881222e213412240f380ee00cc89e8b3b169606dc0798b44836f4d3c2af80f1066e2bf20aec2df023b0d9c20140f389821da42e48da70bd62bf443f8dd3222e19ba03bc033227a01dc0f780f30b8e04740ae81b703ee08fc0b48517127613d464d423f8a2e3512106cd95116507de28b816903ee133c2f588810f923e246d38c1083ef148464541b78a2e171c62a8d471f1213043e48881226a17aa0aec0390a2e333a08ec5c7036e05a406540f381e634bc0ae811d03cf4d440c580f11a260cdc63d411d807204740d981e703ee30c41778c0e83ef233c7c487c7222e23444d541e799be30b41608c7682bb00e408e855f1a2630c405d8f890f9621240f3411d8196157c65b40f39a5e047401c80f30e66150c2e2815d125a369a0aecc77041a303a08ec03901e61ccc2e285031ba605844328cdf041a308a079c5c50196374c0fb8cac80ef00cc01c807702d204740bc8375030e0fcc14a88290722057404c92ab01e6069208ec033227a01dc0b48517023a2d4c59e82cd15fd04762e3854316ba12544b04077806644f40b4807726a2062c078811d16a62cf419b8afe823b4d44078912b0b86150c5ae82c7023a08fc17ac2670d760cdc1ff82df165108fe2608afa823b150c28a4077806644f40b48077007204745ae8b03047e2b9c57582ef81de0cda11fc67d047e0b3619b80f1269e407456a42c795ce259c56f4077807204742a185c500ee258446588cd10a620cc2f582c709822b9a163c4c1047f0ee457d8b2916360b7c1b391d480ef2d0c5798b25166a2c1c1b384c100ee129a08ecb0d01962c5c2af8dd3161e2594584403383c20474019823f15560b0e0f781b30072150c557818b0a2e157c540876114aa29dc53382c1927e23145ea42bd8a2e2abc2698a7d0272089c559423f806608fc555427f89921acc332423f8066047411f803903de09fc2648517155e00e42e285eb1102446415e84d3103a04e427642bd94fe20d4529427f8ec229dc54b85c910d108fe08e8033047e0f2c14a8033023a08fc125c5170aee2aba11fc1ef152905be2f080e4823b2894019c033023a09fc0b74221828635a20b7c5c702de041c1f9822104960af42a082c106ea05e417681ad047e023c17988fa858306cc28b874d118a446416087991aad0b0608380cb05820abc1448cf48583145c49d42bd9362092a148c7751e7d092e62789491ac508860b781070196145c1f9813905224d441ba81790442092c2a082ed035a08fc04782f311ed092e1f585c70495088628b82bd0a86134c1138220857b0af462a422181e2171c35b8c610992212c17088030582088441442918d86171c1dd81b305220fac4d8854300be1d6446291190d5a33e449f8c5285230a442a18975057b0b842dd42918b8e21a435b8d0718c20f8c17584c904ce0b842f5887f1d32207a13fc5170b8e)) (q (ReplayFast.packedGroup 6 0x7445f781a9034e0e4406280850ead0d26265859d0c2215c4248433b830e0b04192c7f505e10c2e01982c103da2e7217ac3db0e110bbe0c382c1006607b417781550fea2fbc0598bb3083e2e72177c1ed00660b0401c886305de44e45d982f51172216c5d1885f09d6134c5d342f5901e20242f38b7e85df0b04178818684bf0ddc12f42c7a5960d8a160c2c1152a0b0401981828583061c46d8beb030e236c01981ed16d90ac60198bb2855f3924189427f835a06942b1815e84fb0fb442e427b82e6108207bc1c101ed08fe0198b7684130fa41708209129609f210dcf8914d20ada104c5c70829079e01980391705061e0c380331381061e01982c882df1b947c640f78b6e10bc2cb405f85d60d9c3a1403381ee00cc2c885e10fea1dec0b7818700be00cc3fa86210d56079c1048a5883cf017c01987f50c421aac2c881e70413133c86941e7951a0f8417284f8830f017c01987f50c4216442f0877b0d561bcc869416f80be00cc2f080f70fea164410487750dfa26d207bc05f01ee07bc54a83f302de0dfc52540f780be2892079cfe92186144485340bf8a8e1c6c13f4075811e0104091405f8066092c2b7807500be02fc07980f7030e032c0f38cef19f6309458f8c9b03660fac16041879ba633da07bc0f3017e017c03a8033049615bc1928dd303de0b1a079c0bf00be01d401985c501e6086c11f80f726a2061c0bc82af01fa10841c28023011e069c2a08563125e15b461a423f806601d405f821b19e21ecc1578be6843707bc079c05f01e602fc03a80330ade08fc10d82b10ade2cc4157896081e702fc02f80751ba603cc67880f79852203c34c80bb083903ce6e980bf006615bc59140bf80be01d4019824b0ade02fc13d80cb058e03cc07b8c9a81e706cc62a8d4701e6327a163caeb11e62bfa13dc0bf00be01d4019824b020a122408c80b318a2107c6a240bf80be167c39d873100ea00cc2b785c502d2032c17583bd058e0f9c21588c5119244643ca827b03661e4c17780bf12790bbe647826718850b1e02f8169019601d4654823f1aa2317c1f1826703661e5a160c2670f2d0ac6462911904f72d044078aee80bf01d4019824b00be09ec15881690582079e15781e71a490b066778cfb184a13d4635427b80be01d401985c504f60ac416085a102d20b1c9a8818702f20abc07e8421070a008c04781a70a82158c49785eb10fe445c5ea8c7e858f33c461484f518dd0b06158827b00be01d4019856f02d20b049a882af01e22b8c17a8af685832bd457084f516350ac613d805f03de086e019856f05622bbc581821b16450ac66e98b2284f7017c019827b1a0a0abe9a8818702f20dd407e8421137e19da13dc27b1a5d017e03a803304960abc02f83e702d23514019824b18a2265464d405f855e0ccc03a803304960ac41608c551a8e05a402f84cf05de245c3fd82b684974d3c08080fd070a092a160c2af066601d401981ef0561092e0bd855711de092a158c56f037a2d4c5af85dd269605ec2ab84d9269e092c39a85b90aaa0e3c2cb80fd06164a643a742af80ea0b0415781690b4210ac4648795118a17141588c43017e3052158c0cb0b4206cc422893f191e130424280bb0d2e125a157c2c1006615bc0b48b5b006615bc1588b3101960ccc2858727079639cc36182af15950b061588d2f067635d2158c075006615bc01c83db04f61c6c21588c7119207bc40a87950582032c175836706920b1c56f83b108060acc158891b15cd0b1e1d9815d16050b060f7871b0a0605844398b1284f707bc11fc0330ade2d7205fc6bb12ce13042e2850c80eb00cc1a9807501960b1c25280bf193635ac67b80f7969e31440d982c0817f00cc16384a50e4e02fc03a80cb06a608fc13d83eb077e2c8c5ea8c29036600cc03a80cb077a167c39885b7118a44646a5874105d21a2c54d89b901ed0efe2cf871b0856231421183d9127e0efc61e43d983663bd42628b3684f700cc1a9807501960b1c05f84a5047e171c682859f0e620bac1f18b5d18be06cc6a588810846269c69e423f8e4e32a411f8c6f03660ef42cf873105d60f9c38d842b182a231488c87930e8209ec8348423098a321a1dfc5471b6908fe2e2850b0b3e08fc46588530846269c57c42c7a6a2061c0bc80fd084221c205fc033017e0b1c2528d68858f00cc03a80bf194e032c1a98d7516b6340c0d983eb0e660bac21588c51a96317205fc0bf058d0c960f78b1e817f00cc03a80cb06a617843618325077e11ac1f580bf0a2e0f2c02f8e731356231456a81b319ee24fc62840bf8efa02fc1ec446b88d6145c1e58e73180111ae3be80bf1a490efe192803300ea1b0c06583530bc2142c39383bf07b20f2c7398be3055f0abc0d9842b118a24fc5e042af8e361ad479582af15910f66393877d13210efe1928d2f06770f2c19cce7318150c96019807501960d4c2f083fb0efa0c9405f81ef169d02fe39a85b7037a02fa192c997023a07bc591411d87620b8c08e42cd87222a6a163c03300ea178416382cd064a145c64d43258e6a16dc0de8c7b0efa02fa177cc830a2e327a166c03300ea1b0c2858727195231bc38d84c90d664352163c3530fe502fe2ee934b02f6155c26c85372472372c1c78663017d0af657f81ef18f5092e26c8330839f0ec408e40758a0602c40bb817110e1) (q (ReplayFast.packedGroup 6 0x3dc4384003800600cc0718b308007000c0f6803301c62b12001c48d0066038c00142898ebe1dc2143c5a9079d0a062e684ba84ff1d9c4d742778a1625a2123c3b105e9088e3b591c0842f25344a041f18a160e2a0dbcdd307ed04c617d83aa818704c417c40c18e6a1d1a001c03312c6075c06d81b10e7609dc2f0877b0d8606dc0f88af70fae1adc3d88f930186000c06041b783621cec2f0877b0066258c361807d160506c60db81ef1a2e07ac0f781b1172a00cc4b185e11a621dec0f3c6c3237906de5a0803303622ccc0f68ac712c62c1459985e10ef626045af41b180660a9c0d84187910e20cc43f9117019a082c3a68af6819b033459a4157910e20cc43f9117036e2584066c3b1160e2c9417182f48073258c0654033807200cc06681eb16ed033601c8187019a1644577403982ae07ac01c406b879a001201cc039030e03342c88a248073061c2f081e70522079c0c3837f019a164401c83cb1d16480c28f806a83cf061c0ab80cd03d6164456c415782ae0bfc0c3406b8132098c12c865b23160064007806f00d609fc08c8671057647ba0abc157030e0f2c06681e7077216440198bb5158a2dec2e481b3176e0bac5c48e8b16d9055e0c383cb0066091a066c0cd189a055c0668a5e82af055c0c393030446085c066859b18ba310c35684cf0d26091645d88492549088e0ab853d030d085e066824482af055c0f580cd15dd07961c98fee82af00cc5bb80cd82ae2aac14482b10e06085c01c818702ae0a040f282870b96088c2ae86af0d2a03343558789219d03361e485bf1dba45ac88380cd028a008c2f4927f14950ac601c815714f9088e1e48aaf203629f411186c10d9204d445790a90b7e02cc3c689a92662291a144c28102ae2aca143c03302ae28ea140c039030e055c0f280332632458c51d8a7d028a0a04143837f0772172c0da8ab514e60fb44ca8bb7154a0ba417580df151205f41f792c8850f055c5254281830e055c1e59331149508fe9978a88842f055c0198a3b09924d5c2e5859b0bd621fc88b8ab524e24c82104c1eb147507960ab803303c9076e3fb81ae82af055c01c818703b60dfc29e86af17f6061c1bf8039030e085c98186ab0412302434a82890e0622ec81d907b17ea2124140872a841300e45ed41db830e055c1e49203260614f46a080330bc21dd479f8b6d17a6302c3b88c0882af08fc0f58b47047e0a1c0ab8187006600e42a48209061e07ac2e58b5b051222cc3e8833b0136255437b816102ea06040af8b23007a0f940ed4209847e07ac0198209050e08fc0ab8549061e2d740c383cb0b9606d419d83b9240625545818181176e0bac591423f80662e8c1438157030e00cc2a4830f047e271a143c28702ae07ac4ac428782ae00cc89c4209806600e410441e180d61de20abc1e1030e00cc2f08157260615ac3ba8f3f16da172c60482890d9222cc5fc8bcd222e23e20abc03902ae07840c385e10eea3cfc19282b10b961abc18590e703d61574143430b83d61c541854325830e078417fc5e10eea3cfc0198b6c850f2b6c2688ad084130ac45c141e1830e0bfc14381e103d6061c192820916050c961e5933115b10a1e0c3828705ff4c0c19242878066061c1e58157050e270c1ba818124062554160cbb516f636d45cb4287807200cc0c38b8307720f2c5da8ac5171217240d982eb176e2dec123d33116d908ee5da895d174d055e2f08187050e055c2b582470b960f2411d859d0d2e133c36485eb110244643ba8f3f08020bfc64a82c107110bfe3da8c0c858331c415f8caa848f0a1c11d8033048e17145d342478d922eca0abc287047600cc01c82c102ae172c0f586c916b5055e0ab85c515822e8498e8ba882af055c3648ac682af167424686c902ae091c5d242c18582172c0f586c916290b065c085c50d922e12143c03304760b045d591630166167434b84cf050d0b0617f823b03d6061c1e582c086770dfc56c42c185822d741ba83ed132a480c58142ff847600cc01c8b83174e17142ce8ac51746133c123c2471f1108ee11d8033030e4c0c17f932f06920cec69f4349a606351219dc1872606354415f8cf085ff4c0c5ce42ef8d6a0bfa11dc23b006600e417781eb047600e401982ef05620c2c2e58869168d0c2e0f58b5a85df2e0c5d18ba7158a2ecc09c82228477061c1e5823b03d60a54160cb4709522d3a158c1eb162508ee0f08187079600cc01c8b8317462e9c562823b176908fe1bf8b6c8477134c11d8d7d08562dec92e8b88830f08fc61a823f152a08fc1608187006600e42f0833b0e760efc34c82b10692026c17786af11ba0c2c2f290cf062e048a1a4c30f06920f646c84349901e22ec42488bd10a61a641a484cb0ada20ac2e580b31f522e32158c033047e0cec1df82b1101e22ec4248699030e1b2450e815507d22fba1ecc15517de0344469430b8d561dfc34b90e30aae0c2a1dfc23f0582345a19dc23f067634b2185c6af11ba43f2158c5c50b962e3a11fc1ed056208fa177c155077e2fbc21480c50bd10ac60f682b1006628ea158c1ed030e0bbc01983db077e2e8c019830b05622db440788bd10a622ec424869907b20fa6059872a87b700cc0c382ef06160ac45b6880f117a214c45d88490d3205d40bf861d1f522e8c1ecc34912b60c3a158c33b05610efe0aa855709b2) (ReplayFast.packedGroup 6 0x38c44c8aa482132a5406e8ab30ee606c206ec0031561032e8b6896c8157000c69340339ade000e0a981ef039604f401980030212060a001c153027a000c0f78a2503aa05e4065813d000600cc0558aaf2312038c09d8a6d14d6150c06e413b82f204f401980e3231204ec0ea859f0196054c00180ab155e17140a18aa111b2062435d8bd5090a259c07888c926a21e5454284b505d60d9c28887e4828705e409e813b03aa050c065413b83aa05e40658153027a000c01980ab155e07bc513918901c62ab4379813a83ab054c09e800303de289411a813d000625ac09e8003006602ac0a983fb2312406c0719165155e17142f088c51196207442985eb0d0e236498c888b09a608a20bcc153027a000c01980ab155e17140f683fb0bc214a40bc8a3d2312038c8b28a3703ce28d20c1c153027a000c0c1415382a607c40ea813d006625bc09e80031495075609e80030411054e0a981ca831304f45568a6d066e2a820a9c1eb02a604f401980e32312000c46c415383d6054c09e80330312179400180ab155e167c26981f703aa231440e84eb0dfe29f41bd8719221d07de269893483d704f4019918902a6000c0c480ab155e17142cf90170bd621fc88b81d5827a00cc00180ab155e08fc52d8ab482a70624598813d0066462400181eb02122a3c07180ab155e2a6451882bf150207540a941eb827a00cc0719189000602ac55785c50b3e2a645478a8d14ce079e2a1896682a704f4001803301562abc8c48a8f0a86038c54683d30b8a167c09d85eb14ee22040a98f27065602cc37f8574831308d40c481cb83ce28920c4c1eb03e204f40199163263205140fb859109de06240dd932f04ca0fc413581cb10f909960f3813d006602ac557901722ca17244bc813d0585091606d9166846b04f40018ab48277171409e813a845304d416e41f7827a038c01941f1827a000c54a417d86ee0bf442c817d046907ae09e80031565079e09e800283bf17ec55a41d99f763edc2878fb483633cfc5254179945a07b453341418e661cc46ba413d8eca1d744a78f3f181504de2698819120e213a098c2771a5d02fe22692e700da077a03ec1a9035a02141c24039919e320c1f18ce6800704f4019803912c602fc00185a102620f1c98f8d0f047a13245ce8485026e2ecc03e8693028222ea09bc0330072258c05f8131047a2e742428003263e04dc1dd921917120bac2e387e706ca16840d985e103622ed45d187331c42076409c88c5101a1ebc271830c82831ffc3de4131806604c401cc039027b07ac0014039817e000c2d0803303ce08f409e8039136604dc2e38b9d06f607c42608141176a44e46d3413d800600cc05f81e7047a026c2d0813d099205e45ce8bb5090a2f5419b88c501e22114249811882f300cc05f823d078e39cc0bc80f118160cdc5fa413d8b8e00cc05f81e7047a48641e3809b000616846548b7b18de323c28b83f302f20bac2608c9b082203f4080813d06ca324c11487e483cf17840fb8d2f0efa079a11ec0db11f908a60b080cc841705ec0d3416b873a00da03ec8ab0fc201f45ce413780722e0a05fc137006602fc18783c71ce62fc209bc0bf000607bc68640bf800600cc05f8963026e00cc05f8963000617840b583c7243214940f58b8903b215240d88ba283b3000c2d086f882d700cc05f813192c605ac00140bf800600cc0ec80bf026204de0f58bb482630f1c19c40bf83b2000c2f080bf02621dd479f82288263000c0f5800303b200cc90c80bf04160fac39983c70b4206cc1608b89070604c417588c507761e4c13281370965082e0f58b7a817f17240199219078e000c2d085171ce602fc6d6854717f902fe63780bf1935076600181d903de34ba0ecc00302d6000c0f785c90006168463f81d91b5907de0f7800283b323d41258d908263151c0988b8282d707ac8ef40cd8ac62082001c0330f36000c06685e10eea3cfc56c40cd806605ac066927b03b2061e0c38b0283b300cc001841b1285061e44c8b5c82d7000c066816b00661f9c1b2826b026e49ec90c84c9030e2d020d8c26b026e0fc41e3933125124c7c90c85b905961a2c3a2800710fa1c8406180ff020603041c28e870bbd061e5918b5d1c4212141f282eb118e09f440a80f103b20d1c300416b80664c7c93d8b12819b00cc00180cd083649ec5a08ac50066000c93d8b0302d603c40bccf99023e05dc0b8820482d70cdc5ae40cda4f648640b58ac480fb036c8aa4003800601f406681790362172c019927b06860ea433a8599030e345c0fb8d2d1d0622cc42688d483ef133c6408693048a3a0a0d8c07d02f22e4a0c3ccb516fa32f44d986930b96133c46a884f108a4a920bcc0cd00fa000c019927b075207b45ce8b7b114e2eca066c0cd1661055e1db92c6819b0b2403ec03302962cc401989630296171c01c800300fa055c4bd8287116622fc2a091171066082c0668add02f20bb20abc03302962d0203ec03312c6052c36184c9007217840d8877d02ae061c03e824b169d01f6019814b0b8e16742f5896303ee25649a780f100fa0a420abc5e10efa1674019814b0b8e258c0ab85eb0ed22d6c5ae8b0307aa16e411e41578066052c2e38963007221fc0ab9117109a4d4410580f1104e2c1a148c927160d062e8858246830f171c43f8187222e062c38282bc81ef))))) (q (q (q (ReplayFast.packedGroup 6 0x86c6a8413b9952099c69e81b3105a3adc361844d0d6e10f4768413983663d248bd81390ece173c09d82e5039d04ee7a4917b08a231bc17286b50e9a099c14188c501e245b48e182b702e233c45f1861b24f904e62e78c730766319465982df04ce1d9c35a874d176e100c4648335223904761d98b5d16262c8c581876702b903e603b8f4922f6006c1d981410fd203e40d9811d19b635d46548d051ac2099c1b382eb1d6e04e208ec01b00ee45ec7a480f90fd204ec7a481790eba149c08e41799e92176c8bd83b302f24b8c2a0818702ba079c65341879a0614e467941799e92047209dc5db22f6123c66c8cb3199226242158cc3118e1e3c3c88fd7197d03e61d98b5d16262d6c5918b030ec6057203bc01b00ee03e40f48b83176a0b943b381cf17124d1c5ce82af16d903e600d807703660ecc49980f917062ed45bd85cf05be099c3b3874d176e1e1c46288cd01e245b441986890516266c5b640f9803607a403bcb5d16262b1409d8b030ece01dc9a380f9168104ee3b3898a81f30c4c7248ad88037000c07c8d71027603e400d81791aea3d243b6917b18e61ddc6828ca90a0e0d9c17187011ac105e607c818716b904e640582aa826f026c33c40f98006006c3b38777027603e45a78d6503d22e9c7a48507193608846aa40f98006006c09d87770ece03e40bc8d6f02723d242938507026d05e6001877702f2062c62b8963136e32820c5c5cf07621d9c8bd8f490a4e141c0f38c6f127233c20bcc0030eee26642e783b10ece05e40c581e916ee07bc4599117047619845b641ef8d5a3a0c3f08ba3173a1a2c11b8f40831707a45bd41798ece23e449c88c503d244645bb8b9d0fc20ae406d828c81f3000c5778b5b16aa03e47a485271606229c5a040f995b21d9c56280f900ee198458140f980062b145aa876705520ad407c830e8277000c00d87771626336466981e917063d242938c65114e330a09cc1e9176504762ed889b22f6047409bd17b076204dc5a38b2302f22d6a08ec75d0ec60ad408e4137836645ec09b92110b32062c0f38c6f19e62f5409c84d3027623120f3c1b307620f84399836705d61c6c0e7842b1c5623144638c930f2620548f6418b8b9e353c6818ca71202357a09bc5410aca04742d6818b18de33c46758cf30d7604e409b418b86ce0bac7158c931a6a170469f411d9a9e340c65385c11a75006e0f3801b19b6000c00d80550b662c4c08e81e917050476667845122f6258c0ee844d0e4e1bec63286c3197e1ad480f401b8036000c02a85b316ba04740c3c1e9176904766b5845112c6077422686c3195234f435b80e1887a131c852401b81c204740c5800300aa15843aa83e10ece07bc0c381e91682249c078801b00ef2c8c03b88c2830f1d9c0c341ef8ece0f845ce86b3253a249c46480f10f2a20643e98b96823b04740c5cba703d22d3a08ec0030ece015408e81ef03160c3c2b28755030f07a40c38b4083df04740f7836703d22c8c3308ad883df1d9c46181e9164619841d2418b8ece07a407ccb0326461ad407c88c90f2a0a0208ec7670b9e0f843998ba3158a134c2d381b3253a23143d78485173a0e9404c92b281c3000c1f080550b6611448bd896303ba07bc0708c9b19ee1d9c171818b2539038622687270ece04741b586a301c2449a0f7c00300aa45ec39385db0b6607744b184510ac23d043aa875d089a047464d8cf705c6062c5ea411d8d860f8408e81ed8d664a7421e88c921721e5438d881919e10476675811d190d079e60e800300aa079c62f8f4922f61d9c6288c29023a30520f5cc51187a1acc428929c83cf2ddc0f48aee83ab000c60d8c590d5a312a0e5c0031a7106d601f8aaf0363227c06e417d8006102206fc00319f900fe01f934101b900fe01f8a7c8197176c26f403f819600fc3ae83fd007e022e54a876715690206040876d0ebe34ba040cd750ece34b201fc0dd019600fc1e48591266202040458c0918160ef45f1817917f5022e997803e81033f541f8877326564c2201fc0dd007e022c39d8777152a240c040408b807e037454a8ab301960cbc040ca3b15120e7c55a403f81ba032c8bd8081007e2a540458bb5174620fc356408b95562ad41ef85d10d5a22cc88b92710eb102061fa917b0b6a1fd42b081d11f521ddc1c985f30b0e48dc31e870f22b237fa01fc0dd011600fc8b18ab2807f2acc01f80811495022e065850b0f8605f452540818196142c724837705e2037c0458da31f42020412f417d87ea3abc816817c82f31c0c2d28178831b000c60141898006315a0c1c0031759032e06e9341019629f20bccd890e7d04d60018cd28213232439e40cb94e6037406581090eba240a084c10901ba032c8bd8ab5023a2a22084c0cb01ba101454a40cb9476037408483fb01961cec99d810901ba16d41fd80cb0e7604d42b2922e826b0f7c0da8aab14e62a7c3b682e309a61514380822703f204d40c68a5e82a7000c5f041438006328209ec0031c2904ee2d28703103a13ca084c0cb021228c45168591146e28f42e788f90ebe1b52084ca7301962a542c885d10212038c55a8aab14be16941444109877a2ad449c8aa481972acc539810901ba28ec3fa8ab5019615ec97f82fb26a6489c13f40cb8e6617440da83d709ca02cc1ee83b10eba0b8c3a688c5119a20cc8ea80cb14be) (ReplayFast.packedGroup 6 0x2d402b8d0d19d60b8c3b38311118a231c46687911066091c65f934106fa2cdc0d980ef13e217e48968d331a6e34d424285a31e2503be0d98ceb0ba615042b0855b1a6a34dc39384d30b4e1c6c28d90d4807311448bd8f490d8602d402b80ef1a5e1adc01c80fb0ab6113469189690e4e407a07dd17b016a33942ed89f11a2e251c691934f066203c42bf89270eba17ca077c4511e921b0c02b86b7020e03bc2ad8d6b089a0382077c10700ae1adc077809908a23d2436189f101f635ac226843d1ebe11a4856410780ae1adc07784511e921b0c08384c70132156c22690a508c23daa083c4c700ae0b8c97b868b0ece0f7404c845122f63d2436189f101f61c9c22681ed1a8a04248cf934703d603c4173902681f7092c8dc820a81df45ec02b8bf101f60b8c5f18c0b098e1d9c18892f7118e233434587911066091c5ed80ef1bee2fec7eb838717f903be6058767016a015c3bb80ef0a4e2fd2077c31111921e5435b83dd1032229c49380ef17fd03ee05a8bea8173420436e90d4816b145c2ca80f10a7e015c2ed80b501721e3c0a0802107e603ec734875d027235d46b586b716ba35446b085a90b9a06cc083413987d604246be8927118a353c69f91190d5a443c6614109924e351207dc1391ad6174c07d40b58b2a03c429f802100ae02d42938e69027235a46b5875f021104e62e680fb81f62d746a8828f18bd03ee1f580fb1a9e2d04621875f100d03ee1f589270ebe0b7c1478b5a816b015c010853f0b2a03c43ae81090fd20fcc07e8f6f02c21adc8bd8171063a268c07d8d3d016a358207dc057004214fc2ca80f102120fcc05f8f490d86040443b80fa821335a45a78d6b1a6e0f0c2e983eb098e24e4181885d100e3514345848318a216c495640fb87d607b44938d328173176c38840b58272219c140405787123d2436180b908a245ec2ed80570b620d4c293878f266e1d7422687270d66326c26980e118d22be438d81b30b4e435420990b880af0e0c7a4805722f631ba02bcf490d860f9c7a486b30ba6015c0e185950a2e14fc07889270cd61d7c3ca81091939015e24285d30d66130c1f380b90b46075c3b38311268e249c46288c901e244643ca934f12f612d402b80b5125606cc0dc81f30f7203ea05ac0b908a23d246088c9d040616cc57f81dd016a32120e1c6b309860f9c05c8f490bb6070c63d855b269e03c4493875d0ebe17cc2d98d2c838712142e985a31dd224aa05ccf490fd2324a05ac3b507f63d24266848509fe16ac0e181b3071603c48e18161269e006c1ca884310ae12fc95280b9016a1a2c3468691073e1ccc94e86b30ba6231446487af03f61e5426a84d7096a10fc2208608873f32ac64f85b32352134c2a288e0872b445c43083110272327a1c5c92707133d2465443878ab617e21c1cf49191d0dbe08b81da85bf317c3af8c5c8543182c6ec429797661a4c5ce41d38c42161416f8697052d06ee1bf818c82c70e541f88411037e06ec4a9810302c506ee1bf80070d160e9c1ca81bb1796074c1509225147e4d6c1b78dbc83a70dfc1bd83148043145c0108151807e2aba010c15103a63e6401081010e49074e0a880c501a20e720a8c3f3079207340e9857d1b6e078c07e81510c2d0d2e02a877e85e30a0c1728288844f089c15881e905e10d260f48182868f242448586d70dc643a21a1c693046d0cee0cb8756841f000c1db92c280ff117c015807f0c5a17fc1d187a10f3e4674362820f09d20d2c3d5433988fa4772018c4e70061000e0018a50866f000c4c94335800639fa197c00309b5015600180548657000c34d40f5800603d2192c00311510c360018e588617000c76b42ff8006304a17cc00316f10bd60018ca285e3000c5ab42e98006352216fc00315450b76001854e8597000c2a842c9800631b2161c00316410b060018ce2857f000c64842bd8006357215dc00316990ade0018d2083e7000c0f942b580062e42158c0031a510abe0018d148557000c66642a7800632e214bc00314b90a460018c40851b000c619428b80062f42144c003177d0a1e0018b6a8507000c5f4427d8006301213bc003165d099e0018b5884cb000c59f425f8006301a11fc00315ad08ee0018bf2846f000c646423580062c02114c00318f9089e0018bae8443000c695421b80062ec2104c0031a9907e60018ca483ef000c62d41f1a1c244a20f7c15b0e1614220c2c0ff030a40b20c5c18b1d5e061c1c8822f07ea0ddc846835b22b206048c641e7827e28f20c5c18b01ae06d20c5c8b5045e062c14b81cf06ee09620e7c0a7022e39da0c5ceaf116a08bc13583f50316040c326820505e60eb48ab862910f1062e05380e71d26483c73b861f042618a4317825c830f09ac760914882f315644a240878e6e1ce4043415d8c6a13ea09dc3870cf102f61c780bc827317342698545087a147208ec00316a9041e2698485104a19aa07cc01b015501de17e83128037000c00d807716aa000c6b280031ae201544088cd303d22eb407c8d49023a041c650411d80060ecc16f82670d7605741ff8cfc81f3000c02a8d6f017626243f783d119f901de00d80771ad62d3c66781b303d22e9c8bd8f4919ee326c49f82df105e1d9c123407780360ecc03b845122f63d2407c85b303ba047409c8cdb1952341416f813b048e1d7428385271ac2)) (q (ReplayFast.packedGroup 6 0x4ca4005817707260f1c411823906a21c8c30787db0ce60864816834704fe242c05d830720ee1b6483d40d580ee0fc41178e8b0726208a05dd0132009012e025817702960fc499480770e2e054c05d8b5b16ba12bc46291190d5a206c5a340bb82a6052c1f8932900ee1c5c05d8d75095e2314422921902960fc49948c5d0302353c06a8c0883031a5c3d640bb82a601dc38b80bb118a12bc1ba829503020e442368c0a8177052c88c88350fc21a2c40d81770d5a02ec1228c4c82a7012c0a58f4900ee1c5c5628bb502a60fc40a593291e922ecc41a87e116ee1a2c12282968017163c00540d5829616c403b83f1045e0dcc74592bf0726090c9858185205a455c35486ef2399012e18283f102964ca498181771e9201dc38b8c0916da302c02580d482ef052c1f893291e9201dc38b91f502ee088c5898b8326060c1410b89510096302a111c17707e247d43ae9179162505de1ba814b07e24ca47a480770e2e47d43f384190eba05dc60e8cdb0e2e12bc8158cd88413159447e809b03870dbc0904177970a2dc45c3883502a722cc88b91508297063472380550ee904f683986cb20e9046e2d9805481cb2fec3818bda806b07040b1803481ab3a0c5fa40bb9d061ab469f407786ea0fd428280d50832480c1c8839306ba21547f7816101e201dc3ae8b5d01ca2b1203bc0d524060e4c7f780f107ea0e441ae816110aa10643ae836116da039406a83610fce480c1e583f507220d741c988551fde10640b080f102361d7462f80bb00ee2fe208dc75d1aea2ecc072c50125c1035620c83f524060e441ad835d05a20354058825105fa268c08c40d5a4060e441e383cb075e1d7435880d507ea0d6c11780e5020b041490e8bf6820b1a543498bba81cb3d241fa835b045e14140728aef17862f140e18b6081cb3d241fa835b045e1414072810516de2ae405d8b68820b4c844628845223204143f087df15a504165fb87ad15b5039656e8bf90176303206ad20307ea0e441ad80c9845e0632040c735010102de21a80450aa5022602a80dc8073022405b803900aa02d63bd8811066a1b0c05a4039816e035404480c9029600e4072801b0209039601c8089016e0154408877b04960cd4361832b0d5e440201cc0e5007215742fc410584520abc11082b7130e09da072c089016e04f2064c0db11fa00e205bc0b712c6062205bc08900aa204408280d51b42140c01c80c904420adc9a8817702e20b044c480b7055d032601c80d50d2a0f0404480551022041417280c901ca099c08d8741117e20cc9a8854b061a0cdc205411b8b4a16a415e84230411039628180d50d2a0f04044805510220414244817702e20c44462911902361d0430d861d1109032604480551022035441a88b3222e0c4401c850301120154408810501aa02ec0bb8171041202de30d80b68113015401980c90d860cd40448223051e0fcc02a877501ca420c1b982e10515032604483f300aa0322044c089044608fa044c28f007200846d085030446054c13382bb0586262413281710111054e1118105051e00e441a88b3222e054c71090bd04bd054e85e8152817716b405d81ea819304140648502851f062402a8752847f1cec3ba8039004239a4147826715de08d42e983c10d2a0bbc04e823e851f39a43618335051e07dc17f8bd5118a44643f090d70dba420a147c6c3066a20d44599117051e0b84841428f859238840fc42818bae23e213fd08b04fe425436c909284ff422c13f86d1212109fe365908a848f083422c8f70841b080c105846308ae3d6a105c46708ca1dba040c0810029080e3138abd08d2117c85041fd8a123f1439740e98afe03a20fdc81b0dde10da0f9c8a506d507b628785111fd907ae34987cf1155077631e872e83af1acc65441b7866a43c209ec05510221dfc0db8727066a1b0c09e910283971acc35b8c82837306e45f341c38b5a22c20dccbed16ca22645e44141a5a210cc893871e827316048f541079716346463b8d1311d6337a080c407134903f62ec855b0a55015e02b828d05c60bfa06ac055006503263ba80e5115a105a05fc2b105c60bd205ad08300ae0bfc0fb827f0519015e17082e5045100e602b803900aa02fc2448099011e06640cf81a3066a1b0c05a83f31f3210440f181fd11ed02d6408877b016902fe05f80c9126e1b0a064c039019224dc19a40c9807201543bd88112106048c16790f90dba435a05fc03901de0fcc28b80bf0192131c0918121020a0cd436190a51ed611848648041112d032601c805700aa048c06a80c9073a3e6447b851707e61dd42b382cd082d015e02b817b269e0cc408080fd09ba239401140578072015c07cc0550eea038679f818c80af03bc01c805510221dec02b80f902960d4c19286ab098e434a05ac32f2105015e01c805510221dec02b80ef016a02647b192e7035902d601c818c80af0df40c64039820e156c07780b500ae11447a486c30072113435b80e10ece131c18888c10dd503862ad80e11ad5041e07780b500ae0b8c01c86b71e921b0c8368451020e11347a486c320ea19e404c905b08be3d4205ac0ef1e921b0c05a80570d6e131c8bd81070e4e4354098c96902623492083c55b020d03be0e580571a7a2fc435a8f490d8603ba084c5f7120a17c2083ca09066103ee106883481df174c399809922f6) (q (ReplayFast.packedGroup 6 0x11ec0299005000a158c06e8123062e1b64803405980a64014002820d03fe3ffc7a187c10332068c0cf88a5201a3f447fe8fc120160cb419f830900b2019c2ad813480b315842ab80df0ae60d7a029c0591e86014c2b081fc80a701647a181eb00b23d0c23f80531ffe229480588a31f8207f47fe832d0612155c0e382aa80b300140298fff08f2085a029c0532411003e007843680a749347e8847308ee09141268ff50456403402c87eb247e0d143288f4300a63e6c451875b0d4a3f02122d26f04b108ae239889480a749347e8805304561fb492b82571e861c744518fc08403038402a877f201d072e8b88329024106762da803f24b62aba0cbc65d0401059e95d80c58346065c0c680c502ce03f42ec837b033a3f541ba836522ee2f6c56c8be318121d7c17581cb1c563c949368bfa83971764940862b17f615fc715875d24b5059e062867906f606340cb837503461a7c0b3917103962ff20b3cf6f16da2ff41b2917717b62f8c0b388c30e361b847ef4243807610cc099c5af0559031609980c50749052e2fb92e30b0e16c43a487450a124b42062c18d036a06742da9107072240640d180c501d2052a099c197031a06740d18a4b0bb6078c1cc91c3011e23dc07481328483026c06e423fa00600140ee820b200a11dc7ff423d88aa0b7211cc455059508de22a844481df131c077423588ca03ba111c46101dd087622f80ee84331174077421788b603ba106c45901dd082e22b80ee840b11a407741ff88ce03ba0eec46301dd03de2ab80f6839707740e540a5814a043205dd0370175074e34581d283b711e40ed401b87f6006a0f7c5b903dd057632d815c83fb18cc19c41fb83be46a20f9c5cf1255024e319809281ef13640ff926d02ea03da0f6c4b10a22143c7ef41dd83da3fac28c90de83b715848da41d79fb212c4289905c83a309ac1e383f10759072e7f290ab0a2642ca0dcc1bf0b62165c2ed91e8827b1acc12f4107868e242c083813c82ef0c0414e411b8a5a14c40b2410792161b4436c907880e7199c03985d908a5034e35986b714e9031e1028918800f031c003805507aa026c04781dc818f001c02a81f30ea9030e23e81d081731adc0eb405b803a006408a400780b6001c27e80b880b7016c09040c180aa1dcc20c40b98246046c1ea80db049d016e02d80b8814b034c05240b983b6048a02dc05b024502966fa801080b7046c052836b07aa093c069800700aa048407481fd00b605244a9405b824202941ea800706d6034c08d805501d207f41b4874f0d4207ec12792110e961d7402d929b0d86056c00d81cb03720bb43938131020e130c86a400782360f543a7868b000e1d2c1b580550bda048c063824f09ee0302052c11b07aa029427e92b3049e048a052c63d00aa4a6c08d83d50246031c06d80d3049e029421a870b0e0e083499b801b034e17dc090821d02ee05ac3a28bcf07021c9c09880c3001a082c16980b8841b01543b985f68417082c072825d00e20a4c9b2887c84170f5412982d50d3a35ea101c4cd01dd07ae23f91f083bb40d40ee843483bf046c2d980dc83a3095433c40e181ba0154408875d01c1071e21e80ee83870ce4367843882d3077c55740cb82d2032c06e40e58902039407741b180e24b920cdd13f23e506160c28197024605dc0ba806f0242029c0208022830b05dc0d8817702f60d3c06e85d901d21e0c1bf813e83031b8c876413f827e28ea0bbd17d0c06065c240817701df0c3c0778a9e82ef180c0cb80e4825f16b411a85a50b520afc1a08236825b0f1c71b8f9f0c5e05da07cc0f901b9040e0918121018e25ca07dc1c3024503362d681ea8187031c102812d019902de3af80fa80bf017c55740af811200ca056c7e706fe02b41f8800b04d622441e38035047a367a056c26b00160fc498f80ad03023612056c0770eba005498f83f1001609ac44887e7078e00d47a4812102c6040c05683ad018602bc05b81a7025a0d54320818e816f1fe411287cd053d02be07f826b0bda17bc091859701b602bc309848a806b158405b8455006a09ac1e3812f0bb24b8c259412f806a09ac1f8812f00ee02dc22a83f1006a45fc33c931f0eba005444d80e50b1a09040c0c08f022e243a05bc03504d60f1c1f89329001645fc98f8561112202dc0978249013609a448881779af235da05bc5610bb21c449718619016d04be49481c6806b206c1f880350726104413883a11e92158499880e9025e052e042833a825f0e4c0e8827102462f94211844b0cf20c3c072c203041a082c1238f58806b03947ea85af00ee0fc4994800b029600d498f8561113603a4284858b0b1e18f437a870f075a4564207839711050246048812e82974c7c07285af00ee1d741f893290ac20c4c21180e90a1206fc00a814b085a1c3c3a482f722b2103c1b782da829718dc94985ed02c903961f880e50162052c6d2838482a7003405cc0b90d9a1b2c834414b81ca048408180b1070903961f880e50296040c6d28118829703941f8800b0295053610f825a829705240ac895324fa3742072c3f1001600f4072814d01da03fc80e8dd081cb16448f740d581ca302203bc41907e2105c1c880770bee15842b281a3243e048a03bc2b9062617dc2c3819b034204ca005c00b0eba3bf2025c60f2521002e025829501aa47d403b83f10296) (ReplayFast.packedGroup 6 0x48d40e6400386ca00e406e80032452094c0b64003823a00e402a8003005e075c171815680ab0474070803901ba08a415a8055055d00ce01380e1007203740448091031a094c01992290546255c3db80b3023a0f1c11380cd005d013e1a580dc806702240198189004e063412986330122038434a8101207e03847be904f0552013c33886590449013e02780e100f61e7c36284e9046242da080c0dd031a009c1bf834a81230d9433480e100720374044868b0c5e024413e828704be04f45389321118a44643f0811d0226190c0c38f8f0d0a4cd2048c62f011202447c786a70d0a4cd40a140918112024474780b481234084757402781ba02440808259004e06dc09d817705360a641098119016a254c1798aba82ef02246e188a10d0a050e40980b4827703740808259012204ec14d8122827706dc048808905421aac06e810104b2081c07080390276256c06c811d044e29240bb81d68203024406e8101116e048a080c0910c5e00e406e8089036e040435586cf02d9040601c816d01f7022406e864304de1afa057c08904fa03743498695047648a41444091812209640c6409181ba02bc95981b701ba0d2c01c80dd015e0244446816d01f6081c0f6811d01c200e406e8089044e29240bb869503ae42648278101001a085419e82c081f711e407d80dc812318d404880dc815f02246cc80ae81231834048821e815f02bc044832501c203741a581011a5a0abc14685a9101e22ec42489a0815f038406e8089036e0d2c17480af050609f434989a4815f06dc96d82e901ba0d2c0708039011202d4057818b0b521a4c0a1904f20fe0b8c15982b5054e263411041b7811236620c1c2751ff1060608e8039069104be0048f4f042e416205ac0af01560edc01c80dd011203843bd8183016a1b0c0c0833503e20b8c0fc82f9025e22c434586db068648a40db821104a60c2c84d418381121dec05780ab0072086c0c180e101ba02240f4811d0752075434a907f0d560a8476e81c90e5a46441c78393028a254c16d41d583aa07da10dc0ab00720374172823d0472086a11ec039030602ac17280e1015e07561db808901ba0c6c46291190fbe07a408e83a9047a3c9c7d481d4847b03741d480d9052108e60fb81e9075204720f8c0890ef607c211bc3230fa5061e06e80890ef60bc41e980d701c6044c0c3909a82af16a407081568457022482a837d02f908967be90d3042e42da0fec0752299010e12c826100864d220f8c32f03031b0c0c041ed8c6619ea0a0c03b028107ae55283c30ebe1f7c45d88490d2616ac4d041d7845207a417c411381ae0f4c4ab863b044a073201cc03901b9034609180d10242069c392806d0225071e0e986ab0019028e1e28379222208448d180a3212d070e0f681d68373013c923936c80f700ac03d41a391d241820cfc3f1082240948a2419780564de42c9418181c20cd48414135952a0b8c539411b86fa006a089c0e50c66070a079cf73218207fc10b90dd046242b205dc7450f3902360fa8385048500a60148bfc80cf487c0fa812280cb038419286ab00ae41fa02ac055056222ac459884d0ba9017636e818080b30e3c960405381e6197c289850f1fc5013688783c50732468c193815b03e100fe1be816680531af45f1400980123d3410e90568013082c11a8f4a800300fc000805300ca06b2000c03f1e86014c801808d00ba3ffc237803f1e8600047e0802900ca3f440268053200640140028009146601ec3d2886d0472139c36c80bb201601648034009807e3d0c0008fc1005201947e8804d00a6019c8014001807e3d0c029900300124014102800502262224805862500021e9492b886d112608f46c0850b0c92110c7fa4113807e3d0c02990030012401410280651fa228cc11e886f0f5200fc7a18001200900260299003007e3d0c004808d846a0012033c23d10de1ea403d406580ca401401f8f4300a6400c033821d1f463ffa033c065200a002601f8f4308de00247ff40658226023401f8f4300a6400c1028067084619a40328e431b021894311900b200e120408d849d094200143d3867f0175023601f80530cd219243228ff5201a0614131875080cf19a40468005032e3fd409a8066832f00fc7a180532006081404680050cd206141318751201a19140898d81026b188c05d86df200e466c8074113807e3d0c0299003040a224c92b937c811b00fc7a1805320060814334900b0c4a01747ff8071000a023413180671fea1de4333838c80cf00fc7a180532006081432480671b01023601f8f4300a6400c10281851fea19246c0889324ae1bb40c98fc080bb00fc0048f42807f04d42388fff08fa4014323803f000a014c801823d10d6474c25682371f3612ac02e90091fea027c7fd403f826a026c09a803f08e23ffa01fc053200614447e8850b0c9e04d403281911f8200fc0cb813901d202340898f86811b073c05381b90119065e120813580a608fa06fc60b24e5014604f81668013014c801821d00a6400c0288fd10a220022028c13500a6400c002937d0f3e1e94362886d00a208f428584ab1fee4022028c33306ae037a004c05100a6400c0028009107621b411e4009846e192c32984ad20123fd40048f9a826b014c80180f52019037e3d58ff480b31a040cb405380b2159402940679126495c000405380b2)))) (q (q (ReplayFast.packedGroup 6 0x2e479d8fb31f7e08b47d540a983561b0c0b480d321de43543719080814b05a401b405b815603640bb80a4802303340018237002204540b5805b179e03440af40a1801206bc01d80a0814f03ac01e823701d9029646f929e813b42ec86d82171f09021e05f80b480fb130c552407b9c6a46c41bd80c0806f034c46b90fe805f00bc090811f01b604dc1e3809d04aa095c84b80bb083100be05280a7010e0444008805b006e25cc3cd8117005e01ec05481a502be038403e40a986fe00ba03dc37925b500be08580870222029400880a7006e25cc08b802f01b6182c33c80cd034e056c21c402f81b60f1c162810b005e01ec152402f8216195c1e380c307420e6c05483630cf2033401781238052054a085c6330ce5030e32a86c6810f02941e380ad07e2058c1358dff010e030c7cf8e36818709ac1f88ded1f3e1532043c163015a0fc4052826b1bfe1954319808703a247a43f39159021502961e380a5015a459c135810d053e09cc30290211aed02961e3811100b6271409180170186029202bc05721963ddc10b90b2825f0384066807525a20406066812f020e01d4080412f819a07f2080d157086d024e04981ae801f0374070813b089a182c00740ff88f607d202bc0571ec207fc85340df81be432c1028f6c81bf077411a8f768013000c00440c7800e37dc28f40098246037c06380e5059e4094004812301be031c0729025059e03cc07f81a3217d03fe09180df018e1b5c0974009801203fc080821d1ed61b347b44101a1461b3485240ff846a082c7af86cd1eb9037e06b8091243d031e05880f50395031632c8a0c810b05440428168817702ec0708430814b029406340bba33e18e416780c5017602fc20787bb0d5502ee21880d7023203a405d40c58f16239c0d740c1a25a438204dc6b303cd02561bf80c4810703d42f4852f0105019e033808d81220472033c067013e025406e84350866037c046409985c229ca047c1b5027d019e06e80f500ce292a042c113027d020e04881c1228d00d607a8a0d03da14d2017c4471bd5002e08e80fb00160374017811d012203d403381df036e013a017c0dd034e05ec07d811d234201d404881df036e1aac31c80fb062e47ec09f83c70f75002e02291a08007000c04d8083001604047d491b88017000c033809b010602142c387250391000e00580b90132059c001836f00ce002c35880c9074a0794901400b805e021404d806701ea113401a809902ce019c064800b01820e92005c09902ce000c1b780b5010a1b0c00587768007047c00180ff010a026c03380f5089a1b0c0178079817200d601a807921820864852407983ba08348564035a1ba42c410590c88007019c04280c9023e045404d808f000601e401a81328007021404d80670b0e000a099c38502960462005d2030016373402c408d839a13640c8813280070234001419d833a000a0e6d233000504ce09980028393090c001407380e6000a0e3c1db000505e60bc80028297052c00141bb92fa000a03cc079000502b60568002836f227c0014035806a000a0d5c209000501de03b8002831b4c9c00140fd81fa000a00fc01f000503a60748002827304e400141098212000a0c5c89b000506263c78002830f14ac0014181922a000a0bed2e3000505de37780028107020c001416d9faa000a0abcf6f00050516994800282871654001413d8a0e000a09dcbbd0005049e9a08002823b4cdc0014119a45e000a089d17b0005040e8e180028203406400140fb9036000a07cd211000503d62ec800281c717b400140e18ac2000a06ec55b0005035e2d78002819b159400140c98bb6000a05fc773000502d62fb8002816717d400140b18be2000a057c5ef000502ae2da8002812316c4001406780064b8c001809b1136019a044c1a9034e02640b3407b8876001c13a406592624b4202ec0030246048407292e300da176425192e5020d015e10682231ed9015650b8a4d03d6293a027ca25156607ac55a403982d2071a019c003002a1d746cd402b84062a92001c02b01ba00cc1a08edd01b21cb447e8145000600e408c8953145610da01cc0dd0e5a051407180d90b7e02244d180b1102e0d32001c02b01ba00cc817834101f2000c07080dd01120d2c19586af02fa43cc3699100806700ac06e879b01121aac19280f901c2037402780890d560c9407c800301c203741a5805d21a500ae07c81810155000e02a80030cb6283406480f9000600cc015805700720372015c00300ca093406e834b02ba00cc32d80e104023d5482a802b26fa1e848ce8f95210e21d4838807b08de422407a905e80f718cc02a8003011203741ab844f0356488a032c0dd0696000c0ae865b01c23fe419780af20fd015602a80890ee9015606e80b50006049c79f887b0241013e1a5907e807300e40814003800600ce06e802f813204da013c3ef2229000e01381bb0066009c1b280e100720224027800300ca015c0178055023a29242d68695041e02aa02ac6cf01b900be1b280e10072022406e827d044e0d041154003804e013c019836501c200e406e8089000609f405f8227207a08aa001c02700660d94070803900061a2c017811d0fc222cc88b805504520ad4140822080ab16b40708039041e0b8c0eb402f8c5e03741e980d7005e03ea001c0dd00060f4c06b82a3005f) (ReplayFast.packedGroup 6 0x7b481280dd001604bc0da8085002206f404d8f2c8023002c06e812f010a03340078a0d0c2a031431981ed204a020400880e1038e06540458153013a038c0b2400f825e037400a800b01ba04bc0668011010a003a00ac01302261c9a008c1990021004e005808e8023002c00981b5027e004c06481e3071e004400580150312006407081410eed006606484e10016006437e801500ce2abc0c4811322e21c9c0e14019802a0324081806103c613840058011021e033c05e86a30eed00560da80c909c2040c0f181130022005400c8067155d006601580bb039e002c28580850e4e02f437e9068802b032400580cd021100460088013825e000a008c011019202cc09e809101fe02d2008c00b033a04fa005c01d0026004406680e10032055c0a183f300161d740578015003e371c219401f819206f451785970a46183c6e384368017002c20c4019803a004c00c86c30222034c016400b803e002c34f401f86ea00740058169002203341bf8679012a003e0078056803b04bc00840138022004c0b681a1195d004e1f881450026006600880cd01dd004e00e801100320dd40099359266208bc0cc83588027004c525401d87e200440668a0d0cf2409432d91452661006600880e100324c7c357401980161c9c009931f003205a486c40198022038446b80138032004406680e100ee0c4c01980e3037e004c03281008033004406680e1009e01dc05d8100802f009471a8631007e1c32008c0110006006400e8113052a0f1c52f80d30d86026400b401d8016004400181690e4e006406986c3003a0444026401d8022020c0058727000605a400c80d30d8642040a880c902ae0fcc41b819108223e447e783c7038a297c1708a1a8033004400c803b01950066008808307e210441c980030fce37b400c805905ae292c0869157013e067c0a640198022000c04187e714be002c20c80bf00060544525822f1512289455980b71569005e0888078802300640be8021004e006400b818b0012007c11b88fd024201d400880ad01d9005e00b80291226002c00c81870039008600b8029122600640c3802102ae050c0b8802f02fa0152017c07511ed00a6005801722fa0392013c37b00a1006600b80e5004e00bc1bf837b062a002c3938017016a021c2078037034e239401a801900da04840a8815f0072112c5ee80b9005100e621184270072039c3dd40298e4e03cc01480de806b00dc47281a7005e02d4207840d010e009c1bf92c506f616342c580170016114c97286150c16163c19083ad006a09b41508106806b021c017837b06fe009c00580c9002e052401a4037810e009c017837f258a0dec00580c90afa161c00b81930dce01c40d8818f08a6182c2c78509006b10e402e872723d20b640148036805f03240138017001606bc0d68129031e01c40724027802e002c1ba81ad01ca46048be8026805b247c7dc40258c1e37c200bc00b004a005c1f7837504f20bf403781af02a20a548fa8027078e196c0ae8a0d005a03ac355807d00d6297a016c423084a057a00bc231004a002c05a801706fe01bc0d6802d012600e46878048805b002c1bf806f004a02d40168a0d204a196c0cf80b902d242e47c0821d21c900b61bf81af035a04a4005806f02a2108c21280490fba057a00bc025016a002c33c863323b200b400b8423005e23f42518122805f443c005867323b202d405f807b005e0a84091402f801604b405240178cf208c401280b5017e002c0c1801701ae238c03a8041008e0a8c01c40178462009405a86790162032400b803511fa00bc03a80ed0b22238a01ac0bf001600760a88054802f002c00b801d046e063c557807d00a500b600583f1081a01240d6402580161c9c32b800b06ea0a540d781ad078e0d5c012804b0ce500968fa80428017011400580dd01d200d2005c0fb008a019c0bc80fd01ba145c01681ab046e0484005837b06fe0dd40f090110f0a26b40c6802f0bd2009406a810521ea41ec82581b91ef100b60da802d06fe05e407e8054805b05e406e8067035e01f40d6817500c603f407a80e9027206dc0058a4b005a029c0e9816e805b028c0168284808b019c022408386fe059a022c04506fe292c06e80e5036e023428b8009046e23f40908075089203b40568114808b025c04180dd035a06bc03781b502520112041c08301ba06bc03780fd02aa013a041c0dd035a05fc0d7812900c603d43c0804502b2020a022c04502bd025e1bd80dd00a337b402840638b060472028c06300a101e648f8fae80c70dec03780f5221e0e6420c80bf078a00fc093804f0312066a028c37b00de36cc08891f50d861c9c05c8169009b247c7df403f807e0384028837b012e44b41e2815b009a3b3406b80f9023a01e441e814f00c501e601f805106f603840ad80d7023a02d402687e724321c9c024405181c202d40558776809b069c02881a8807f056c07080c1015200fc050806722e2013408c87dd0d8601e2060c0e1015703a40f740a982b603840d7837b0231020e04180f6809b01341be8678809b056c070912d01420954196870b009a0462037c1ab0011012606681ab00de012406483f302fa10441e38039817e00e2037c0a903562abc0a880cd028611f40d78129031e01c403780cd035e050c0d580ab084601f448f81d88157408c17d86c3123e)) (q (ReplayFast.packedGroup 4 0x28ea003c003001e05f2002c0010369000e0088001801e002c08c800f001223f4000804100060484072800500b608dc003805d01d90016007800911fa00040208003046e0484072806d004603a405a806f001600fc0c580fb070a09ec03981bb253e08cc2c78381018e4d82000c00f0006002411b88fd0016000421181190fea001c5f24001801e000c0048237024201bc47e800b0002022401e8005063e051c18c806d11c60c5c38f8118800b003c00488fd001a0c5c002400d801e002c0648108800b003c00080890006002406888fd007a057c09580130036408c03792350016048411b81150c7e18cc00a83810e4e04c4126800d06da00140e18d22800b1b7400281971ed9005600782ed07ea35e41634013801e002400581808003003c0018009046e000403a85e88003003c05a806f0002004c00b8745259a20e44d683710245004e007800911fa004c00a831703f50056007800b0231004e000800f00060484034806f001208dc005838102e601d40114001801e01bc1298633001219b41be837700060484034818511fa0da40b080b506ca002c08487770e4e032498c818f08a6046c18b8125026200340a991590e26004c36e800120de42147508ea51ea6411c03f905c8027003c0028fcb218600c486c40118192004a007c0cd001e) (q (ReplayFast.packedGroup 2 0xfc53e40038002001c5448367076200241fd808b156a000c1fc8a73026a26f48ea400380060004004800715120fec0458ab52696017c0f1400782260022002c00500020fec09f8001000e2a942d183fb000a044c5128a89156a49c404581b30fe2121407881f3269e2aba004c001036a0004512800103d2) (ReplayFast.packedGroup 0 0x58001152a00040028aab0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33321 : (runProg 6 (evenMask 217) (s33321,get4 s33321 0) p33321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h56 h60 h76 h80 h88 h98 h103 h104 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33321 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R (R Z7504 u88 88) u104 104),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4698 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1620 16),(R (R Z5407 u20 20) u127 127),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2494 49),Z6182,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3759,(R Z7683 u88 88),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1107,(R Z4838 u8 8),Z1107,Z1107⟩,⟨(R Z1869 u104 104),Z5540,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2708 113),(R Z6452 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,Z4131,Z7850,Z331⟩,⟨Z1311,Z5110,Z1311,Z1311⟩,⟨Z2178,(R Z5701 u127 127),Z2178,Z2178⟩,⟨Z2953,Z6634,Z2953,Z2953⟩⟩,⟨⟨(R u76 Z548 76),(R Z4367 u127 127),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1461 u124 124),Z5241,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2315 109),Z5958,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,Z6879,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,Z7535,(R u65 Z31 65)⟩,⟨Z936,(R Z4759 u8 8),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5442 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R Z6246 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z190,Z3832,(R Z7770 u104 104),Z190⟩,⟨(R Z1143 u88 88),(R Z4869 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u98 Z1967 98),(R (R Z5578 u60 60) u124 124),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2778,(R Z6485 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4179 u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1350,Z5133,Z1350,Z1350⟩,⟨Z2215,Z5738,Z2215,Z2215⟩,⟨(R Z3024 u60 60),Z6681,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u76 Z607 76),Z4427,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1493 93),Z5292,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z6008,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3352,(R Z7087 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3652,Z7563,(R u98 (R u65 Z68 65) 98)⟩,⟨Z986,(R (R Z4785 u8 8) u20 20),Z986,Z986⟩,⟨(R u39 Z1772 39),Z5476,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6350,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R Z271 u8 8),Z3880,(R Z7799 u104 104),(R Z271 u8 8)⟩,⟨Z1171,Z5067,Z1171,Z1171⟩,⟨(R u39 Z2032 39),(R Z5616 u127 127),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6570 u104 104),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4234,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1374,(R (R Z5162 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2242,Z5800,Z2242,Z2242⟩,⟨Z3182,Z6770,Z3182,Z3182⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4519,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),(R (R (R Z5324 u20 20) u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2365 109),Z6066,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3427,(R Z7203 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R (R Z7660 u88 88) u104 104),(R u65 Z115 65)⟩,⟨(R Z1040 u88 88),(R Z4811 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1828,(R Z5508 u127 127),Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z6416,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,(R Z4006 u8 8),Z7825,Z292⟩,⟨(R u56 Z1205 56),Z5090,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2136,Z5656,Z2136,Z2136⟩,⟨(R u56 Z2858 56),(R Z6606 u104 104),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z512,Z4315,Z512,Z512⟩,⟨Z1411,(R Z5193 u20 20),Z1411,Z1411⟩,⟨(R u76 Z2281 76),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3267,Z6854,Z3267,Z3267⟩⟩,⟨⟨(R Z772 u80 80),Z4595,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1557 29),(R Z5358 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,Z6126,Z2435,Z2435⟩,⟨Z3491,(R Z7342 u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R Z7508 u88 88),(R u1 Z9 1)⟩,⟨Z900,(R (R Z4722 u60 60) u124 124),Z900,Z900⟩,⟨(R u16 Z1626 16),(R (R (R Z5415 u20 20) u60 60) u124 124),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2505 49),Z6198,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z174,Z3767,(R Z7687 u88 88),Z174⟩,⟨Z1114,(R (R (R Z4846 u8 8) u60 60) u124 124),Z1114,Z1114⟩,⟨(R u109 Z1906 109),(R Z5550 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z343,Z4139,Z343,Z343⟩,⟨Z1323,Z5115,Z1323,Z1323⟩,⟨Z2185,Z5708,Z2185,Z2185⟩,⟨Z2989,Z6654,Z2989,Z2989⟩⟩,⟨⟨Z556,Z4386,Z556,Z556⟩,⟨(R u29 Z1475 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2319 109),Z5978,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3321,(R Z6951 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R Z7541 u104 104),(R u1 Z37 1)⟩,⟨(R Z959 u20 20),(R (R Z4768 u8 8) u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u98 Z1753 98),(R (R Z5451 u60 60) u124 124),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2527 49),Z6260,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3855,(R Z7775 u104 104),(R u65 Z226 65)⟩,⟨Z1148,(R (R Z4875 u8 8) u127 127),Z1148,Z1148⟩,⟨(R u39 Z1982 39),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R Z2783 u120 120),(R Z6490 u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4187 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,Z5139,Z1355,Z1355⟩,⟨Z2224,Z5745,Z2224,Z2224⟩,⟨(R Z3049 u124 124),Z6688,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z4459 u60 60) u124 124),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1497 93),Z5301,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z6018,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3359,Z7092,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3675,(R Z7577 u88 88),Z88⟩,⟨Z1019,(R (R Z4793 u8 8) u20 20),Z1019,Z1019⟩,⟨Z1800,Z5488,Z1800,Z1800⟩,⟨(R u49 Z2579 49),Z6368,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z277,Z3884,(R Z7804 u104 104),Z277⟩,⟨Z1186,(R Z5073 u20 20),Z1186,Z1186⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z5635 u60 60) u124 124),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 Z2841 56),Z6578,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u76 Z489 76),Z4247,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1382,Z5176,Z1382,Z1382⟩,⟨Z2253,(R (R Z5808 u60 60) u124 124),Z2253,Z2253⟩,⟨Z3199,Z6809,Z3199,Z3199⟩⟩,⟨⟨Z714,(R (R Z4542 u60 60) u124 124),Z714,Z714⟩,⟨(R u93 Z1529 93),(R Z5329 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),Z6080,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3452,(R Z7237 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R (R Z7665 u88 88) u104 104),(R u65 Z125 65)⟩,⟨(R u29 Z1056 29),(R Z4816 u8 8),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1838,Z5522,Z1838,Z1838⟩,⟨Z2628,Z6426,Z2628,Z2628⟩⟩,⟨⟨Z296,(R Z4023 u8 8),Z7833,Z296⟩,⟨Z1254,Z5095,Z1254,Z1254⟩,⟨Z2155,Z5666,Z2155,Z2155⟩,⟨(R u56 Z2864 56),(R Z6613 u104 104),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R Z533 u12 12),Z4323,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z5199 u20 20),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2297 45),(R (R Z5860 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3274,(R Z6858 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u16 Z780 16),Z4615,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1567 29),(R Z5368 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u16 Z2455 16),(R Z6140 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3500,(R Z7375 u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,Z7513,(R u65 Z20 65)⟩,⟨Z920,(R (R (R Z4727 u60 60) u124 124) u127 127),Z920,Z920⟩,⟨(R (R Z1653 u80 80) u88 88),Z5425,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),Z6210,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z179,Z3797,Z7718,Z179⟩,⟨Z1120,(R Z4853 u8 8),Z1120,Z1120⟩,⟨(R Z1945 u34 34),Z5567,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u56 Z2746 56),(R Z6472 u88 88),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z350 u103 103),Z4147,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1335,Z5122,Z1335,Z1335⟩,⟨Z2198,Z5718,Z2198,Z2198⟩,⟨(R Z2995 u124 124),Z6662,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z593 76),Z4402,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1485 93),Z5263,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),(R Z5983 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3333,Z7032,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R Z7545 u104 104),(R u1 Z43 1)⟩,⟨Z968,(R Z4773 u8 8),Z968,Z968⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5458,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2550 113),Z6270,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,Z3868,Z7783,Z244⟩,⟨Z1154,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1154,Z1154⟩,⟨(R u39 Z1989 39),Z5593,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2787,(R Z6504 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z452 65),Z4203,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1359,(R (R Z5145 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2233,(R Z5752 u127 127),Z2233,Z2233⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6699,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z618,Z4487,Z618,Z618⟩,⟨(R u29 Z1501 29),(R Z5306 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z6028,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3373,(R Z7117 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,Z7629,(R u1 Z92 1)⟩,⟨Z1029,(R Z4799 u8 8),Z1029,Z1029⟩,⟨(R Z1815 u97 97),(R (R Z5496 u60 60) u124 124),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2590 49),Z6378,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z284,(R Z3982 u8 8),(R Z7810 u104 104),Z284⟩,⟨Z1193,(R Z5078 u20 20),Z1193,Z1193⟩,⟨(R u56 Z2047 56),(R Z5642 u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2846 56),Z6587,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4258 u20 20),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1395,Z5181,Z1395,Z1395⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R (R Z5815 u60 60) u124 124) u127 127),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3216,(R Z6825 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R Z720 u80 80),(R Z4550 u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1533 93),(R Z5335 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),Z6094,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3460,(R Z7308 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R Z7672 u88 88),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),(R Z4821 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1848 98),Z5530,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6436,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z300,(R (R (R Z4038 u8 8) u60 60) u124 124),Z7839,Z300⟩,⟨(R u93 Z1286 93),Z5100,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2160 u34 34),(R (R Z5677 u60 60) u124 124),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u113 Z2921 113),(R Z6618 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z539 76),Z4335,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u76 Z1442 76),Z5209,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2303 45),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u56 Z3284 56),Z6863,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),(R (R Z4662 u60 60) u124 124),(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u93 Z1581 93),(R (R (R Z5379 u20 20) u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6150,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3527,Z7393,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R Z7531 u104 104),(R u65 Z25 65)⟩,⟨Z931,(R Z4753 u8 8),Z931,Z931⟩,⟨(R (R Z1657 u80 80) u88 88),Z5434,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6224,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3826,Z7726,(R u76 Z184 76)⟩,⟨Z1139,(R (R Z4858 u8 8) u127 127),Z1139,Z1139⟩,⟨(R Z1949 u34 34),Z5572,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2754,(R Z6479 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4166,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1345,Z5127,Z1345,Z1345⟩,⟨Z2209,(R Z5724 u127 127),Z2209,Z2209⟩,⟨Z3015,Z6674,Z3015,Z3015⟩⟩,⟨⟨(R u76 Z600 76),Z4415,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1489 93),Z5278,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R Z5998 u104 104),Z2329,Z2329⟩,⟨Z3339,Z7082,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,Z7553,(R u65 Z64 65)⟩,⟨Z980,(R Z4779 u8 8),Z980,Z980⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5464,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6280,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z265,Z3876,Z7792,Z265⟩,⟨Z1165,(R Z5057 u20 20),Z1165,Z1165⟩,⟨(R u39 Z2001 39),Z5603,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u39 Z2803 39),Z6520,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z478,Z4215,Z478,Z478⟩,⟨Z1364,(R Z5156 u127 127),Z1364,Z1364⟩,⟨Z2238,(R (R Z5780 u60 60) u124 124),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6712,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4506,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1505 29),(R Z5317 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),Z6046,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3386,(R Z7148 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,(R Z7653 u88 88),(R u1 Z102 1)⟩,⟨(R Z1036 u88 88),(R Z4804 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1824,Z5501,Z1824,Z1824⟩,⟨(R u113 Z2604 113),(R Z6402 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z288,(R Z3991 u8 8),(R Z7815 u104 104),Z288⟩,⟨(R Z1197 u88 88),(R (R (R Z5085 u20 20) u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z5650 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2852 56),Z6596,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4294 u20 20),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1407,(R Z5186 u127 127),Z1407,Z1407⟩,⟨Z2273,(R Z5842 u127 127),Z2273,Z2273⟩,⟨Z3235,Z6849,Z3235,Z3235⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4578 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1553,(R Z5347 u20 20),Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z6114,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3471,(R Z7334 u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3739,(R Z7678 u88 88),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1098,(R Z4828 u8 8),Z1098,Z1098⟩,⟨(R u98 Z1858 98),Z5535,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6444,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u39 Z320 39),Z4122,Z7845,(R u39 Z320 39)⟩,⟨Z1304,Z5105,Z1304,Z1304⟩,⟨(R u98 Z2170 98),Z5696,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u113 Z2934 113),(R Z6624 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z544 76),Z4351,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1450,Z5230,Z1450,Z1450⟩,⟨(R u45 Z2310 45),(R Z5907 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6875,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4682 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z5389 u20 20) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6164,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3533,Z7492,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3542,(R Z7505 u88 88),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4699 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1623 16),(R (R (R Z5409 u20 20) u60 60) u124 124),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2496 49),Z6184,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3762,(R Z7684 u88 88),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1108,(R Z4839 u8 8),Z1108,Z1108⟩,⟨Z1871,(R Z5541 u127 127),Z1871,Z1871⟩,⟨(R u113 Z2713 113),(R Z6458 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z332,Z4134,Z7851,Z332⟩,⟨Z1315,(R (R Z5112 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u98 Z2179 98),(R (R Z5705 u60 60) u124 124),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2965,Z6640,Z2965,Z2965⟩⟩,⟨⟨Z551,Z4370,Z551,Z551⟩,⟨(R u29 Z1469 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),Z5962,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,Z6880,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3593,Z7537,(R (R u65 Z34 65) u97 97)⟩,⟨Z953,(R Z4763 u8 8),Z953,Z953⟩,⟨(R u98 Z1749 98),Z5443,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2523 49),(R Z6248 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3849,(R Z7771 u104 104),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),(R Z4871 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u98 Z1969 98),Z5579,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2780,(R Z6486 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4183,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1351,(R (R Z5135 u60 60) u124 124),Z1351,Z1351⟩,⟨Z2219,(R (R Z5740 u60 60) u124 124),Z2219,Z2219⟩,⟨(R (R Z3046 u124 124) u127 127),Z6682,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4435,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1494 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6010,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3353,Z7088,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,Z7565,(R u65 Z69 65)⟩,⟨Z988,(R (R Z4788 u8 8) u20 20),Z988,Z988⟩,⟨(R u39 Z1783 39),(R (R Z5478 u60 60) u124 124),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2575,(R Z6354 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R Z273 u8 8),Z3881,(R Z7801 u104 104),(R Z273 u8 8)⟩,⟨Z1172,Z5068,Z1172,Z1172⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z5622 u60 60) u124 124),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6572 u104 104),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4235,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1375,(R Z5164 u127 127),Z1375,Z1375⟩,⟨Z2243,(R Z5801 u127 127),Z2243,Z2243⟩,⟨Z3183,(R Z6794 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z671,Z4527,Z671,Z671⟩,⟨(R u29 Z1510 29),(R Z5325 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2382,(R Z6070 u104 104),Z2382,Z2382⟩,⟨Z3428,Z7204,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R (R Z7661 u88 88) u104 104),(R u65 Z116 65)⟩,⟨(R Z1041 u88 88),(R (R Z4812 u8 8) u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1835,Z5516,Z1835,Z1835⟩,⟨(R u113 Z2615 113),(R Z6418 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z293,(R Z4007 u8 8),Z7826,Z293⟩,⟨(R u56 Z1210 56),Z5091,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2139,Z5658,Z2139,Z2139⟩,⟨(R u56 Z2859 56),(R Z6608 u104 104),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z524,Z4318,Z524,Z524⟩,⟨Z1412,(R Z5194 u20 20),Z1412,Z1412⟩,⟨(R u76 Z2283 76),(R Z5852 u127 127),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3268,Z6855,Z3268,Z3268⟩⟩,⟨⟨(R Z773 u80 80),Z4599,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),(R (R (R Z5360 u20 20) u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2450 16),Z6128,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3493,(R Z7362 u104 104),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R Z7509 u88 88),(R u1 Z12 1)⟩,⟨(R Z904 u20 20),(R (R Z4723 u60 60) u124 124),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1628,(R (R (R (R Z5416 u20 20) u60 60) u124 124) u127 127),Z1628,Z1628⟩,⟨(R u113 Z2506 113),Z6200,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3773,(R Z7706 u104 104),(R u76 Z175 76)⟩,⟨Z1116,(R Z4849 u8 8),Z1116,Z1116⟩,⟨(R (R Z1920 u97 97) u103 103),Z5553,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2734,(R Z6466 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z347,Z4142,Z347,Z347⟩,⟨Z1327,Z5117,Z1327,Z1327⟩,⟨Z2189,Z5711,Z2189,Z2189⟩,⟨Z2991,Z6656,Z2991,Z2991⟩⟩,⟨⟨Z557,Z4387,Z557,Z557⟩,⟨(R u29 Z1477 29),Z5259,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z5980,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3323,(R (R Z6974 u88 88) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R Z7542 u104 104),(R u1 Z38 1)⟩,⟨(R Z960 u20 20),(R Z4769 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u98 Z1754 98),Z5454,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u49 Z2529 49),(R Z6262 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3857,Z7776,(R u65 Z227 65)⟩,⟨Z1149,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1149,Z1149⟩,⟨(R u39 Z1983 39),(R Z5586 u127 127),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2784 u120 120),(R Z6492 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4190 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,Z5141,Z1356,Z1356⟩,⟨Z2225,(R Z5746 u127 127),Z2225,Z2225⟩,⟨(R (R Z3050 u124 124) u127 127),Z6693,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z615 76),Z4470,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1498 93),(R Z5302 u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2338 45),Z6022,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3363,Z7103,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,Z7624,(R u1 Z89 1)⟩,⟨Z1023,(R (R (R (R Z4796 u8 8) u20 20) u60 60) u124 124),Z1023,Z1023⟩,⟨(R (R Z1812 u97 97) u103 103),Z5489,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2587 49),(R Z6370 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z281,Z3885,(R Z7806 u104 104),Z281⟩,⟨Z1187,(R Z5074 u20 20),Z1187,Z1187⟩,⟨Z2041,(R Z5637 u127 127),Z2041,Z2041⟩,⟨(R u56 Z2843 56),Z6580,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z491,(R Z4250 u127 127),Z491,Z491⟩,⟨Z1383,(R Z5177 u127 127),Z1383,Z1383⟩,⟨(R (R Z2265 u12 12) u60 60),Z5809,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3207,(R Z6820 u88 88),Z3207,Z3207⟩⟩,⟨⟨Z715,(R (R Z4543 u60 60) u124 124),Z715,Z715⟩,⟨(R u93 Z1530 93),(R Z5330 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z6082,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3455,(R Z7270 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3725,(R (R Z7666 u88 88) u104 104),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),(R Z4817 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1840 u34 34),Z5526,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6428,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z297,(R Z4025 u8 8),Z7835,Z297⟩,⟨(R u29 Z1255 29),Z5096,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2157 u34 34),(R (R Z5669 u60 60) u124 124),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u56 Z2865 56),(R Z6614 u104 104),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z534 u12 12),Z4326,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z5203 u20 20),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2298 45),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u56 Z3278 56),(R Z6859 u104 104),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4619 u127 127),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1568 29),(R (R (R Z5370 u20 20) u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2456,Z6142,Z2456,Z2456⟩,⟨Z3503,Z7377,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R Z7514 u104 104),(R u65 Z21 65)⟩,⟨Z921,(R Z4731 u127 127),Z921,Z921⟩,⟨(R Z1654 u88 88),Z5426,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2511 113),Z6212,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z180,Z3799,Z7719,Z180⟩,⟨Z1127,(R Z4854 u8 8),Z1127,Z1127⟩,⟨(R Z1946 u34 34),(R (R Z5569 u60 60) u124 124),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u56 Z2748 56),(R Z6474 u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z351 u103 103),Z4151,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1341,(R (R Z5124 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2199,Z5719,Z2199,Z2199⟩,⟨(R Z2996 u124 124),Z6666,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z594 76),Z4403,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1486 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R Z5984 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3334,Z7033,Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R Z61 u34 34),Z3619,Z7546,(R Z61 u34 34)⟩,⟨Z969,(R Z4774 u8 8),Z969,Z969⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5459,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6272,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z247,Z3873,Z7785,Z247⟩,⟨Z1155,(R (R (R Z4901 u8 8) u60 60) u124 124),Z1155,Z1155⟩,⟨(R u39 Z1996 39),(R (R Z5595 u60 60) u124 124),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6508,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z455,Z4207,Z455,Z455⟩,⟨Z1360,Z5146,Z1360,Z1360⟩,⟨Z2235,(R (R Z5758 u60 60) u124 124),Z2235,Z2235⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6700,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4495,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z6030,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3375,Z7124,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3686,(R Z7638 u88 88),(R u1 Z99 1)⟩,⟨Z1030,(R Z4800 u8 8),Z1030,Z1030⟩,⟨(R (R Z1817 u97 97) u103 103),Z5497,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2591 49),Z6382,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z285,(R Z3983 u8 8),(R Z7811 u104 104),Z285⟩,⟨Z1194,(R Z5079 u20 20),Z1194,Z1194⟩,⟨(R u45 Z2084 45),(R (R Z5644 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2847 56),Z6588,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4270 u20 20),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1396,(R Z5182 u127 127),Z1396,Z1396⟩,⟨Z2269,(R Z5816 u127 127),Z2269,Z2269⟩,⟨Z3232,(R Z6827 u88 88),Z3232,Z3232⟩⟩,⟨⟨(R Z721 u80 80),(R Z4551 u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z5337 u20 20) u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6096,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3465,Z7311,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R Z7673 u88 88),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,(R Z5531 u127 127),Z1852,Z1852⟩,⟨(R (R Z2676 u120 120) u124 124),Z6438,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z314,(R (R (R Z4039 u8 8) u60 60) u124 124),Z7841,Z314⟩,⟨(R u93 Z1292 93),(R Z5101 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2161 u34 34),(R (R Z5690 u60 60) u124 124),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u113 Z2927 113),(R Z6620 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z541 76),Z4342,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1444,Z5211,Z1444,Z1444⟩,⟨(R u45 Z2305 45),(R Z5868 u127 127),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3306,Z6865,Z3306,Z3306⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R (R Z4663 u60 60) u124 124),(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u93 Z1582 93),(R Z5385 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2484 u80 80),Z6154,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3528,Z7394,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,Z7532,(R u65 Z26 65)⟩,⟨Z932,(R Z4754 u8 8),Z932,Z932⟩,⟨(R (R Z1658 u80 80) u88 88),Z5438,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z6228,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3827,Z7729,(R u76 Z185 76)⟩,⟨Z1140,(R Z4862 u8 8),Z1140,Z1140⟩,⟨(R Z1950 u34 34),(R (R Z5574 u60 60) u124 124),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2768,(R Z6480 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4167,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1347,Z5129,Z1347,Z1347⟩,⟨Z2210,Z5732,Z2210,Z2210⟩,⟨Z3018,Z6676,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z601 76),(R Z4418 u127 127),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1490 93),Z5280,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),(R Z6000 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3341,(R Z7083 u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3647,Z7558,(R u98 (R u65 Z65 65) 98)⟩,⟨Z983,(R (R (R Z4781 u8 8) u60 60) u124 124),Z983,Z983⟩,⟨Z1765,Z5466,Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z6284,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z267,Z3877,Z7796,Z267⟩,⟨Z1167,Z5058,Z1167,Z1167⟩,⟨(R u39 Z2002 39),(R (R Z5605 u60 60) u124 124),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u39 Z2807 39),Z6524,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z479,Z4219,Z479,Z479⟩,⟨Z1368,Z5158,Z1368,Z1368⟩,⟨Z2239,(R (R Z5786 u60 60) u124 124),Z2239,Z2239⟩,⟨Z3158,Z6744,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4507,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5318 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),Z6050,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3413,(R Z7150 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,(R Z7656 u88 88),(R u1 Z103 1)⟩,⟨(R Z1037 u88 88),(R Z4806 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1825,(R Z5502 u127 127),Z1825,Z1825⟩,⟨(R u113 Z2605 113),(R Z6404 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z289,(R Z3994 u8 8),(R Z7817 u104 104),Z289⟩,⟨(R Z1198 u88 88),(R Z5086 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),(R (R (R Z5651 u60 60) u124 124) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 Z2853 56),Z6600,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4302 u20 20) u60 60) u124 124),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1408,(R (R Z5190 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u76 Z2275 76),(R (R Z5844 u60 60) u124 124),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3237,Z6850,Z3237,Z3237⟩⟩,⟨⟨Z750,(R (R Z4579 u60 60) u124 124),Z750,Z750⟩,⟨(R u29 Z1554 29),(R (R (R Z5349 u20 20) u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),Z6118,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3472,(R Z7336 u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3741,(R Z7679 u88 88),(R (R Z163 u8 8) u12 12)⟩,⟨Z1099,(R Z4829 u8 8),Z1099,Z1099⟩,⟨(R u98 Z1859 98),Z5536,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2680 u120 120) u124 124),Z6446,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4123,Z7846,(R Z321 u8 8)⟩,⟨Z1307,Z5106,Z1307,Z1307⟩,⟨(R u98 Z2171 98),(R Z5697 u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u113 Z2939 113),(R Z6628 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4358 u60 60) u124 124),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u76 Z1451 76),(R (R Z5232 u60 60) u124 124),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2312 45),Z5935,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3314 u120 120) u127 127),Z6876,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4683 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,(R (R (R Z5400 u20 20) u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6168,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3534,(R Z7493 u104 104),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,(R Z7506 u88 88),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4703,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1624,(R Z5410 u20 20),Z1624,Z1624⟩,⟨(R u49 Z2497 49),(R Z6186 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3763,(R Z7685 u88 88),(R u76 Z172 76)⟩,⟨Z1109,(R Z4842 u8 8),Z1109,Z1109⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5545,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2714 113),(R Z6460 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z334,Z4135,Z334,Z334⟩,⟨Z1321,Z5113,Z1321,Z1321⟩,⟨(R u98 Z2180 98),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R Z2970 u60 60),Z6648,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z554,Z4371,Z554,Z554⟩,⟨(R u29 Z1473 29),Z5245,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z5966,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,Z6883,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3594,(R Z7539 u104 104),Z35⟩,⟨(R Z957 u20 20),(R (R (R Z4765 u8 8) u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u98 Z1751 98),Z5448,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2524 49),Z6252,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z218,Z3850,(R Z7772 u104 104),Z218⟩,⟨(R Z1145 u88 88),(R (R (R Z4873 u8 8) u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1974 u104 104),(R Z5580 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2781 u120 120),(R Z6487 u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z406,(R Z4185 u127 127),Z406,Z406⟩,⟨Z1353,(R Z5137 u127 127),Z1353,Z1353⟩,⟨Z2221,(R Z5742 u127 127),Z2221,Z2221⟩,⟨(R (R Z3047 u124 124) u127 127),Z6683,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4451,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1495 93),Z5296,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z6014,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3355,Z7089,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3672,(R Z7575 u88 88),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1017,(R (R Z4789 u8 8) u20 20),Z1017,Z1017⟩,⟨Z1789,Z5479,Z1789,Z1789⟩,⟨(R u49 Z2577 49),(R Z6356 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z275,Z3882,(R Z7802 u104 104),Z275⟩,⟨Z1173,(R (R Z5070 u60 60) u124 124),Z1173,Z1173⟩,⟨(R u39 Z2035 39),Z5623,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6574,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4242 u60 60) u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1380,Z5172,Z1380,Z1380⟩,⟨Z2244,(R (R Z5804 u60 60) u124 124),Z2244,Z2244⟩,⟨Z3195,(R Z6798 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z682 16),Z4534,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1527 93),(R (R Z5326 u20 20) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z6074,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3430,Z7206,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R (R Z7662 u88 88) u104 104),(R u65 Z117 65)⟩,⟨Z1042,(R Z4814 u8 8),Z1042,Z1042⟩,⟨Z1836,(R (R Z5518 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u113 Z2616 113),(R Z6420 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z294,(R Z4011 u8 8),Z7828,Z294⟩,⟨(R u56 Z1216 56),Z5092,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2146,(R (R Z5660 u60 60) u124 124),Z2146,Z2146⟩,⟨(R u56 Z2860 56),(R Z6610 u104 104),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z528,Z4319,Z528,Z528⟩,⟨Z1413,(R Z5197 u20 20),Z1413,Z1413⟩,⟨(R u76 Z2286 76),(R (R Z5854 u60 60) u124 124),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u56 Z3272 56),(R Z6856 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R Z774 u80 80),Z4603,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5363 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u16 Z2453 16),Z6134,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3495,Z7364,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R Z7510 u88 88),(R u1 Z18 1)⟩,⟨(R Z906 u20 20),(R (R (R Z4725 u60 60) u124 124) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1639,(R (R Z5417 u20 20) u127 127),Z1639,Z1639⟩,⟨(R u113 Z2507 113),(R Z6202 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3793,(R Z7707 u104 104),(R u76 Z176 76)⟩,⟨Z1117,(R Z4850 u8 8),Z1117,Z1117⟩,⟨Z1924,Z5554,Z1924,Z1924⟩,⟨(R u56 Z2737 56),(R Z6468 u88 88),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z348 u103 103),Z4145,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1330,Z5118,Z1330,Z1330⟩,⟨Z2191,(R (R Z5714 u60 60) u124 124),Z2191,Z2191⟩,⟨(R Z2993 u124 124),Z6658,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z558,Z4395,Z558,Z558⟩,⟨(R u29 Z1483 29),Z5261,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),(R Z5981 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3324,(R Z7011 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R Z7543 u104 104),(R u1 Z40 1)⟩,⟨Z962,(R Z4770 u8 8),Z962,Z962⟩,⟨(R u98 Z1755 98),Z5455,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u49 Z2531 49),(R Z6264 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,Z7778,(R u65 Z232 65)⟩,⟨Z1152,(R (R Z4888 u8 8) u127 127),Z1152,Z1152⟩,⟨(R u39 Z1984 39),Z5587,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2785,Z6500,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z446 65),Z4195,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,Z5142,Z1357,Z1357⟩,⟨Z2230,(R (R Z5750 u60 60) u124 124),Z2230,Z2230⟩,⟨(R Z3051 u127 127),Z6694,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4475,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),Z6024,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3368,Z7106,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,Z7625,(R u1 Z90 1)⟩,⟨Z1024,(R (R Z4797 u8 8) u20 20),Z1024,Z1024⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5491 u60 60) u124 124),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2588 49),(R Z6372 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z282,Z3886,(R Z7808 u104 104),Z282⟩,⟨Z1191,(R Z5076 u20 20),Z1191,Z1191⟩,⟨(R u56 Z2042 56),Z5638,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2844 56),Z6582,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z492,(R Z4251 u127 127),Z492,Z492⟩,⟨Z1388,Z5178,Z1388,Z1388⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5810 u127 127),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3208,(R (R Z6821 u88 88) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R Z718 u80 80),Z4546,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5331 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6086,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3456,Z7285,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,(R Z7669 u88 88),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),(R Z4819 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1846 98),Z5527,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2664,Z6430,Z2664,Z2664⟩⟩,⟨⟨Z298,(R Z4027 u8 8),Z7836,Z298⟩,⟨(R u29 Z1260 29),Z5097,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2158 u34 34),(R Z5671 u127 127),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2893,(R Z6615 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z536 u12 12),Z4327,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z5205 u20 20) u60 60) u124 124),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2299 45),(R Z5862 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u56 Z3279 56),(R Z6861 u104 104),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R u16 Z787 16),Z4651,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1569 29),(R (R Z5372 u20 20) u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2467,Z6146,Z2467,Z2467⟩,⟨Z3505,Z7386,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z7519,(R u65 Z22 65)⟩,⟨Z923,(R Z4751 u8 8),Z923,Z923⟩,⟨(R Z1655 u80 80),(R (R Z5428 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),Z6214,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3800,Z7723,(R u76 Z181 76)⟩,⟨Z1131,(R (R (R Z4856 u8 8) u60 60) u124 124),Z1131,Z1131⟩,⟨(R Z1947 u34 34),Z5570,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u56 Z2749 56),(R Z6476 u88 88),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z352 u103 103),Z4154,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1342,Z5125,Z1342,Z1342⟩,⟨Z2203,Z5720,Z2203,Z2203⟩,⟨(R Z2998 u124 124),Z6668,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4410 u60 60) u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1487 93),Z5266,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z5994,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3335,Z7039,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7547,(R u65 Z62 65)⟩,⟨Z970,(R Z4775 u8 8),Z970,Z970⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5461 u60 60) u124 124),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2552 113),Z6274,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z256,Z3874,Z7789,Z256⟩,⟨Z1158,(R (R (R (R Z4902 u8 8) u60 60) u124 124) u127 127),Z1158,Z1158⟩,⟨(R u39 Z1998 39),Z5599,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2796 56),Z6512,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z459,Z4210,Z459,Z459⟩,⟨Z1362,(R Z5147 u127 127),Z1362,Z1362⟩,⟨Z2236,(R (R Z5771 u60 60) u124 124),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6704,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4502 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),Z6034,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3382,(R Z7137 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3688,(R Z7642 u88 88),(R u1 Z100 1)⟩,⟨Z1031,(R Z4802 u8 8),Z1031,Z1031⟩,⟨Z1818,(R Z5498 u127 127),Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z6386,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z286,(R (R Z3986 u8 8) u20 20),(R Z7813 u104 104),Z286⟩,⟨(R Z1195 u88 88),(R Z5082 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2089 45),Z5645,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u56 Z2849 56),Z6592,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4274 u20 20),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1402,(R (R Z5184 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2270,(R (R Z5840 u60 60) u124 124),Z2270,Z2270⟩,⟨Z3233,(R Z6828 u88 88),Z3233,Z3233⟩⟩,⟨⟨Z722,Z4555,Z722,Z722⟩,⟨(R u93 Z1535 93),(R Z5340 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6106,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3469,(R Z7312 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z139,Z3737,(R Z7674 u88 88),Z139⟩,⟨Z1091,(R (R Z4825 u8 8) u127 127),Z1091,Z1091⟩,⟨Z1853,Z5532,Z1853,Z1853⟩,⟨(R Z2677 u120 120),Z6440,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4043 u8 8),Z7843,(R u39 Z315 39)⟩,⟨(R u93 Z1293 93),Z5103,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2162 u34 34),Z5691,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u113 Z2928 113),(R Z6621 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z542 76),Z4343,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u76 Z1445 76),Z5217,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2306 45),(R (R (R Z5872 u60 60) u124 124) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6868,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),Z4667,(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u93 Z1590 93),(R (R (R Z5387 u20 20) u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6156,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3530,(R Z7489 u88 88),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3586,Z7533,(R u65 Z28 65)⟩,⟨Z933,(R Z4757 u8 8),Z933,Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5440 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6232,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z186,Z3829,Z7732,Z186⟩,⟨Z1141,(R Z4863 u8 8),Z1141,Z1141⟩,⟨(R u98 Z1956 98),Z5575,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2769,(R Z6482 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4170,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1348,Z5131,Z1348,Z1348⟩,⟨Z2211,(R (R Z5735 u60 60) u124 124),Z2211,Z2211⟩,⟨(R Z3022 u60 60),Z6678,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4419 u127 127),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1491 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z6002,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3343,Z7084,Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,Z7559,(R u65 Z66 65)⟩,⟨Z984,(R (R Z4783 u8 8) u127 127),Z984,Z984⟩,⟨(R u39 Z1770 39),(R (R Z5470 u60 60) u124 124),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6288,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3878,(R Z7797 u104 104),(R Z268 u8 8)⟩,⟨Z1169,Z5064,Z1169,Z1169⟩,⟨(R u39 Z2003 39),Z5606,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6528,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4227,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1369,Z5159,Z1369,Z1369⟩,⟨Z2240,(R (R (R Z5787 u60 60) u124 124) u127 127),Z2240,Z2240⟩,⟨Z3180,Z6760,Z3180,Z3180⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4511 u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5321 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),(R Z6054 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3417,Z7165,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3712,(R Z7658 u88 88),(R u1 Z104 1)⟩,⟨(R Z1038 u88 88),(R Z4808 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1826,(R (R Z5506 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2612 113),Z6408,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z290,(R Z3995 u8 8),Z7819,Z290⟩,⟨(R Z1199 u88 88),(R (R Z5087 u20 20) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5652 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 Z2856 56),(R Z6602 u104 104),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z502,(R (R Z4310 u20 20) u127 127),Z502,Z502⟩,⟨Z1409,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1409,Z1409⟩,⟨(R u76 Z2277 76),(R Z5846 u127 127),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3264,Z6851,Z3264,Z3264⟩⟩,⟨⟨Z767,Z4583,Z767,Z767⟩,⟨(R u29 Z1555 29),(R Z5353 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),(R Z6122 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3488,(R Z7340 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3756,(R Z7680 u88 88),(R (R Z164 u8 8) u20 20)⟩,⟨Z1101,(R (R (R Z4835 u8 8) u60 60) u124 124),Z1101,Z1101⟩,⟨(R u98 Z1860 98),Z5537,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2681,Z6448,Z2681,Z2681⟩⟩,⟨⟨Z328,(R Z4126 u20 20),Z7847,Z328⟩,⟨Z1309,Z5108,Z1309,Z1309⟩,⟨(R u98 Z2176 98),(R (R Z5699 u60 60) u124 124),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2942,Z6630,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4359 u60 60) u124 124),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u76 Z1453 76),Z5236,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2313 109),Z5939,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6877,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4687,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1617,(R (R (R Z5405 u20 20) u60 60) u124 124),Z1617,Z1617⟩,⟨(R u49 Z2492 49),Z6172,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3536,(R Z7501 u88 88),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R Z7507 u88 88),(R u1 Z8 1)⟩,⟨Z883,(R Z4707 u127 127),Z883,Z883⟩,⟨(R u16 Z1625 16),(R (R Z5411 u20 20) u127 127),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2498 49),Z6192,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z173,Z3764,(R Z7686 u88 88),Z173⟩,⟨Z1111,(R Z4844 u8 8),Z1111,Z1111⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5548 u60 60) u124 124),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2719 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z340,Z4138,Z340,Z340⟩,⟨Z1322,(R Z5114 u127 127),Z1322,Z1322⟩,⟨(R u98 Z2182 98),(R Z5707 u127 127),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2978,Z6652,Z2978,Z2978⟩⟩,⟨⟨Z555,Z4378,Z555,Z555⟩,⟨(R u29 Z1474 29),(R Z5246 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z5974,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,(R Z6947 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R Z7540 u104 104),(R u1 Z36 1)⟩,⟨(R Z958 u20 20),(R (R Z4767 u8 8) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u98 Z1752 98),Z5449,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u49 Z2526 49),Z6258,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R Z7774 u104 104),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),(R Z4874 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1978 39),(R (R Z5584 u60 60) u124 124),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R Z2782 u120 120),(R Z6488 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4186 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,Z5138,Z1354,Z1354⟩,⟨Z2223,(R (R Z5744 u60 60) u124 124),Z2223,Z2223⟩,⟨(R (R Z3048 u124 124) u127 127),Z6684,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R Z4458 u60 60) u124 124),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z6016,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3357,Z7091,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3674,(R Z7576 u88 88),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1018,(R (R Z4790 u8 8) u20 20),Z1018,Z1018⟩,⟨Z1799,(R Z5480 u127 127),Z1799,Z1799⟩,⟨(R u49 Z2578 49),Z6366,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z276,Z3883,(R Z7803 u104 104),Z276⟩,⟨Z1174,Z5071,Z1174,Z1174⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z5624 u127 127),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6576,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4243 u60 60) u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1381,(R (R Z5175 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2247,(R Z5806 u127 127),Z2247,Z2247⟩,⟨Z3198,Z6802,Z3198,Z3198⟩⟩,⟨⟨Z696,Z4535,Z696,Z696⟩,⟨(R u93 Z1528 93),(R Z5328 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6078,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3451,(R Z7207 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R (R Z7663 u88 88) u104 104),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),(R Z4815 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,Z5521,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6424,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z295,(R Z4015 u8 8),Z7831,Z295⟩,⟨(R (R Z1222 u8 8) u20 20),Z5093,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2152,(R Z5662 u127 127),Z2152,Z2152⟩,⟨(R u56 Z2862 56),(R Z6612 u104 104),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z531,Z4322,Z531,Z531⟩,⟨Z1414,(R Z5198 u20 20),Z1414,Z1414⟩,⟨(R Z2289 u124 124),(R Z5856 u127 127),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u56 Z3273 56),(R Z6857 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z776,(R (R Z4611 u60 60) u124 124),Z776,Z776⟩,⟨(R u29 Z1566 29),(R Z5364 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2454 16),(R Z6138 u104 104),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3498,(R Z7370 u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R Z7511 u88 88),(R u65 Z19 65)⟩,⟨(R Z907 u20 20),(R (R (R Z4726 u60 60) u124 124) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1645,Z5420,Z1645,Z1645⟩,⟨(R u113 Z2508 113),(R Z6204 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3794,(R Z7708 u104 104),(R u76 Z178 76)⟩,⟨Z1119,(R Z4852 u8 8),Z1119,Z1119⟩,⟨Z1940,(R (R Z5556 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u56 Z2738 56),(R Z6470 u88 88),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R Z349 u103 103),Z4146,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1332,Z5121,Z1332,Z1332⟩,⟨Z2197,(R Z5716 u127 127),Z2197,Z2197⟩,⟨(R Z2994 u124 124),Z6660,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z564,Z4399,Z564,Z564⟩,⟨(R u93 Z1484 93),Z5262,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),(R Z5982 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,Z7029,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R Z7544 u104 104),(R u1 Z41 1)⟩,⟨Z967,(R Z4772 u8 8),Z967,Z967⟩,⟨(R u98 Z1756 98),Z5457,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2549 113),Z6268,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,Z7781,(R u65 Z233 65)⟩,⟨Z1153,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1153,Z1153⟩,⟨(R u39 Z1987 39),Z5592,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2786 u120 120),(R Z6502 u104 104),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4198,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,Z5143,Z1358,Z1358⟩,⟨Z2231,(R (R (R Z5751 u60 60) u124 124) u127 127),Z2231,Z2231⟩,⟨Z3105,Z6696,Z3105,Z3105⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4479,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1500,Z5305,Z1500,Z1500⟩,⟨(R u109 Z2356 109),Z6026,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3370,(R Z7114 u88 88),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,Z7626,(R u1 Z91 1)⟩,⟨Z1025,(R (R (R Z4798 u8 8) u20 20) u127 127),Z1025,Z1025⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5493 u127 127),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2589 49),Z6374,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z283,(R Z3978 u8 8),(R Z7809 u104 104),Z283⟩,⟨Z1192,(R Z5077 u20 20),Z1192,Z1192⟩,⟨(R u56 Z2044 56),(R (R Z5640 u60 60) u124 124),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2845 56),Z6586,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z495,(R Z4254 u20 20),Z495,Z495⟩,⟨Z1394,(R (R Z5180 u60 60) u124 124),Z1394,Z1394⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z5814 u60 60) u124 124),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3209,(R Z6822 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z719 u80 80),Z4547,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5334 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),Z6088,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3458,Z7288,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3732,(R Z7671 u88 88),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R Z4820 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1847 98),(R (R Z5529 u60 60) u124 124),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2670,Z6434,Z2670,Z2670⟩⟩,⟨⟨Z299,(R Z4030 u8 8),Z7838,Z299⟩,⟨(R u93 Z1281 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,Z5674,Z2159,Z2159⟩,⟨(R u49 Z2895 49),(R Z6616 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z537 u12 12),Z4334,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1440,(R Z5206 u20 20),Z1440,Z1440⟩,⟨(R u45 Z2301 45),(R (R Z5866 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3280,(R Z6862 u104 104),Z3280,Z3280⟩⟩,⟨⟨(R u16 Z793 16),Z4655,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1580 93),(R Z5376 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2473,Z6148,Z2473,Z2473⟩,⟨Z3506,Z7390,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,Z7520,(R u65 Z24 65)⟩,⟨Z930,(R (R Z4752 u8 8) u20 20),Z930,Z930⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5430 u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6218,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3823,Z7725,(R u76 Z182 76)⟩,⟨Z1138,(R Z4857 u8 8),Z1138,Z1138⟩,⟨Z1948,(R Z5571 u127 127),Z1948,Z1948⟩,⟨(R u56 Z2750 56),(R Z6478 u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z380,Z4155,Z380,Z380⟩,⟨Z1344,(R Z5126 u127 127),Z1344,Z1344⟩,⟨Z2204,(R (R Z5722 u60 60) u124 124),Z2204,Z2204⟩,⟨Z2999,Z6672,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4411 u60 60) u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1488 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z5996,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3337,Z7054,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,Z7552,(R u65 Z63 65)⟩,⟨Z979,(R Z4777 u8 8),Z979,Z979⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5463 u127 127),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2553 113),Z6278,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z264,Z3875,Z7790,Z264⟩,⟨Z1160,(R (R Z4903 u8 8) u127 127),Z1160,Z1160⟩,⟨(R u39 Z1999 39),Z5602,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6514,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z466,Z4211,Z466,Z466⟩,⟨Z1363,(R (R Z5154 u60 60) u124 124),Z1363,Z1363⟩,⟨Z2237,(R (R Z5776 u60 60) u124 124),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6708,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4503 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1504 29),(R Z5314 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z6038,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3385,(R Z7145 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3707,(R (R Z7652 u88 88) u104 104),(R u1 Z101 1)⟩,⟨Z1035,(R Z4803 u8 8),Z1035,Z1035⟩,⟨Z1823,(R (R Z5500 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u113 Z2603 113),Z6400,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z287,(R Z3990 u8 8),(R Z7814 u104 104),Z287⟩,⟨(R Z1196 u88 88),(R Z5083 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2090 45),(R Z5646 u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u56 Z2850 56),Z6594,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4278 u20 20),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1406,Z5185,Z1406,Z1406⟩,⟨(R u76 Z2272 76),Z5841,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3234,(R Z6848 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z724,Z4563,Z724,Z724⟩,⟨(R u93 Z1536 93),(R Z5343 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2398 45),Z6108,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3470,Z7323,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z141,Z3738,(R Z7675 u88 88),Z141⟩,⟨Z1095,(R Z4827 u8 8),Z1095,Z1095⟩,⟨Z1854,Z5533,Z1854,Z1854⟩,⟨(R Z2678 u124 124),Z6442,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4047 u8 8) u127 127),Z7844,(R u39 Z316 39)⟩,⟨(R u93 Z1299 93),Z5104,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u98 Z2164 98),(R (R Z5695 u60 60) u124 124),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u113 Z2933 113),(R Z6622 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z543 76),Z4350,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u76 Z1447 76),(R (R Z5219 u60 60) u124 124),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2309 45),Z5902,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6872,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4671 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),(R Z5388 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6162,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3531,Z7490,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,Z7534,(R u65 Z29 65)⟩,⟨Z934,(R Z4758 u8 8),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5441,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6244,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3830,(R Z7769 u104 104),(R u76 Z187 76)⟩,⟨(R Z1142 u88 88),(R (R (R Z4865 u8 8) u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1960,(R Z5576 u127 127),Z1960,Z1960⟩,⟨Z2777,(R Z6484 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4178 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1349,Z5132,Z1349,Z1349⟩,⟨Z2212,(R Z5737 u127 127),Z2212,Z2212⟩,⟨(R Z3023 u60 60),Z6680,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z606 76),Z4426,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1492 93),Z5283,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),Z6006,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3351,Z7086,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,Z7560,(R u65 Z67 65)⟩,⟨Z985,(R (R Z4784 u8 8) u20 20),Z985,Z985⟩,⟨(R u39 Z1771 39),Z5474,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2557 113),Z6292,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3879,(R Z7798 u104 104),(R Z270 u8 8)⟩,⟨Z1170,Z5066,Z1170,Z1170⟩,⟨(R u39 Z2031 39),(R (R Z5614 u60 60) u124 124),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6532,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4231,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1370,Z5160,Z1370,Z1370⟩,⟨Z2241,(R (R Z5799 u60 60) u124 124),Z2241,Z2241⟩,⟨Z3181,Z6766,Z3181,Z3181⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4518,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5322 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),(R Z6056 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3422,Z7168,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z113,Z3715,(R Z7659 u88 88),Z113⟩,⟨Z1039,(R (R (R Z4810 u8 8) u60 60) u124 124),Z1039,Z1039⟩,⟨Z1827,(R (R (R Z5507 u60 60) u124 124) u127 127),Z1827,Z1827⟩,⟨(R u113 Z2613 113),Z6414,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z291,(R Z3999 u8 8),Z7821,Z291⟩,⟨Z1203,Z5088,Z1203,Z1203⟩,⟨(R Z2133 u97 97),Z5654,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u56 Z2857 56),(R Z6604 u104 104),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z510,Z4314,Z510,Z510⟩,⟨Z1410,(R Z5192 u127 127),Z1410,Z1410⟩,⟨Z2279,(R (R Z5850 u60 60) u124 124),Z2279,Z2279⟩,⟨(R u56 Z3266 56),Z6852,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4587 u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5357 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6124 u88 88),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3489,(R Z7341 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3758,(R Z7681 u88 88),(R (R Z165 u12 12) u20 20)⟩,⟨Z1105,(R Z4836 u8 8),Z1105,Z1105⟩,⟨Z1864,(R (R Z5539 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u49 Z2682 49),(R Z6450 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z329,Z4130,Z7849,Z329⟩,⟨Z1310,Z5109,Z1310,Z1310⟩,⟨(R u98 Z2177 98),Z5700,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2946,Z6632,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z547 76),Z4362,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u76 Z1456 76),Z5238,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2314 109),Z5954,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3316 u120 120) u124 124),Z6878,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4691 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1618 16),(R Z5406 u20 20),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2493 49),Z6178,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3538,(R Z7503 u88 88),Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33321 ok33321)
