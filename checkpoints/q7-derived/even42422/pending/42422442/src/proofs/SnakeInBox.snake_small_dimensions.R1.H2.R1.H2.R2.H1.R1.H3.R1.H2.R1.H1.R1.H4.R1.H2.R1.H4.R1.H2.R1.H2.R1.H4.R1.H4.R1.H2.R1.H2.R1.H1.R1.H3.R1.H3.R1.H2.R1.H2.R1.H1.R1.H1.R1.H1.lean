import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s17919 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 882802294390292528) (lf 57349) (lf 57349)) (node (lf 130304007577741) (lf 129753378652196) (lf 130304007577741) (lf 130304007577741)) (lf 48934106505241) (lf 3375457)) (node (node (lf 13490004101) (lf 1071984265065775208) (lf 13490004101) (lf 13490004101)) (lf 65424767508503) (lf 7852564549) (lf 1409068)) (node (node (lf 7822230220957885309060) (lf 108861583835156) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 17114341567) (lf 16443662547) (lf 7084369473998944649260)) (node (node (lf 10551960982613777399830) (lf 13154058308) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 128107132035271) (lf 3416479) (lf 1130512368053829652))) (node (node (node (lf 4630618117) (lf 140749300785200) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 1044949469739221048) (lf 131403384938639) (lf 131403384938639)) (lf 1826971) (lf 3187075)) (node (node (lf 85771370446980) (lf 114358336749576) (lf 85771370446980) (lf 85771370446980)) (lf 516139) (lf 7986815079) (lf 116560312827956)) (node (node (lf 118209782161559) (lf 127553416003606) (lf 118209782161559) (lf 118209782161559)) (lf 140750441922748) (lf 16577880279) (lf 7822284278442500816950)) (node (node (lf 125906229502117) (lf 17181573200) (lf 125906229502117) (lf 125906229502117)) (lf 1712209) (lf 3490077) (lf 1130534358420930582))) (node (node (node (lf 1543577607) (lf 138001863344196) (lf 1543577607) (lf 1543577607)) (lf 105564995961004) (lf 6376054815) (lf 98966247473176)) (node (node (lf 783713206178758790) (lf 6051198665889813790732) (lf 783713206178758790) (lf 783713206178758790)) (lf 2056347) (lf 1908841) (lf 117661166649416)) (node (node (lf 31337759301653) (lf 891795195497594902) (lf 31337759301653) (lf 31337759301653)) (lf 1468229559387742214) (lf 16510779624) (lf 747682759690207244)) (node (node (lf 11879637157) (lf 7231871364596804927524) (lf 11879637157) (lf 11879637157)) (lf 64327403610181) (lf 3375405) (lf 16846340214))) (node (node (node (lf 11208417415) (lf 1071965573368102982) (lf 11208417415) (lf 11208417415)) (lf 64324987297813) (lf 1153045214564942032) (lf 139648446742556)) (node (node (lf 117108257235091) (lf 936825694213242892) (lf 117108257235091) (lf 117108257235091)) (lf 12685058205) (lf 8523735087) (lf 7822239228152575868956)) (node (node (lf 253979) (lf 108863462883376) (lf 253979) (lf 253979)) (lf 57730333745223) (lf 9445881521099734106334) (lf 1130494775464869902)) (node (node (lf 11745468587) (lf 129753378390052) (lf 11745468587) (lf 11745468587)) (lf 65426915254343) (lf 3522881) (lf 882796796832153638)))) (node (node (node (node (lf 1204357) (lf 936845489918836784) (lf 1204357) (lf 1204357)) (node (lf 8707655931444491223180) (lf 140753327390756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12691792317210438565960) (lf 3539297)) (node (node (lf 9597722763) (lf 1130538761970434152) (lf 9597722763) (lf 9597722763)) (lf 855784546461073558) (lf 16443580645) (lf 100067235512366)) (node (node (lf 47832447000599) (lf 135249863294996) (lf 47832447000599) (lf 47832447000599)) (lf 12819226783) (lf 2007157) (lf 7822284272944942678060)) (node (node (lf 855771350710796430) (lf 17181474884) (lf 855771350710796430) (lf 855771350710796430)) (lf 114912455598217) (lf 3211529) (lf 1130500273559961622))) (node (node (node (lf 9463472261) (lf 138001997414456) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715651726) (lf 9002947964452679057476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 2056395) (lf 3416479)) (node (node (lf 94568470126724) (lf 17180983304) (lf 94568470126724) (lf 94568470126724)) (lf 1548459) (lf 7449927719) (lf 109963377180726)) (node (node (lf 100615985488007) (lf 6125057705276382412822) (lf 100615985488007) (lf 100615985488007)) (lf 1613893) (lf 17114783927) (lf 116561118134336)) (node (node (lf 1324087980348203014) (lf 16509747288) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 15034097864) (lf 3490079) (lf 11812429872))) (node (node (node (lf 2617368583) (lf 1130534361507938372) (lf 2617368583) (lf 2617368583)) (lf 12148170899) (lf 15101321375) (lf 1245208)) (node (node (lf 12013723795) (lf 6125057699778824273932) (lf 12013723795) (lf 12013723795)) (lf 4362575901) (lf 15638241481) (lf 1835104)) (node (node (lf 48932092846103) (lf 108862657576996) (lf 48932092846103) (lf 48932092846103)) (lf 117661167575174) (lf 2056435) (lf 891797947766325260)) (node (node (lf 15637815463) (lf 1062940782530707492) (lf 15637815463) (lf 15637815463)) (lf 12544308436063486623764) (lf 3424565) (lf 90170355810340))) (node (node (node (lf 1122313) (lf 114359611883600) (lf 1122313) (lf 1122313)) (lf 103915996881045) (lf 140752589652176) (lf 100066161770526)) (node (node (lf 99516339658901) (lf 90169483231246) (lf 99516339658901) (lf 99516339658901)) (lf 4362592303) (lf 1144045712696983726) (lf 6420241643651337650206)) (node (node (lf 1269899) (lf 135251742343216) (lf 1269899) (lf 1269899)) (lf 57729796874309) (lf 17249067233) (lf 936833944174329870)) (node (node (lf 15772016811) (lf 7305793448880598712356) (lf 15772016811) (lf 15772016811)) (lf 118211661586583) (lf 3342661) (lf 936839992360697894)))) (node (node (node (node (lf 80273610948740) (lf 1044931880975925296) (lf 80273610948740) (lf 80273610948740)) (node (lf 1433647) (lf 1071986465498316848) (lf 1433647) (lf 1433647)) (lf 1827037) (lf 3309929)) (node (node (lf 13624270987) (lf 1130538762373087342) (lf 13624270987) (lf 13624270987)) (lf 1107989974220062870) (lf 15906676933) (lf 116559910174766)) (node (node (lf 87421443301523) (lf 7305649324896429572116) (lf 87421443301523) (lf 87421443301523)) (lf 11806208975238779568176) (lf 16443547861) (lf 139649520484396)) (node (node (lf 1351717) (lf 135253218738246) (lf 1351717) (lf 1351717)) (lf 936859236700815496) (lf 3162383) (lf 1130512368188047382))) (node (node (node (lf 10000375941) (lf 16846258232) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622125) (lf 1107993268392230980) (lf 35737416622125) (lf 35737416622125)) (lf 15101304989) (lf 3539325)) (node (node (lf 1215997189164187654) (lf 8560172030501967134728) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 1564843) (lf 16040927463) (lf 139650191573046)) (node (node (lf 6715326495144419672198) (lf 738672808166719510) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 125358554284229) (lf 140204310323383) (lf 117661166649416)) (node (node (lf 12282355879) (lf 17181769832) (lf 12282355879) (lf 12282355879)) (lf 15034097864) (lf 3309861) (lf 16845946950))) (node (node (node (lf 4765048839) (lf 140750642962500) (lf 4765048839) (lf 4765048839)) (lf 1089971177462849682) (lf 1843297) (lf 86871887822876)) (node (node (lf 46731190509587) (lf 738667310608580620) (lf 46731190509587) (lf 46731190509587)) (lf 499765) (lf 15906726091) (lf 139653010145376)) (node (node (lf 48932092846089) (lf 130852890460196) (lf 48932092846089) (lf 48932092846089)) (lf 1646665) (lf 25502318652) (lf 1071941932861472780)) (node (node (lf 15637717129) (lf 1062946280088928292) (lf 15637717129) (lf 15637717129)) (lf 121510330671253) (lf 3359035) (lf 90170356072484))) (node (node (node (lf 9740205143286557491204) (lf 1130534362313244752) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1098981675319574692) (lf 1990885) (lf 116558836432926)) (node (node (lf 99516339626117) (lf 738668407972724750) (lf 99516339626117) (lf 99516339626117)) (lf 4228309023) (lf 1144045712696983726) (lf 95668115193886)) (node (node (lf 10478020865789331144716) (lf 13959299128) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 57729259970569) (lf 141304291655872) (lf 1130534357884059662)) (node (node (lf 26941055082509) (lf 1153029267752779812) (lf 26941055082509) (lf 26941055082509)) (lf 1108007568553951382) (lf 3260743) (lf 1130531060959739942)))) (node (node (node (node (lf 2483101701) (lf 1130534360165761072) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 107758045659192) (lf 61026049777679) (lf 61026049777679)) (lf 1810587) (lf 3162487)) (node (node (lf 1946263557) (lf 675614716802023432) (lf 1946263557) (lf 1946263557)) (lf 35737953542169) (lf 15369543845) (lf 100067638165556)) (node (node (lf 100615985504407) (lf 10066788374) (lf 100615985504407) (lf 100615985504407)) (lf 1441187618913452080) (lf 2023543) (lf 7379517380278345973806)) (node (node (lf 12148121765) (lf 15839395920) (lf 12148121765) (lf 12148121765)) (lf 15772246155) (lf 3375389) (lf 1044920335768289302))) (node (node (node (lf 13221666949) (lf 891820488761327684) (lf 13221666949) (lf 13221666949)) (node (lf 11879702701) (lf 1044949469739286608) (lf 11879702701) (lf 11879702701)) (lf 6510338135) (lf 3506559)) (node (node (lf 86871016292486) (lf 936823495189987336) (lf 86871016292486) (lf 86871016292486)) (lf 1466523) (lf 16040911047) (lf 123158187999296)) (node (node (lf 7896026205551489900678) (lf 1153011674626949142) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 125358554259588) (lf 17249001705) (lf 698136016963354636)) (node (node (lf 15503515783) (lf 135255903092846) (lf 15503515783) (lf 15503515783)) (lf 16309215443) (lf 3227943) (lf 1933467))) (node (node (node (lf 13355786375) (lf 138001997561926) (lf 13355786375) (lf 13355786375)) (lf 29140480991253) (lf 193520556818512) (lf 100066027552796)) (node (node (lf 46732801187861) (lf 9002749775282748817420) (lf 46732801187861) (lf 46732801187861)) (lf 12953559221) (lf 130307833233580) (lf 7084324429206577840156)) (node (node (lf 84122707067016) (lf 11140530214) (lf 84122707067016) (lf 84122707067016)) (lf 40136939708425) (lf 1720444884026638398) (lf 698140415144149006)) (node (node (lf 1044931881714614408) (lf 882795691481956388) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1098999269653364884) (lf 3350935) (lf 140748495478820))) (node (node (node (lf 110511187370119) (lf 130852286480472) (lf 110511187370119) (lf 110511187370119)) (lf 1098981675319459988) (lf 133056612319460) (lf 98967589650476)) (node (node (lf 6641530511650192507012) (lf 82473304375316) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8523341855) (lf 7047094321) (lf 105563719991326)) (node (node (lf 990895282651873428) (lf 16509747256) (lf 990895282651873428) (lf 990895282651873428)) (lf 57730333745161) (lf 3227907) (lf 792718756500865044)) (node (node (lf 97318390292645) (lf 9002902910864219226148) (lf 97318390292645) (lf 97318390292645)) (lf 48934106603593) (lf 3391829) (lf 1130537658029604902))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1130511270421233712) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130303739076749) (lf 1107975676206186532) (lf 130303739076749) (lf 130303739076749)) (lf 53332287332425) (lf 3408225)) (node (node (lf 13490135177) (lf 1130534363923857512) (lf 13490135177) (lf 13490135177)) (lf 65424633159703) (lf 7852564517) (lf 116559775957036)) (node (node (lf 1237015) (lf 114359142055956) (lf 1237015) (lf 1237015)) (lf 12819292335) (lf 16577880275) (lf 100067101294636)) (node (node (lf 10551960982613777399822) (lf 127556503011396) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 114912455614601) (lf 3514795) (lf 1071941933398343700))) (node (node (node (lf 2483200005) (lf 107762541953080) (lf 2483200005) (lf 2483200005)) (node (lf 7010555477762724118670) (lf 891820484265033796) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1728715) (lf 3219847)) (node (node (lf 94567463469188) (lf 9127526408) (lf 94567463469188) (lf 94567463469188)) (lf 11584834534455200006170) (lf 7047274567) (lf 123157382692916)) (node (node (lf 100615985488019) (lf 130851950936086) (lf 100615985488019) (lf 100615985488019)) (lf 1153027620231151792) (lf 16577880247) (lf 109963377180726)) (node (node (lf 125906229436549) (lf 15570108504) (lf 125906229436549) (lf 125906229436549)) (lf 6510223433) (lf 3522845) (lf 1130538756467507222))) (node (node (node (lf 2617319431) (lf 1044942876092203076) (lf 2617319431) (lf 2617319431)) (lf 1466419) (lf 8523603999) (lf 100065759117336)) (node (node (lf 1204243) (lf 90169349013516) (lf 1204243) (lf 1204243)) (lf 9224227824150015983770) (lf 1621353597059760200) (lf 139651399532616)) (node (node (lf 48929945346069) (lf 91270471270436) (lf 48929945346069) (lf 48929945346069)) (lf 127008023060679) (lf 17181884648) (lf 792718755963994124)) (node (node (lf 11208532105) (lf 7305658340891777351716) (lf 11208532105) (lf 11208532105)) (lf 48933972254741) (lf 3391789) (lf 2097307))) (node (node (node (lf 13355901063) (lf 1130534361642156102) (lf 13355901063) (lf 13355901063)) (lf 93091568025198314593337364) (lf 123709958095056) (lf 94568603549726)) (node (node (lf 99516339626131) (lf 8560226075896518934540) (lf 99516339626131) (lf 99516339626131)) (lf 12684992669) (lf 140203773485231) (lf 105563585773596)) (node (node (lf 1286299) (lf 114361021104176) (lf 1286299) (lf 1286299)) (lf 48933166964745) (lf 9445881521099733975230) (lf 792718756098211854)) (node (node (lf 11611234443) (lf 1098968476816965668) (lf 11611234443) (lf 11611234443)) (lf 48934106488855) (lf 3547567) (lf 1130511269750145062)))) (node (node (node (node (lf 1138823) (lf 1130517867491098672) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486540) (lf 7674728331454972461094) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 12691792317210438565912) (lf 3178857)) (node (node (lf 11476770955) (lf 138004683128942) (lf 11476770955) (lf 11476770955)) (lf 1107989974220161190) (lf 15638241477) (lf 105564793733166)) (node (node (lf 30238650327059) (lf 17181081620) (lf 30238650327059) (lf 30238650327059)) (lf 17114325167) (lf 7852433461) (lf 7896071249239915102252)) (node (node (lf 999886538786652302) (lf 114362497499206) (lf 999886538786652302) (lf 999886538786652302)) (lf 128106595131529) (lf 3260681) (lf 137998776074262))) (node (node (node (lf 10000343173) (lf 138002668585016) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715618958) (lf 9076734940747651481668) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1663131) (lf 3441021)) (node (node (lf 1171471) (lf 891787497708126216) (lf 1171471) (lf 1171471)) (lf 1548443) (lf 7986798663) (lf 1490998)) (node (node (lf 118208171532423) (lf 738672806019235862) (lf 118208171532423) (lf 118208171532423)) (lf 5704851525) (lf 16577781943) (lf 117660629778496)) (node (node (lf 1324114369164197927) (lf 2097240) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 1712328) (lf 3178789) (lf 2056248))) (node (node (node (lf 4764852231) (lf 1098986071620747332) (lf 4764852231) (lf 4764852231)) (lf 16308936883) (lf 17114587351) (lf 116558433779736)) (node (node (lf 14161436819) (lf 738667308461096972) (lf 14161436819) (lf 14161436819)) (lf 532541) (lf 1908965) (lf 2080894)) (node (node (lf 31337759285257) (lf 114360215797796) (lf 31337759285257) (lf 31337759285257)) (lf 126457260597382) (lf 2056427) (lf 936833944040112140)) (node (node (lf 15637733513) (lf 9002758795676143108132) (lf 15637733513) (lf 15637733513)) (lf 134704470319301) (lf 3359031) (lf 882795697320525860))) (node (node (node (lf 1188963496369373188) (lf 138002668650576) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 134702859460757) (lf 843877) (lf 105563719991326)) (node (node (lf 117108525703317) (lf 114358739402766) (lf 117108525703317) (lf 117108525703317)) (lf 4362592287) (lf 131407344877742) (lf 6715389548831227346974)) (node (node (lf 1286173) (lf 17181311024) (lf 1286173) (lf 1286173)) (lf 44535120437257) (lf 17249067201) (lf 85221681332238)) (node (node (lf 15771984011) (lf 882795692824231972) (lf 15771984011) (lf 15771984011)) (lf 135804116066455) (lf 3162439) (lf 1130517866820010022)))) (node (node (node (node (lf 1089541) (lf 1130531061630828592) (lf 1089541) (lf 1089541)) (node (lf 26941189316623) (lf 1099008063262588976) (lf 26941189316623) (lf 26941189316623)) (lf 1810643) (lf 3285391)) (node (node (lf 7453250302387237781643) (lf 81372987424776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737953558581) (lf 15906676901) (lf 117659421818926)) (node (node (lf 100615582834835) (lf 9076536755975767752724) (lf 100615582834835) (lf 100615582834835)) (lf 1441187619047702584) (lf 16443547829) (lf 9371900847131911159852)) (node (node (lf 1315079681447600132) (lf 17181491270) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 1044945627757707400) (lf 3244303) (lf 936833944711200790))) (node (node (node (lf 11074117765) (lf 130852286480440) (lf 11074117765) (lf 11074117765)) (node (lf 3288719405) (lf 936857580050448454) (lf 3288719405) (lf 3288719405)) (lf 14832803997) (lf 3359103)) (node (node (lf 96217938911371) (lf 7674737322161552801800) (lf 96217938911371) (lf 96217938911371)) (lf 1564827) (lf 16577798375) (lf 109964048269376)) (node (node (lf 7895918115861830975622) (lf 8560027923010472411158) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 116561655931012) (lf 140204310192311) (lf 139652339056726)) (node (node (lf 11745419399) (lf 15973843054) (lf 11745419399) (lf 11745419399)) (lf 5839167571) (lf 3326245) (lf 16846028880))) (node (node (node (lf 9597689991) (lf 936857584546742342) (lf 9597689991) (lf 9597689991)) (lf 1482805) (lf 1585320401457315920) (lf 94568469331996)) (node (node (lf 29139004497941) (lf 8560027917512914272268) (lf 29139004497941) (lf 29139004497941)) (lf 4094009373) (lf 16040943819) (lf 95667712540696)) (node (node (lf 84122774184073) (lf 134151425392676) (lf 84122774184073) (lf 84122774184073)) (lf 44535120453701) (lf 3113020) (lf 1107970729880502284)) (node (node (lf 15637815433) (lf 9002803831672416895012) (lf 15637815433) (lf 15637815433)) (lf 134704470204565) (lf 3391803) (lf 1044925283906158628))) (node (node (node (lf 1188989885655097350) (lf 1130538760359821392) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 1098981675319574676) (lf 1925351) (lf 123155906297886)) (node (node (lf 117108525670533) (lf 7231862345302922264590) (lf 117108525670533) (lf 117108525670533)) (lf 8523341879) (lf 7449944145) (lf 6715425577628246376478)) (node (node (lf 103914386137229) (lf 720952) (lf 103914386137229) (lf 103914386137229)) (lf 57730333810761) (lf 3162371) (lf 10403086356)) (node (node (lf 90671650296583557193433100) (lf 891802892078989348) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1108003719927611542) (lf 3293511) (lf 138004548337702)))) (node (node (node (node (lf 4630585349) (lf 1130537658700693552) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122169870) (lf 936857579513495608) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1827027) (lf 3252619)) (node (node (lf 3020136461) (lf 9127264264) (lf 3020136461) (lf 3020136461)) (lf 1405154423445291032) (lf 9003074085041038983332) (lf 105565196386356)) (node (node (lf 118208171548823) (lf 108861718052886) (lf 118208171548823) (lf 118208171548823)) (lf 141300197744817) (lf 69826975031351) (lf 123156980039726)) (node (node (lf 11611185285) (lf 130855843250256) (lf 11611185285) (lf 11611185285)) (lf 15705137290) (lf 3391773) (lf 1130531059885998102))) (node (node (node (lf 13221798021) (lf 1130512371275055172) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783085) (lf 129756331442256) (lf 106114751783085) (lf 106114751783085)) (lf 8523620447) (lf 3539327)) (node (node (lf 95667109314694) (lf 8560226073697495678984) (lf 95667109314694) (lf 95667109314694)) (lf 2056371) (lf 16040911015) (lf 139650862661696)) (node (node (lf 7896026205551422750854) (lf 7231871356900223533078) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1630279) (lf 17248985321) (lf 698140415009931276)) (node (node (lf 100617059360903) (lf 135256305746036) (lf 100617059360903) (lf 100617059360903)) (lf 14430134419) (lf 3260711) (lf 2056428))) (node (node (node (lf 10134610055) (lf 1044943975603830854) (lf 10134610055) (lf 10134610055)) (lf 31339638464533) (lf 193520556769360) (lf 109961632350236)) (node (node (lf 83418980840614172431630340) (lf 9076536751577721241612) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 12953559213) (lf 15906717868) (lf 94568469331996)) (node (node (lf 10268885128) (lf 114360350015526) (lf 10268885128) (lf 10268885128)) (lf 48933703852103) (lf 141304358953199) (lf 1130485979371716622)) (node (node (lf 127554490237064) (lf 891802890870915108) (lf 127554490237064) (lf 127554490237064)) (lf 1098995421161226388) (lf 3375425) (lf 792724804284579878))) (node (node (node (lf 13490004103) (lf 138004682096728) (lf 13490004103) (lf 13490004103)) (lf 1499191) (lf 7852597349) (lf 100067101294636)) (node (node (lf 7822122132367603810436) (lf 91269397528596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953575607) (lf 202317522141232) (lf 7822284265248361283614)) (node (node (lf 990895282651873420) (lf 2097208) (lf 990895282651873420) (lf 990895282651873420)) (lf 114912455614661) (lf 3260675) (lf 1130500273425743892)) (node (node (lf 103915728511141) (lf 9076689887159191650340) (lf 103915728511141) (lf 103915728511141)) (lf 48934106603545) (lf 3424597) (lf 1107976778201088038))))) (node (node (node (node (node (lf 1106053) (lf 891809493645049904) (lf 1106053) (lf 1106053)) (node (lf 6936768500368374268044) (lf 1099008062457282596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 53332287332377) (lf 3490145)) (node (node (lf 900803497552822404) (lf 1099005862830047336) (lf 900803497552822404) (lf 900803497552822404)) (lf 93696104730989123407855638) (lf 6778560549) (lf 139649520484396)) (node (node (lf 30238650343447) (lf 9932832788) (lf 30238650343447) (lf 30238650343447)) (lf 12819292319) (lf 16309182643) (lf 7822239236948668891180)) (node (node (lf 105014031999119) (lf 15839297604) (lf 105014031999119) (lf 105014031999119)) (lf 128106595147913) (lf 3547567) (lf 747682760361295894))) (node (node (node (lf 4630683653) (lf 138001863180344) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715651750) (lf 936856480538820676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 2056403) (lf 3375485)) (node (node (lf 94568470126730) (lf 127552476479496) (lf 94568470126730) (lf 94568470126730)) (lf 1564861) (lf 7047274535) (lf 139650057355316)) (node (node (lf 118208171532435) (lf 135249997512726) (lf 118208171532435) (lf 118208171532435)) (lf 140750441922736) (lf 17114783975) (lf 109964048269376)) (node (node (lf 1026919682631049348) (lf 1933400) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 663625) (lf 3359007) (lf 11007123492))) (node (node (node (lf 4764803079) (lf 138004548583492) (lf 4764803079) (lf 4764803079)) (lf 3691421747) (lf 15101321431) (lf 105563317338136)) (node (node (lf 1543675923) (lf 15838838796) (lf 1543675923) (lf 1543675923)) (lf 4362575925) (lf 15638257865) (lf 1736788)) (node (node (lf 31337759301641) (lf 96768029491236) (lf 31337759301641) (lf 31337759301641)) (lf 118210990497927) (lf 17181868264) (lf 85221546852364)) (node (node (lf 15637733541) (lf 747687704002871332) (lf 15637733541) (lf 15637733541)) (lf 64327403610133) (lf 3457325) (lf 2097403))) (node (node (node (lf 13356032135) (lf 1107994370387132486) (lf 13356032135) (lf 13356032135)) (lf 99517816152213) (lf 140752589668572) (lf 95668115193886)) (node (node (lf 117108525670547) (lf 1062963870664622092) (lf 117108525670547) (lf 117108525670547)) (lf 1564735) (lf 140203773452463) (lf 139648446742556)) (node (node (lf 1302683) (lf 11811881008) (lf 1302683) (lf 1302683)) (lf 57729259986953) (lf 9445881521099197104318) (lf 882790748645785614)) (node (node (lf 15772000427) (lf 1107975676205924388) (lf 15772000427) (lf 15772000427)) (lf 65426915254295) (lf 3195205) (lf 891803996086911014)))) (node (node (node (node (lf 1204359) (lf 96767425839152) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 882796792335859750) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 12691760790363645214744) (lf 3211625)) (node (node (lf 13624254603) (lf 138005085782132) (lf 13624254603) (lf 13624254603)) (lf 1107989974220161174) (lf 15638241445) (lf 109962840309806)) (node (node (lf 47832447049751) (lf 6125057704176870785044) (lf 47832447049751) (lf 47832447049751)) (lf 17114325151) (lf 16443662549) (lf 9371810775139363586092)) (node (node (lf 999903581552459926) (lf 13288276038) (lf 999903581552459926) (lf 999903581552459926)) (lf 128107132035209) (lf 3293449) (lf 882790749182656534))) (node (node (node (lf 11074084997) (lf 10402594872) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959233624260750) (lf 1044942872669519940) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9224371956932425629850) (lf 3473789)) (node (node (lf 9961448981879698046982) (lf 7674728314962298044424) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 2056381) (lf 7986798631) (lf 116560447045686)) (node (node (lf 118209782210711) (lf 7231862349700968775702) (lf 118209782210711) (lf 118209782210711)) (lf 11953940565910847266820) (lf 16577650871) (lf 139650862661696)) (node (node (lf 1324114368627269638) (lf 15839592552) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 1835217) (lf 3195173) (lf 13154607172))) (node (node (node (lf 2617434119) (lf 1130537660042870852) (lf 2617434119) (lf 2617434119)) (lf 12282388627) (lf 14967038111) (lf 117657945423896)) (node (node (lf 7748434236364146507923) (lf 7231862344203410636812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094074925) (lf 1908937) (lf 123159530176596)) (node (node (lf 48929945329673) (lf 11006574628) (lf 48929945329673) (lf 48929945329673)) (lf 1035945575462789254) (lf 3113076) (lf 85221547114508)) (node (node (lf 11879620745) (lf 9076545771971115532324) (lf 11879620745) (lf 11879620745)) (lf 117112149942421) (lf 3211577) (lf 891802896575283236))) (node (node (node (lf 9740205143286557491204) (lf 1044949473161969744) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 134702322458773) (lf 1892581) (lf 109961766567966)) (node (node (lf 99516071190661) (lf 135249460641806) (lf 99516071190661) (lf 99516071190661)) (lf 8523358271) (lf 139654017663150) (lf 7084324430306089467934)) (node (node (lf 1279055281468424212) (lf 13153894456) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 57730333745221) (lf 141304358772929) (lf 1044920335231418382)) (node (node (lf 1417261) (lf 9002893903664964468772) (lf 1417261) (lf 1417261)) (lf 1108007568553951430) (lf 3211591) (lf 137999850078246)))) (node (node (node (node (lf 872488965) (lf 138004548419632) (lf 872488965) (lf 872488965)) (node (lf 61026184060967) (lf 891820483057057848) (lf 61026184060967) (lf 61026184060967)) (lf 1810635) (lf 3408241)) (node (node (lf 1155085) (lf 82472499068936) (lf 1155085) (lf 1155085)) (lf 31339772813337) (lf 16443547845) (lf 123156980039726)) (node (node (lf 118207768879251) (lf 1062946279015186452) (lf 118207768879251) (lf 118207768879251)) (lf 1441187619047702576) (lf 16443416757) (lf 9371909854331165917228)) (node (node (lf 1315106069726666756) (lf 13959364688) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 1044949476249747592) (lf 3277077) (lf 85222218203158))) (node (node (node (lf 13221601413) (lf 138004682096696) (lf 13221601413) (lf 13221601413)) (node (lf 4362477615) (lf 8560226107782356140102) (lf 4362477615) (lf 4362477615)) (lf 123160135106716) (lf 3383707)) (node (node (lf 96217938911367) (lf 891787498916200456) (lf 96217938911367) (lf 96217938911367)) (lf 2056383) (lf 15638257863) (lf 1572928)) (node (node (lf 7896026205551489900690) (lf 9002749780780306956310) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 125357748953220) (lf 9372058511608756486326) (lf 10402988040)) (node (node (lf 15503581351) (lf 16510713974) (lf 15503581351) (lf 15503581351)) (lf 14430150867) (lf 3162407) (lf 15570526312))) (node (node (node (lf 10134560903) (lf 1130517868967493702) (lf 10134560903) (lf 10134560903)) (lf 31339638579237) (lf 1585320401457315920) (lf 95667980976156)) (node (node (lf 46731190542357) (lf 1062939681408450572) (lf 46731190542357) (lf 46731190542357)) (lf 499757) (lf 9224444023324234301610) (lf 7896026202248525037592)) (node (node (lf 84122707067016) (lf 135250937036836) (lf 84122707067016) (lf 84122707067016)) (lf 48933166964805) (lf 25502318652) (lf 140747891376140)) (node (node (lf 96768164659336) (lf 9076590807967389319204) (lf 96768164659336) (lf 96768164659336)) (lf 1098999269653364932) (lf 3473723) (lf 1071946881670430756))) (node (node (node (lf 1188989885655097348) (lf 127553751547992) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 1098977826827436180) (lf 1990887) (lf 139648580960286)) (node (node (lf 117110136348821) (lf 7305649321597894688782) (lf 117110136348821) (lf 117110136348821)) (lf 4228243487) (lf 7449944113) (lf 7084369466302363254814)) (node (node (lf 846763051944411276) (lf 15570108472) (lf 846763051944411276) (lf 846763051944411276)) (lf 48933703852041) (lf 3195139) (lf 738675560972320788)) (node (node (lf 11068316686594672508964) (lf 8560181053094384680996) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 1108007568553853078) (lf 3342663) (lf 1071947981182058534)))) (node (node (node (node (lf 1409392645) (lf 1107982275759226928) (lf 1409392645) (lf 1409392645)) (node (lf 131403519221927) (lf 108857557303352) (lf 131403519221927) (lf 131403519221927)) (lf 1827019) (lf 3342711)) (node (node (lf 95118293049483) (lf 107761266884616) (lf 95118293049483) (lf 95118293049483)) (lf 1405158271937314840) (lf 1892455) (lf 109963242962996)) (node (node (lf 100615582834823) (lf 114359276273686) (lf 100615582834823) (lf 100615582834823)) (lf 106115624304816) (lf 13798700558169410289718) (lf 105565196386356)) (node (node (lf 15369412773) (lf 134154378182736) (lf 15369412773) (lf 15369412773)) (lf 5436383245) (lf 3440925) (lf 138004548206614))) (node (node (node (lf 1105927) (lf 936856485035114564) (lf 1105927) (lf 1105927)) (lf 12953460911) (lf 6510338079) (lf 86871619387416)) (node (node (lf 95668115988618) (lf 1044909887320686600) (lf 95668115988618) (lf 95668115988618)) (lf 1400987) (lf 16577781959) (lf 1638472)) (node (node (lf 1253401) (lf 891795194289520662) (lf 1253401) (lf 1253401)) (lf 1468229558448218118) (lf 140753999134952) (lf 10403020812)) (node (node (lf 127005875364007) (lf 17181884534) (lf 127005875364007) (lf 127005875364007)) (lf 1089988771796639890) (lf 3309863) (lf 16509747227))) (node (node (node (lf 11208351879) (lf 1130531063107223622) (lf 11208351879) (lf 11208351879)) (lf 64325255864357) (lf 141302345490641) (lf 1277980)) (node (node (lf 86321931657363) (lf 7674638245168773726220) (lf 86321931657363) (lf 86321931657363)) (lf 12953559197) (lf 15906668716) (lf 7822194192156302082076)) (node (node (lf 10268868744) (lf 11140792358) (lf 10268868744) (lf 10268868744)) (lf 57729796874311) (lf 141304358887647) (lf 738675560569667598)) (node (node (lf 127555161342088) (lf 90165859516452) (lf 127555161342088) (lf 127555161342088)) (lf 1098999269653250196) (lf 3408193) (lf 1130500274633703462))) (node (node (node (lf 10268778629) (lf 134150821412952) (lf 10268778629) (lf 10268778629)) (lf 31339772698647) (lf 7047258181) (lf 105564659515436)) (node (node (lf 7822230220957885309074) (lf 96766955749396) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953575599) (lf 7986913395) (lf 116558836432926)) (node (node (lf 8117414155484147122316) (lf 108864805060676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 128106595147973) (lf 3293443) (lf 882790749048438804)) (node (node (lf 97318390243469) (lf 1153030367264423972) (lf 97318390243469) (lf 97318390243469)) (lf 53332287348809) (lf 3277145) (lf 1130538757541249062))))) (node (node (node (node (node (lf 1138821) (lf 1130512369932877872) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488486564) (lf 1108015261712039972) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 53332287234073) (lf 3514795)) (node (node (lf 1006739467) (lf 1108013062084804712) (lf 1006739467) (lf 1006739467)) (lf 135801968320663) (lf 15906709733) (lf 98967723868206)) (node (node (lf 47830836387863) (lf 127553281785876) (lf 47830836387863) (lf 47830836387863)) (lf 17114325175) (lf 9224480056519836713138) (lf 7379562415175108132908)) (node (node (lf 122606218043535) (lf 135253084520516) (lf 122606218043535) (lf 122606218043535)) (lf 128107132035269) (lf 3178761) (lf 792718756635082774))) (node (node (node (lf 4630814725) (lf 108862053597240) (lf 4630814725) (lf 4630814725)) (node (lf 8781442908838841073806) (lf 8560226106682844512324) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1728667) (lf 3391869)) (node (node (lf 774704907278172292) (lf 135249057988616) (lf 774704907278172292) (lf 774704907278172292)) (lf 1548467) (lf 7449927751) (lf 105565330604086)) (node (node (lf 118209782145171) (lf 17181098006) (lf 118209782145171) (lf 118209782145171)) (lf 140750441906352) (lf 17114783959) (lf 7822320312737077985344)) (node (node (lf 1368103) (lf 15972810840) (lf 1368103) (lf 1368103)) (lf 794705) (lf 3408159) (lf 16845684774))) (node (node (node (lf 1543626759) (lf 1071964473856475204) (lf 1543626759) (lf 1543626759)) (lf 12282405043) (lf 17114603743) (lf 109961363914776)) (node (node (lf 10134659219) (lf 135249326424076) (lf 10134659219) (lf 10134659219)) (lf 4362575917) (lf 1908967) (lf 1753174)) (node (node (lf 48929945346057) (lf 107763145932836) (lf 48929945346057) (lf 48929945346057)) (lf 127008023044231) (lf 2089211) (lf 882790748511567884)) (node (node (lf 11879637129) (lf 8560036937906308562980) (lf 11879637129) (lf 11879637129)) (lf 64327135043605) (lf 3457327) (lf 792723704772952100))) (node (node (node (lf 7305658333200028598407) (lf 1130538759688732742) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 134702322573461) (lf 140752589668560) (lf 98966650126366)) (node (node (lf 86321931657349) (lf 140753327194124) (lf 86321931657349) (lf 86321931657349)) (lf 4362592311) (lf 139654017663206) (lf 9371900838335818137628)) (node (node (lf 1269907) (lf 15839133744) (lf 1269907) (lf 1269907)) (lf 48933703852101) (lf 9408965512754617893054) (lf 891797947900542990)) (node (node (lf 11745452171) (lf 140748494667812) (lf 11745452171) (lf 11745452171)) (lf 65426780905495) (lf 3293509) (lf 1130512369261789222)))) (node (node (node (node (lf 1204363) (lf 138000521166896) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488437388) (lf 1062963873080541232) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 778323) (lf 3260777)) (node (node (lf 11476787339) (lf 1130537662861443182) (lf 11476787339) (lf 11476787339)) (lf 1107986125593821334) (lf 16443613413) (lf 1425454)) (node (node (lf 84023517546404981246148614) (lf 738671706507608084) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1581121) (lf 16443662517) (lf 9371846803936382615596)) (node (node (lf 999903581552459918) (lf 127556637229126) (lf 999903581552459918) (lf 999903581552459918)) (lf 1044949476249747652) (lf 3326217) (lf 891797948437413910))) (node (node (node (lf 13221568645) (lf 138004279394360) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 129755526135876) (lf 1450033) (lf 1450033)) (lf 15101305045) (lf 3506557)) (node (node (lf 1215988393071165446) (lf 882780299661443080) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 1564851) (lf 6912794663) (lf 123157516910646)) (node (node (lf 118209782145159) (lf 7305649325995941199894) (lf 118209782145159) (lf 118209782145159)) (lf 117111478853765) (lf 140204310421687) (lf 9371909865326282195008)) (node (node (lf 1324114369164140550) (lf 135255500439656) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 15034097864) (lf 3260709) (lf 13288824902))) (node (node (node (lf 4764917767) (lf 1130538759554515012) (lf 4764917767) (lf 4764917767)) (lf 16308953267) (lf 17114587295) (lf 139648178307096)) (node (node (lf 1220629) (lf 7305649320498383061004) (lf 1220629) (lf 1220629)) (lf 4094074909) (lf 16040960235) (lf 139652204838996)) (node (node (lf 48932092846101) (lf 127554355527716) (lf 48932092846101) (lf 48932092846101)) (lf 126458200121478) (lf 25502318652) (lf 1044920335097200652)) (node (node (lf 15637815461) (lf 1153012775078117412) (lf 15637815461) (lf 15637815461)) (lf 134705007206597) (lf 3277113) (lf 1130512369127571492))) (node (node (node (lf 1188989884648439812) (lf 1071971070926241872) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 846776247694688404) (lf 1925349) (lf 1294366)) (node (node (lf 117110136316053) (lf 6125057700878335901710) (lf 117110136316053) (lf 117110136316053)) (lf 4228309039) (lf 139654017630382) (lf 9371720695450234617886)) (node (node (lf 1279055281468424204) (lf 13288128568) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 48933166948361) (lf 17248821441) (lf 1071941932995690510)) (node (node (lf 24741897609229) (lf 9076680879959936892964) (lf 24741897609229) (lf 24741897609229)) (lf 999917328870719638) (lf 3227975) (lf 1044926383417786406)))) (node (node (node (node (lf 1409359877) (lf 1071953478740197424) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060943) (lf 936856480001851448) (lf 61026184060943) (lf 61026184060943)) (lf 2056413) (lf 3482023)) (node (node (lf 24740957888517) (lf 7305586267904576503816) (lf 24740957888517) (lf 24740957888517)) (lf 35737953558553) (lf 16443547813) (lf 139649654702126)) (node (node (lf 87421443301511) (lf 90170020102166) (lf 87421443301511) (lf 87421443301511)) (lf 1441187619047669808) (lf 1103514964915290292) (lf 98967723868206)) (node (node (lf 1315106070263537668) (lf 127557308317776) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 1044949476249731208) (lf 3277079) (lf 137998776336406))) (node (node (node (lf 11074183301) (lf 138005219033144) (lf 11074183301) (lf 11074183301)) (node (lf 4362477613) (lf 1044943972181147718) (lf 4362477613) (lf 4362477613)) (lf 1826911) (lf 3408255)) (node (node (lf 783713206178758790) (lf 8560181037701221892104) (lf 783713206178758790) (lf 783713206178758790)) (lf 1466539) (lf 16577847527) (lf 116561118134336)) (node (node (lf 7896026202252887867526) (lf 9076536757075279380502) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1026937276696404100) (lf 17249001717) (lf 16845438984)) (node (node (lf 12282290311) (lf 2097388) (lf 12282290311) (lf 12282290311)) (lf 14295916691) (lf 3211559) (lf 16846225512))) (node (node (node (lf 11208302727) (lf 108862053744710) (lf 11208302727) (lf 11208302727)) (lf 64325255864371) (lf 193520556818520) (lf 98966515908636)) (node (node (lf 46732801155093) (lf 8781388846397831544844) (lf 46732801155093) (lf 46732801155093)) (lf 499741) (lf 15906717924) (lf 139648178307096)) (node (node (lf 10268885140) (lf 17181212708) (lf 10268885140) (lf 10268885140)) (lf 57729259987013) (lf 1720444884563509310) (lf 698139315632504846)) (node (node (lf 127555161342116) (lf 1153018272636338212) (lf 127555161342116) (lf 127555161342116)) (lf 990909030104334484) (lf 3522875) (lf 1098968479434702884))) (node (node (node (lf 10268778631) (lf 16846258264) (lf 10268778631) (lf 10268778631)) (lf 9002857884217955877012) (lf 1990891) (lf 95669054717996)) (node (node (lf 117110136283269) (lf 738668410120208398) (lf 117110136283269) (lf 117110136283269)) (lf 8523341871) (lf 7449747505) (lf 9371765731446508404766)) (node (node (lf 990878240020267148) (lf 15972810808) (lf 990878240020267148) (lf 990878240020267148)) (lf 57729796874249) (lf 3219847) (lf 1130494775867523092)) (node (node (lf 11068316686594672508940) (lf 1062958374717014052) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 53332287348821) (lf 3457357) (lf 1130534359494672422)))) (node (node (node (node (lf 2483134469) (lf 1130538758212337712) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221903) (lf 114355115524152) (lf 131403519221903) (lf 131403519221903)) (lf 2056415) (lf 3449251)) (node (node (lf 95118293049477) (lf 108860778528776) (lf 95118293049477) (lf 95118293049477)) (lf 516157) (lf 7449944167) (lf 1474612)) (node (node (lf 118207768879239) (lf 10067050518) (lf 118207768879239) (lf 118207768879239)) (lf 1153027620231151792) (lf 17114783987) (lf 7379562420672666271798)) (node (node (lf 99517413499013) (lf 135253889826896) (lf 99517413499013) (lf 99517413499013)) (lf 182524299477004) (lf 3473693) (lf 1071941933532561430))) (node (node (node (lf 1006706695) (lf 107762542116932) (lf 1006706695) (lf 1006706695)) (lf 12953460909) (lf 8523604055) (lf 95667712540696)) (node (node (lf 95668115988614) (lf 1107960283043397640) (lf 95668115988614) (lf 95668115988614)) (lf 2056363) (lf 15503777959) (lf 116561655005256)) (node (node (lf 13745439023113) (lf 882787996242837526) (lf 13745439023113) (lf 13745439023113)) (lf 12027736550504451858438) (lf 17181884660) (lf 738675560435449868)) (node (node (lf 1035927981531652230) (lf 747687701855387684) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1744981) (lf 3326247) (lf 16510050422))) (node (node (node (lf 13355835527) (lf 138004548599878) (lf 13355835527) (lf 13355835527)) (lf 64325255864341) (lf 141302345474257) (lf 116558702215196)) (node (node (lf 99516071190675) (lf 7674728317161321299980) (lf 99516071190675) (lf 99516071190675)) (lf 12685058221) (lf 1957999) (lf 9371720694350722990108)) (node (node (lf 237595) (lf 135251071254566) (lf 237595) (lf 237595)) (lf 44535120453641) (lf 141304358887615) (lf 747682759824424974)) (node (node (lf 3154485291) (lf 1044925280483213348) (lf 3154485291) (lf 3154485291)) (lf 1761367) (lf 3506497) (lf 137999849816102))) (node (node (node (lf 110511187370117) (lf 138004548878440) (lf 110511187370117) (lf 110511187370117)) (lf 65424767508519) (lf 7047258149) (lf 109962706092076)) (node (node (lf 7822230218758660702340) (lf 9932570644) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953575583) (lf 16577896691) (lf 98967589650476)) (node (node (lf 1302559) (lf 114362363281476) (lf 1302559) (lf 1302559)) (lf 110514274869385) (lf 3350935) (lf 891797948303196180)) (node (node (lf 130304007577765) (lf 1044925280483475492) (lf 130304007577765) (lf 130304007577765)) (lf 53332287348761) (lf 3318163) (lf 138000520904752))))))
set_option maxRecDepth 524288 in
private def p17919 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d8a530c30314c1186e12980fe8b7f17642df45eb88260fb22dac5b50bd606bc19f827b07be04da2c9c61b0b2602ba5cec44b15750a76187829c950700945678a8317312b0e21d8ac2973701d4572cae509852c4e23e84a3162517e630186290bf12e6623e83c29613080458443d180ca2a2a1e6c3d107991cc61f18730972f123c26b4b95894a2d925c9c4a306792e465ac8219168d2e3e2518b3c971b0f8c19f4b8b894a2d225c4c08d08592e1e23d8b1c95f3133c57c4b8589a210b25c1c4cf09ad2e0625a835106952dfe03183eb0699043e026810e96fb12d45bdc05906952de617d828c8b2318842c845d18c6a17441514b6d87c62db25bbc48714fd2dd623b84ea96db12bc5b6827d16952dce015808496e312d41c2834a87bb14b414743db87b6104c1ee4b6180a22d825b7c52d07e52db65a0833e96d702c459685ee96d310cc0bb4b6788de13aa5b2c27d035d2d8e01a833496c312ac5a0807496ab01145aa807096bf084405d4ab1956202e2141c28316622d2c5a0cb410be52d76243803516b70df419a4b59894e0cf25abc12102b52bd628f84788c33188430c4075895a2bd2039c073000201d25aac58f0bb217d45784b53899e13aa5a8c4b109d52d3e2cd85a683d307a41614b4d8036189a5a5c4af035d2d2610981ac968f17cc5a081ac895712ac1f0833e968b0c34227818c968718442614b418bfe16f259fc20101452cf62c785d90bea0cf259dc4b70a6a11dc2784b3995b6182a59bc2150359189e24083c106590fd61bf862687e70fcc20d83f4966b019454b4b33876a0fc227fc4ff092a11e21e1c3c3065905061418140966312ac1f3833e8b1b01c4148c5ff0b190a3e14782af05212cbe0148b0a965b186c2c94613800a04ca2cbc1ad15ce01c20a0c4a5009a06ba087c0c5028209f40d7810f0b76184c2cb427980be0d2a13ac279054e09d2595c42f165311142314b27823611341f848ff81d610cc1ec4139827223fc0a689728273052c0a88904826b04e40068134964b0bac21e83c496472c8c48289730282247a591cb2311fe052447c4b23829e050c48c4b21818e03e226ec42f08c5136e26e846f09b52c7e31685c58c2e171258ec4a309852c6e24c81a4879b0f342164b1986060a2258bc0c702652c2624884dc8b872c242e14b15892229fa589c4c31623182c31085eb06792c3e06380fe961b03d41394b0b8112028a584c6290c6d2c0e0728b02960f15bc23344698176078c044820c88cf11a42088466960b18ec2ebc2a30bc6175a581c433063105ee0b1817a960311242314aff8112028257ec16902c6028257dc08901712be62ad84e695ef078c0084ae3808a2b8a57ac27f035d2bce10884ea95e312bc19e4aef80a20cfa576c24705852bae15582bd04092ba625d847895cf13b42c3462380de16b62d686230b112b96276860a95c70cf40378ae18bd618842c34adf801a003c05c45fb8c3e17ea313c02f066d140e23c85490a0610b22c0c6270b02180c22b4add85920c4a56dc6210bd52b6602a808495af088c2754ad585a2153a280c5490a012b4e27581e105851406280842c95a3096c23f8023032d2b3e23e836d09852b3606380fa8153113c1868564814b029400380a894af0c1452b43c5878a115a565c16105e204140c04ab385d22aca564c2d50aa52b1e22c83c5862a0c9e30286070bbd06360b2818c82db111c2a3856d06021592080c15f08ae0f140b640fd81fa00240804325864e0a94192457780720cca2bac0030aee15d2562c08d01452af60318abc95871164560c559157f18cc300423b847629b255ec3eb15192aee1858566879f11fc0ca43cb87960f3c2164a9d80022a7255cc5150a812ade123828a956b00e407f4ab385960c522e6caa30b992ac60078132955f188430545678a8e159a2e7c6130b9d2ab61be8a9e9557124419c4aa7954e130a554c7710ede10b2553caa30c192a9624c803b06692a8e31185ac95430e0454fc4b5069516ce01b826d01fd15fe2bf85b2812705a40494a9d88fa130c541832c8bfb184c2fe4a91833600422d2ca910b492a6e26f82289533133c2734a97897e0d2a54ac0c70261168621885a095270b8c0bc4a918c6a1802547c0f301ca00420bcc43302f12a3625e834e950f2a1c22c4a8b897e0d3a0dfc4bf037d165630985948bcb188c2f24a898c52170a543ca4f0c05179e2f385ff0b612a1626683968b3b172430f859c95071794311860c950305940b480b894ff133c26c4a7d847a0c7253dc5c90c3e18aa53cc1e1044929de23a847709cd29d6236846f09cd29ce2c1862e94e30b4c2a94a6f8c661892536c2db063929ae0f0820a94d3296c1894a678bba166e314859a94cb296c1884a6383320b7c1024a61848e297e0f082df058529760af816c94b7293c2ee4a5985c203a418c4a5782ca04640c644ef892a0cda276c6210b6902fe276847309dd02f605e800b017d178631d83110b0b16142f04a5580ee294e08e815a8b8f185c2e34a51818e00420c7c165031d18561da83d889f713ec2a98615149f18a43134a4d8bb6292e31a85a4949318e42d4c6070b5118ce31a8632948f0b6418e4a4585be081a521c315148318cc31a85da8b430b8c0bd45838b0616820bcc16301d605e218cc16302f10c5e18c829f062d28fe0b0843d05d6060251ec08302b9) (ReplayFast.packedGroup 6 0x245e2548043122708640378ae7035909e61c08278922300fc5ac8ae100d9243e02980891199243600f81f1032923de01288f584b6065a479c04d16c9234e469860c91e3091c181828c91df10441f848e9822a033246dc41b08c515fe01384850786096c2f4857f032d236628a83da8bcf0db424281950bce0cb2360c6c10c8e041c33648d7894a2356568847f154d234e551819691a301645b8461b804e0cb40cb83bf0c35233e2578051042a255a466c4af00a213b45af81ac91970c1414648c9809e2e32040c08111d10c7e17d831e9187012c5ac821716d52306123826e810302044a6464387a60ce22dcc2170d1d020604085b90396253a314c47309ad16e64a588c1009618a41a884a3067a2b6c3058081038e17fc32185b891832524040805715151b5628a83d48c9b0f5407f464387c21b1a30fc3070585185e53b85348bdf01345ca45bb89720d3a040c629099a02040eb45b989f227544e9853713ad02064a780810c520d442dc88ef11e201342528b9504fa16f42ea8ba906a211f4479837f11ee2e3447a45b9810218a44a185b90b76276423e84a500f60d442618aaf0c16279456d8af1151a276a2ddc4a5008e020c1a88b9504fa13b430585ef0206052456785bb051e27bc1f286d48bdf2eac4f545bb898611ec23e89ed0a6e27c22dcc08306a20dfc2dc89db13ba0a0c57889e515b6182c2ff89e30a6e279a2dcc04702062e5413e85bd0baa2bc44f98b99029227f43218537051d020604088e881872b6c57840818c520204494892b01860d444978af115b6182c4a88b8b126624c42ff89350a6e24e2061c07b06a20dfc546892c810318a40618081071d164e186844f031d02be23e84c28103030c0578629129e01ec041808106a2164c4ed89bf12a209ec09b800f167e27822c9c593161227222c9c07b010602041a889170b2627cc4a8827b026e003c59f8a008b2701ec04183510b2609ec2dc81368b272c242c945b981020d440078b3f0b2609fc4a48af115b6182c2ff8a07140a14dc5044593809206bc2de89f70baa2bc2061c62900f6020c1a8837f018626fc4ef89d9009211f42c980c7026e09ec5d4459393be129448740c3929e250c02480c313d611f430f8abd1405030e2528049128e11f45d58a830c3e09ec09b80c7157a244a057c62901060d444a588c30b72185c0618593015e0e744e04593919e23244668af108fa2b6c0bfc60b163902be057839d13d1030e1a880830b7201ec04085bb0186053c0bf88cf119223040638bb712a105fe043864d1386243402584a3067a2c5c2f7817f0b25193605789488c2f276c4df80af119516ee4f989c5015e23422dcc9f5138e02bc46940c38186233c464804b16c22bc430b88db15b6235c25b860b0bfe236446a857d899e13fa061c64d0afa012448b80af0186031c09b827b175206bc23d85bb13f2173c1e9861b053515f64e1804b07c2128c19e89cd15b6273c30585370bfe272a061c0870092245c0578911003a16e413d827f026e27ec061857d0c22130c23d89fd0a6e27e22dcc01d122e012404381af0b6e15d4061813302fe16e2057c049010e2bc44a885ef04f62cb409a817f015d230e314894b06fe230a5dcc5e50c1a2b3a5dbc27b026d2ed623d84c2890312041964bb382120cfa2bcc57901612e6e0178b8789160cd248bc4a5095e27d2314cb91122e18a249bc27d12a1243e4ec890f13be2a0c4ee491797222e1c4a54579965a15e2314c629122e2524398894c925b24cc495892d126e24a423e80490c3d2e6649789f513b6270c4fc804704fa11ec5d444ef87a613ba5c8c05906911f3e3e687cf08592e2e13e827f126d230e4a3839d118516e602480af165a16e40d78b4b094a27d25a3c04917152d0625281ac92a32bc44a2cb41169518a64a5862900aa0d245c381d303962512314c95100aa0d24314494591d225244a189450b2b012c2ca4957968e2bc24a9c491066925464a8894d11d2253c4a4804b09460cf456d860b0bfe255c4a986c107c214dc4aa495180aa0d3425c894f09e625425c3c94d06b625225b6c449031d2d262b7832493ff15a42334635886205da314c62913e60d744ff459595e212bc1098b4680071654001462986e60d6c4fa4621896a0d322cbc0430b2d187e2528b9a8c2f129c5c8460780a22db2302c2d503ed17fe1b08b868bef00fc5c545f380862d22141c0510505060e0b0818282df057c0b7417182be05c20c0c1610301178e1b68b988b47178c2d145d98c0e18122c7c5d90b1d15f62ff857c8bab17fc2f945d38c2e17da2e4c61f0b9115ee314857a8b9718d42e545738c4215ca151c5d5054515ee2e982a2800715ec00145798af2000a2b9c573000515f62be800296d3058c5b44b5980962d62580c43116012d2e0288b4a95e30144578423b85fa08ea2d0c1630b4103360b380cc8a0f152428345618a8e15822b1c5470ac515962a3856482eb058c0ba417782c605da0bec16302f913562a584d4831705940c5418982ca06225d8c2d70aa12dfe25e8b7e8153151c05441bf80ca06fa5d7c2b705620a2a5d6c11100212a0e1b68a82975711f45d4c4a515ca06ba107c2670585082610482a9041d0d2e1bf834a974f01641a74ba5810e02c25ccc02517312e8e02c8ba189720d2a557c4a115ca05022dac4a30b6a2abc58e4b9f8922)) (q (ReplayFast.packedGroup 6 0xf43dc873f10da01bc2c48aa30372216c40287cf079e1f320dcc73f0f7213a44368c17152201a40ec81b900c200f439f87b909d221b4037858715b6162455188110fa61d3c3b68799121a276c4618b311086120c44088870afa2212436caeb18761e4c42d837110722c5460f479386ca0d8c43a475d8eba2d643ea476f987620144088817093e2b8a274ca9100d2019427481d88e870dec4a945f7895224c40d682190ec513a61598a9100be0af40328223007a1ee427487e9104217dc40b88010fb61d8c408874306e2244a2fbc7930bee1dbc27a876c8bef20742c384ed10d217dc496888090d31fbc27a87f490430dec55247e9899e12e4275479386a22a94612876990860dbc43a44e9952213a43b4886910da0dd443a476980be018c032803d0ed21d3c3cc876d0fde30d45734769807a0194031805f09f202b63b487930e961fa440e8015010e084c056481d937e1cf2274c2b31522017c15e80650446018c3dc87db0ec620443a18787101200541bb8917137e205c2c384cf097213b40a0881d09d2156c4104a87950e154a624c7e904261da2614cc290fb5311e25d821d16a5311625b84ea9887084427681ac95cf00544df8087015b02b42c346238426051413e89e315ce06a22b9c16702d20194008410b890a009c3118194815b164427681a9015a042c2b94c418886060a61fc80910de24c43f44c3d949a0c4a61dc81106ca20123cacc070d1d036e20081070f29000e00180da98730d8c3034c37828e0f8c4f34c0d892200bc1c483348f5b30343d647cf8856108420c84270e9207c43e74c358eda084c3f74b51899e2d422d6c5ad13990aae15e82ab16ee07141024c33895e2b8a618c4cd153d30be0378ae7126130a63a087f50fca230c3af4a9185560af4614820502ce05a45484747802a006c3a34c2d985a08d4119867c985b19dc11b868a9857129c5714c2989b61ee239fc019002a1cfa5f9c03717e5309e613835906de215a613c83906c620fa612c37906e220fa434c37906ee21a2611c4f5108d308660b8c1e90f313d443c476b807e1daa60fc4f510c130761488611015d306e27a87a8952f2a5c0ec4c19802a305e2518ae29187021c4614c1580722c82609c4cf15d130460228c0f82a201c2600c51f1802141a2d6c5ad00d530363d783570f6903063b380c10fc9302e605885306ea215a605c35f06c621a2428c53b10a130260b48165018308840604c07980e085c10987f4980f10ac2108419084e1d7c10a8aa8980b2b9c0374c0385d60c4a600c53b0ac52ffe3a884f50e852ff604d816e97f7124424783d497f329a42a94bf7889a14b409683f091b310cc0488089085a0ab40bd40f781ee23625fac125025600425f9c26d17cd2fc6182844d025a0632397c43908761cba5f7c44d0236062a5f6c44d02360632211c423083a0fc25f5c1830b4b169422b43c987660fec1e44be988ee145a5f3c49703492f960d981d485630c2c115c5270896158a113c22b0562089a5f1c0eb16d12f2e1708bca97c329445644bdf83620a3a5e8c53317a12f7607583d6975f06c45d7822497b7047c0ad4565888e15a4185856497b310c452c4a7d85fa29f25ebc2fd05ba2f562b7832097a710c42b6c56d17992ede5db862a97a304841464bcf85f2110c2ac4bcd888e11925e5c0e902e92a9e0678aa682e30b4c0b8850b0b461556318855493a7077c4e94bc985b20c8254dc0ab15352f1e2e885c103e92f1616c89e8978710bc4fb4bc185ba0c825dfc1df046607da5dec4470ad2119259bc50b166d2eee24b8540976f17ec1e44bab85da155a5ccc2d1172b142c2a844fb89c213ea5c6c199049209ba5c5c19904dd2dd6270855896d7091c1394b658a32040c1474b5f86222d0e52d8552967f10c42d083190062027406e8010966f0b444fec9fd0aa12cb624a8334876f10c418c40cd876e0332584c07702b52b8616b8552955f0ed41f74aa78a1209ca545c0ef04e529ee2b78a778756119a528c62f0bb2114a191c3010ad60c8a504c0631529185e25b8616940f0bec18e4a058892295a501cb1f03e928060698a5c93fb29ec13149fb81ea0c624fcca6f0aa1146e28d855693eb15bc4fa49f7888a11920b8c2cd013603640b849f5885e11924f9c4bd16f527c60818519051927be0d8822293db10c40bd49eb80c60d224f4c2fb0641279e0218363095e01c4570833e921b121448649e582a62c5a4f1c03f00d527860a588f70b5a01ca4efc05b14a1277625781ac93b7188c48645c7852201ca151c47f003216242c38aa309da0f3c0cb8b41059a077c15142ef8032188c4e342a3894a010c5a081af048a086e177821b0b8e0a8a240c05f17410f1e1e3848093b3129426149d7894a2b3a4eac087035215d6056810b0ae9274e2e885c103ed273e23a8b7486370c6c16149cd84b6064a4a7c499129d0986241826100d6272e2d681968c37121430d49c9806a0cca4e3c47f1219271624c803b0671270e00a8ae29383006c03849bf802a255e01f806e929f00ec19b494d85222d0a4a4c37b16c5251e24283c2928712140ca81ed161524e6245838716c513be01c84ee926b120c486493389162d6a498c4a9166d24be0328aac925b12a42f9492b84ba24aa13cc4b504f1244e2548015122524ae24181968b9b091c146429b8b9a0a6a494c4a90359) (ReplayFast.packedGroup 6 0x31c0a98136807b09f45d4401380261cd4058803d15fa2a4201ec07b0f720af421082b3084e042c548805900ae014c02a822307de00f406d8169102220143c3880d015a1cc20b4c10b15220acc02b82bd00a6088c06d803d00b21084213805507de1ee40b28c35015a05a403b86c082d31e141098758815b1eb460680ad06ba0dcc42b40db80b21084213805507de059434686930cca01dc06d863e807b042c54887b9037205a41598057057a014c1118059100a1f6c2f1803c82d32a4402982b300ae0af4111879482172bf4058c00500522a42056cc491011029e257805109da2bcc0d64067804e12140ca403d900a014440b816500a601543b185f70f0e08642de86f10baa01dc1a081070da5004e3dc8013007a029c0338c270182302a053c7a90026019c3dc82bd056615cc0538a9100be088c1558794814f1ee4009857300d2058c0b480a70406075201ec7a900261ee403382bd02ce0acc0b480ad09d202c42b9838104f2088c3f48011007a018c57e82b3057a088c60382b900de16242c384ed0b22042c2fb87410ebe1e1425382890e31042e21584210832109c3a887f5155227543cf40ad815a02c614187ae815b004c0b48167002202b403387b916ba004c2b987a9057a058c1598169007a017c11182ab0162042a155c4b516a5042e08584f7107a30fc00d8c048217058c0b487d5108e12ec08540ad815a1ea41418a91007a1ee403384870e920054037858709da0aac02e87e512622e0c43042ab857a0acc3b382ab10c208a42dc40ad80261ea41418a91015a00f43dc8067090e15cc031805f16b61d1c25587410e761ce43118744895712ac1ce87e0895715d4255839d0f1915d61ce88228957188c1ce8764815b00f4429857300c6017c05642838f52004c03387b9008a0a0c00a84e90aea1d2c3a6874502a201cc2c38adb09561d4c25984f70ea22be43aa4575850600643d287b90026058c0b480b089d3006400d816302d203043a380b10f950a0e0098afd15221ee403382830556016c02e84870962133c23c804500de161c56d84ed09d6139c10889dd0f0a2cc428f87fa855712c426782bd05660aac56b44a7810e15d2141c04500de161c56d84ed0f52019c14184e915c611ac253875113b607143ae42839522017414145e3894e12bc3fa44e9867630a460389dc850730cc57184a70fe906e624384cf096211e4273842105660ae42138c0081830e1c4a94013800a2a440198031006a004c06081b909d20a0c2f180450e7a1cfc0a5874f00e216342c38adb0eb91d3e42389110ec91cfe0028a910062004c61587828e7b30ac419458d83b2052c2c685b08bc720e43bf87cd04c2209a274c005152200d461341b980ce1ee42438b828183019c0028a910066030401a8013037213a40a680730b12179455185e31046251c3e445e3800a2a4401a80330026178c3e583c70fae14ec3ec45e383b224ac428884a89d320fc3e8882d04c312144f041d9890a23da0dcc005152200c43b940c1800a2e04033c0690f72019c0608351173e06e41b2837110722bf40028033152d06e606080670f720d445cf876881831ed403480c10372004c2b981dc8373030403381d90e9e06e42f1874f0f7215cc6048035006200cc3b2877d0f9600fc41f806f029a16241308aa30e7e212a0dcc067018207640dc8573006a308c40041b980ce03040dc81d90e9e1ee4274875710de13d440444e990021f8427480430e7a01ba3abc49112911cf64008c070e791d3e0028afc8bc71ee415e82b30fd22a0411141d98bc6019c0348afd0066076239ec58709da2d0443444e9815613d427445e380ce03042b98033006201943dc85e30ef21dd427a878318121d5c01f810b0be707b426d45e3818215cc03380330be616242f28aa3078e178c39e87b90fa221f439fc3cf091e07b453f473d90f220322f9c06500de01cc01f814d0ed6302460d84e98856108420c842715022aa20dcc4f90f51030603381b90182004c57e40c195fa13a4019800503da030455183cf0f490306060858900dd03060b48165008a010c01f80c089d3058c0524283800a2a020dcc06703720a0c61044bb83da029a141c7b90026006427a816302d202c43ea41b980ce1ee40b181690ede004c00c87c70163080c05340679522019c02e80b1037221a43ed41b99522019c02e80b10f7213a40dc8283097600545ff44bb894a2a4401e806f0b0e13b45a084bb042a2b8c40244bb894a2b8c4304283952200f4408874f0fde220400a8c2e816313a43dc80b1037321b43c985f310b502c603387b9099e2a4402d805d09d200f405881b90e921f943c7801500de161c2768b4102820844622886483732a4401e84e900ce017402d87b9099e02c460c873c8163216c3a787ef0f320054257828300de221c2c38c431889019e2748a91007a1ee40dc806710b620143b38749010e17cc4df858709da16445a387e50162084410b886109762d4a2f9c35106e22a9441c4067952200f403383650946270c25183650e722cf440e4067952200f4408874f0eda00543c9806f0b0e13b4033879900c21fbc2bec4af0be5019e3dc88110eda1d3c548879311862204267803d002a01bc2c38adb0372124c274806902062cc4033888709762ba42be82110a3e13c22bec793007a005403785870b222e920dcc4e91522))) (q (q (ReplayFast.packedGroup 6 0xd401c827695af176422c4a5b94b60c5a428c2cb10a21f4a56aca4f15912b2e33182310cc92afe21e82eb17d52aa620286be8ebf002c3af4a678956299c43245c3977e170c39d4aa78e762a6e5378552952f2fa426b4a91823a06ec14747e181d605f239ac4330e69163600d858c826310cc0bd40b7816e04c20cdc19b0fc12a0604f80e702e925461a8895090d3001c4344325800e001405c40b7801e003405b425984b20c9253ec48f0a2d17862f082f294f3145454547b5823e014c0ad451b88660b8c04f851a8aab0c0c3da41ef859a07bc12e82550aa9098e162826294db0b2c2a94503897a140a534c0d7079115ee0ef82cd0af5293614a82628f930c0c0d882f9088610ac3e4828a94930814267849309ad291e2938b32850b0a54142432385b608fc191459d8b3a1cc2500c53316651f6617c87d8849f093c14547e5847206c418187e493f708e40d8830314f127c61c1808493df0f5c1ec85110669279611c81e1037206c457f819b00520752050c00f0141270e52e8bb1019e270a4b5c2d10aa5036606c8a7317311d4e16b8752907f0a6441f87308ea718dc31d896b0ea5278601480a093bb0bfc18e49d5847e0bfc536428d849a0a322ebc1d70bae077212cc0a9043e164a0f9c25903e5273626681dc9387142430a496b85ae25aa4dfc24d0855175e0168be68aab175c2aa47b5949618cc3dc82b70f6925ae2cd8a4f14ba097c5d8450d8a2214343ab49498a22151206cc2cf01b229724a3c5dd125b0b9c189491385ae23de52785528f6b0be43da475185e21d42259c4b30a69236602980ba8eaf138c3ab41f7858e07da465c00501f500de139803704e108a6114822500ba2bea461c00b000a028a443c44305f20602140c2f90501221617c8c4091032a5418c47d9862629343ec487d85b229f243cc48d091209d20d1c0f1034609d243ac061044d153e58f854e90df014c57d44d9892613620f4c2470a26143c0de41298a9607a2091c12902460042436c69303a921a600280ba90cb0b1c18a47db860a1f6a07ac515086603d23dcc44305f2292c31987b890c309bc24b827281eb03d430a485b820614644214857805603ea2cfc59f03ed04c602d8130832b15ac0ca4853860215ac5e4485194b60c52425c57112d5211e17f818e9087091c5bc483f94ce0c4a3b5c1e10ed520f616480d514b920360c8880c907307f4137419f85be067c3f0483385fe0c823e4c51902061f2220ec41d013a024a290c2d714b9141e284827087730ee4290850f0a0d1f1e17c84430f8e2f3a3f2c2f90fc920b61958a24904f063402d818e90470b7c078809f02e9207610a89b8902f0154098481180520212406c0cf04dd20261de842c8b97110417c82f3021a1f1a132c265058516662e58598900b0b7c0cf80f104dd2006123852905151fee26681da8fcb07841118a790156137c3f28c408feb0bf411f8a468fdf0d4426147e594922f3a0cac52903291f8604f82048fb714b4096828c8fb3110c56547d1848e1ea453085490fa11f5e173829706251f5612480c704dd1f4e16585508fa3091c53083030a9606f23e7c11b02ad1f3628a80ef04e91f2e08f834507e51f2621387c7949206023dcc42713e206023d2c2ed0f491ed65e78a9b18811ebe53987188f5b03a45c541e58a96079416147a985be068428982708f4b1894318879f85021d4a3ccc11717591e560ef81f48f270ed447f416782ce092452f478d85ae1e3452e4531899214c23bec0b50ef91e3e0cf80ed04e91e365398bb08b3f17142cf4787831e02243b1478581c603c4008478388da2d9a3bfc2b7055209c23bec0b300211de626685448a0f092c283477583620a2a3b9c4cd0a811dbe2668ab88edb149c5ce476b8472081a3b4c24900211d9e24784870a8114c628985408a5f14c42974765863205ec01880a28e9f05ec18c8031161509de3a782768ec706340c7805b017511a6234876300be0e523b1c05308d11d7e00781368ebb0e5c5d3838e8eb3113c18685668eaf139423c452f8a5e11e2292c4330a491d561738a688ea71614189464385c2190a3a8c10d088206021edc0ef07b506f623c8523037a0a2a3a7c2b7041914ae132820c8a47148c29584788e9b091c465474b85c20c62311c0430c451d260b188d88e8f0b2c5fc47458086303a3a0c3631821179e01385e68e7f0d5c58944e98a2a13a239ec49506611cee17b8b748e730c1c5e84735876a2f72398c2cf14010f0e01189cc804b00941e144ab85a62ff2213c44309550bce17984268e330b5c0b746d380a22772360c36f16990f1e01283c68d2701544f24643886627ea30dc2ff16d917de5328ad48bc70b740bc4033892600ca058c495016116461c58b9a8aeb00ec58d457385fe2fb22b1caa5173e0812292c31902f60224547451b81e605f2274c247161912ee22186250c62292c319858503062f3c10b8ab289570be42ab44a785ae166c5278a5d154e2ec2215c1b11631109e21f851a8843111c18385628503110c525863303020a042ab44198876115a1c0c2e3167d0d06182824702320af6294828c856710e422b4003810e007400142ab8882041c0c0428388ae080e55f855683730c0c4f74195889e0c342b141698a4a2bd2019c03304060692085c0431681036e2f28aa30c3502c601c8642815b0e2c5be407b80aa) (ReplayFast.packedGroup 6 0x2bc02681c303a206ac42a83510282067442c894f10521f9c3c8886707ca043c3c083d30a8106ae016804d06a2107c21283f1172100b6016804d06a206ac5bf80af039a07442a585490a82125c23c84b9042a0db410542159056200a016c1ab015e07343f584b9005a082e40784f510f500b615f81cd03561fac25c804d06a200b424c83f516fe02bc0e882ad06e60b046068b6304160852160c80b09ea21c210acab9034906ae02680af02821ec40cec36106ba21aa0a0c14106ae0d84420414190b20db441d40af83a21eda026c1d1015e0504026885c828302bc0e8881909da070c3f881cd10262b6c2a380510da62d2c5778931042209ec20683df1676220a026c1d1038607340578813103213b441787f1009a1e6c2a584290582107c20b8141110612a410a81ab033a09fc2818888833b124c43f4141957a1c8a026c54b0a8e0134479827d126212740d48743110502be40c84ed039a070c2a582b50a8e0aec27f80af051206742528b470282152420f8547084a1e2c3ad8053078e1e8c278879107de014429a8931096e1e82278c54b08520b0420f84170a06124c3ce43c78f2e107c212851904fe2d841f881ab0f2208542dd87a0828301344798141035a24c441a8837042220920cec1c30f4d02be0e181cd103213fc057860d0bca0f1c24e84a503390f1e0e181cd103213fc27685490a8e13c41e381af04f610342f784bd07d614d22f7cadb09da24c40d7827b035a08442a485470bde14d425b8af110c517be2a5854707be0cfc3b0440d8f56206427680750f810f1e27881c310322b6c1e3833d0fcd0f1e0e187df039a206427f80af0c1e17f430685e5005a0ad415d85ef0516067423683c70eee19343f1837f07ea0efc4f583df0fda053c206464d95061fb21e3c05500f6054c1a18084833b070c016854b0a92105c21287eb08f21f8c24b819d0ff20f1c3bb8153018e19322f7c54b08520b0420f84170a06124c3f944f189e22af42f74761904a218a2f7c1c30bdd13c60e184f10bdf1ec402887a689e3070c27885ef0f4d1c8e0e8854b0a9212e45dd84788bdf1eac13f87c089e30aec15a81c30516073440c84ff09da152c15f85470bde088c3448723168e085427887708e47152c2a38761042e13c43fb45ef8386206427685ef03561e9a2f7c1c3039a206427f854b0a8e08442f787fd042a2244278c4b909e117be0e187a70386073440c84ff042a084415d82b50516015430c85ef0106152c2a4854701761d7c1ef83430a3a11e427884fd092e223a2f7c1c305760ad4145872289ff13b415a82bb0fba1ffc25285ef0f1213fc30685e510620a2c40f827f00ea2d2c403880f0ef6200c1bf87228ef700040168a83153a189c3bd83bf103609b40a98b0e90632b6c2a584290582107c20b8af1100e140c2498814903307340e181d10c1620c440987dd0ffe13fe427881f101e12945da881b0a96275c40184ff102a12dc606881909e6202a427c4a5098611f440a88030fd63034407880b16c213cc40384b9103120c60e881c30c1602bc3db4825896e13c23f5c54b0a92126423c4743842213c2057c02d0a9615243f580af093211e425c84f509f2222c3a18870815f152c2a4882508f2127425c80af105713d442448258926125c41284a50fe520965da888c8fd720c43f588251056213c41d89d710b1213e5d8854b0a8e139c25b884f16c22102412c8291762209242ac4a3094a1f9a415c7e717621f8a3f5c54b0a92126423c84b710561fcc60684f90fd520ae5e4882b09f221cc5b0885f181a2152439c9b5181a21ca415c4f910552f2627c886a906320c443bc4f510c520c627a888b1762212460684f910e120ae4188c0d105521ae43b8c0d10d5075e01681d69727012c5c94bbf874e2a1a5d8c47d06ae2c725d6c2dd02e92b0e2708ac2958f0bac21e8ac697530b545434ba78bba177c5d2c59b149e1764080c10117612e7622482ff03192e6e16f8a5f03ca13aa5c2c01500dd2e0600c806e96fb14e44bd4aef895e2bba5bcc3f705652b5e56b8baa96eb111455748cb88361182101c43b040517e600688ca88ab0b6457f8320879310e41e485f908a917de16282370bed2d9e08282f10b4909de16f819904ed2d765fd84d70a962e125a7c521169e06025adc731169e0aaa5acc23710c92a2e1238a8a969b0c242278593031a04443be4b41859608dc5a18864960b077c582873a967f2e642858bb68e8300643a044e985c213a259ec051167916d602885b49287009c4a144bb85d212ea560c43b1582115a598c2b5085922be457836911792c6e16a855091cb037c4724b13892a0ce2586c43b087a19d256ec2eb05552aa61758adc8c9712fc23c44d58c962aa20f5c1eb09a900d601a833295af2b5c31c42038406116257fc2af054a09c257ec00f0012028a047c08f058528961b88a2495532aa432347858f0a0c620b7c2c902dd192e20384030c9523a6022873e91cb0eec474433783e22392198caa5066215dc24a82748077122c19b4035807600d231ec63d080a19c2141c43b0505202612482bb049620223b4c2e10ed21e141394af98596300a57ac0ef147923a612488e895e70bac18a4aeb8eb20c345bf818c946728cc51c836511712b9e4d184a313192b8e24883308b4b10f42d281808c3f151c123861e807b013401e403585be)) (q (ReplayFast.packedGroup 6 0x31c2da406f805e02144bc89a9094a181c46a806e807b00bc02984a508fe0dfc042897913520dcc46a803d00df24240a98924809301bc4c8810b114e01244c380ad135e0cec08588a700de26440248987015a084a024c0490652267a024c04911da042c453806f132213dc4dc8481070a15fa194c04911da042c453806f132209e4109c809135e069e27a89b88093042c453806f13220164024899f09f22dc44d740498216229c25888c70092084c055832900de264402c822f034e0e0c40488111372089c498868d0b6e2a8c03381ed014a0cac3488735172112c6024810b114e01bc4c8890d0b5613b41ce8931133e20244dc44af86f60cee27c899e83ab0dd44d4410b80d208bc0c881a703a901ee1b789a880df01ec03788a7014f0d8c4d4406f80f601bc4c38355135101be2c8806e80f7042c45380a7133e01ec4c38215981a26d203dc10b114e0cec422807b12f105fe10889b516a226e2085c06f095e014446789b90f3a12c42c384ed035a26d41088b52818717cc4da406f935e042c03789c7018616aa085c10b135d01be4d7806f02170d844d4406f918e12bc028817f114e006403784ed0afa042c4768211011202ec02d8925042a2cf4038406f8032161c037417f88fe05fc2cac4ed121e2d1c47640a7814e15fe27c89ae814f165447680a7118e00a448785ab1286261c1c58b9f1369029e46780a7137106be4dd853b1379029e27c89af096226d44de84cf0a76029c4dd85ab126901ee03d89090afe26a203dc4af00a2036c2db85ed035e01ec57748459322249449b8978908311f40e681c712f225544af803d0afe275c492883f9212036c306483b829a051c48487bb1249132e2658948801300240028136906f0b5411b8a5b0aa520ae225882a906b169c419ca4f14d91d863b088dc90630b64419482f80862e12415c12114011e5611987948fe711343f9482986ba2e4a210c569084120261c18ba2837b0c0c0de41e9860607a201acae300691e16170878485730ae4404479585aa1e5200fc01f13b520962278aea84570c042b5822a864f0c9c22b481f86160b0a403c2c9100d206e4428217179d098e149824504c51f9e16483150fce214240cc569045520561758b408fcf14242ee87e704e9204e138829d04dd203e202845683ef18b431885c50b0a07dc1508310873f0cac1cf48078526201a405c42f1779201e48989468b8f15a42e3480382420f72400c2cf107d1ffe2258a468537096c568814f05351fee04187fa850b091414247fd987a06021edc3db154a1f323fcc30916d91fde06383188fbf0c243ef47dd8ad21f723f8c2dd086227b43f883188fe70eec09283f08fe32e743dd861a8fdb0b2c5a183148b0310ec2c08b988fd7166c52789c28fcf033c2cd85208fc70f6460a83d48fbf11245b689df03190a0e17682828fbb10c45e64619925613f42d586190a3901fe03f807900211f66296812107e510a602e84288f77022401889de8f6f063c152817a8a0311cc123847508da06f2210c52908410f2e28083cb0a2d1c66294854280071484001871889a31344046839a8f630d7c03947af894a010c23f80190f5e06bc3d88071052a234c4ec47b188fe25323d7c4a508fe2b92100c20116150a8e02182a30f39158622585270ac10d2e02c834a8eb710ec3ad47ab805e0cca06dc0c702a600ac06d47a7852624b23d1c9f307dd1e8614b87d88f3b010c5c044a189422a0a2ffcb390bfd1e6e015805502a602123cbc2b7055209ba309c0090c251e461f3898c878b0bb421d83c486270b1414c83128f1b14b45ef478b957e2c9410b8ac08f13111c2b04781847e27723bdc43b0e750bde17b8ac28433257c4dc821911d91dde17b8b048ee30b74503476183e2283a3adc5810aa51d0e1d980d7167d1cde54d8bce8e470e7446246d385d62d62326c4d70ed5192e4c5899507c624721e2c2cb0789189e1658ac68c1f0b2c21c8bbe8bdf0c042b58bc08ba70ffc08385a4864f0c9c18945c7861a08aa08cc305023217321edc51507b5152e1868bec873f154c31685d3073d0af61238307057915261ac88a48a070b445328b9889ff0b2c3eb44f185ee2b02273c603149e2e62263c307100112de2b8853e892f10ec5d544938382247a246c43108c910a611080ba884b104418c42bb85761482206c24705be2e2a1fac23515650f1e481814f12e10b0612384a6857f13341c742bb94e62b8214ec509019e1e32144c7af15c1082e01f837700dd0106020820a842b13b456d8bb3035d082e00c814500e107060e0891b07ca26420e0c3e307c224920d5c37f172105065dc862680f709ec1ef807a809b011400b814b00e100b6016804d0282124c0e08815009a050424984bf0a96151c0d584f509ce222a016c02d0f6105062a585490c9500b60168737028206ae02681c50f6d050602681c10a9615240a0849915d2152c0d584f509ae222a0d5c54b09ae20520a0c0450e7e0502019c26d006505060a0884d092e01340e088030a92211427a8c13109105061b284a3008a05020cec29d048105065888bb4809b01343dd854b03fe1362087c371138102be2e385bc809b00b40ee84c7005a0774246854b0a9211e2016c1c3039a01341a880af005a043c4f982bb056a0a242a4841f0a8e10941f78535096e050443b880682830d84105410f805a) (q (ReplayFast.packedGroup 6 0x20744b4403d802a257c0218007130e006c00f858d121200f42c4858715462b6c033892b03da01044cf804504f2084a022c9bb091207b42768015008a29fc4da404592be26e410c89288083001c4c3801512be01244b4801b073a231c4da803116ee08044dc891711d900f600a895f000e261c00f801b0339007e003807b130d005600389870396229c03d80151212001c4c381c512aa12140e588a712f207244b4803d1322011400f88c700821624551804c8083001c4c3801b12ae0104085404d800e261c0e289550186019a01ec007130e072c453801b12f207144aa803d0b122a8c49581ae807b00544848007130e072c453801b12f207144aa8957008223b449282790f76267c1ce88c6802b001c4c381cb114e006c4bc81c512aa052c0ec85b10522278c4768015132209e44cf836b04c100561ac804c800f00544538007135e00f40e5895e807b001c4d78015114e00660e981d112d201244aa4007800e255400a88a700d60e244cf8019132201c43058adb105223b401e895f038e02ea038c00712aa11fc03583510032012e58e8990800f001c0c2806b06a200644c884a31352012c49285ff1191012e00a88a70096070c4af404b802a229c0358007018e054c02589bb08f601541a880190b6a2642025c3d30b65006600a88a7015a0dfc0254015814e26bc0c98925002a26440318aac802b001c05389af003225544bc87bf0072064c49281c512be031c4d481510f820d8c03888ed00b61eec4ef88c70122005403989e70b0e0f7c2768b4b04f604ec0c383cd138901c600c8955014e26bc0e2895f13520d8c4bc815100e202bc2be4193814e26bc4d4801912aa25e40c98991187207144af4193800e029c4d780391265006600380a7135e26a401c8933132202c44dd8979090600643a0825d139503060a88978814f0304053895e818301ac1a8897903261ebc4b489550182069c46381fd0aea271432180a48183129403583510182001a0d3c01506a206763a289a88327029c11784c100d20772085c9250f7623b2053c0a7021625e20c2c0b11375042e4d48991094601ac1a8800702a201cc060c291016218445da89ba814f01ac1bd899f014e005a05dc4f912d1029e035837b133e13e44b4808f988e26d2037c1c312a901ae260804b800e13bc2a0401789e626e2003c97900d6264400389af1352012c4538379002e25a4484806f12aa1ebc46a829b12be127c13d89b9043a06fa037c007135e01ac4c8801712d226d40ff8821133e13cc58a89b880d724244d4804b114e001c4d78379008a25e45c7804c809726a4025895500d6005c4b48007135e24240e3895f11ae25e2036cb3512bd01ae00389af06e608544cf404b802e07344b4403f81760614047402395e2257a00bc007135e005c4aa84f5137212640534017802e23b40038023136a229c024895f135e00fc4c88365008a0bbc27a88c713720224214403f8092257c4d781a7097e08845a94023935e26d4606833a802f001c4d7803f002e229c1c4833a802f00fc1a8801712aa001c4d789090046255c2c489b5154612441e781ed14fe069a01fc01712aa001c4d7806b114e00fc4da8b9f118e0bbc02584f506ca00144dc8ba1132101ae017804b92a626d200bc007135e242424c804b003a005c46388a70386257c5a385bd0baa01ac4c88829133e0e245b1404b8096229c0e1804b114e001c4d7895f168e16f42ea806b132220a44cf8389154901ae00389af069612e40d3404b800e26bc4848329154a012c257899080972a941a8849912220302003c909000e23b403589690096264405688a7002e24bc4af8aad00c624943118978809701ac4b489090096267c49c8387118e01b44af8aa500de2552036c38700922a944aa404b80d625a402581cb12be01240e889548097242400388ed009601b44538909033a26a2036c3510716229c4d48017186605344af806d0b12161c5518adb067a11ac0e2897911ea2552035c06b03a6229a035c9a9000e242400b814d039e07244bc895504b6257c476803f00d616242c38aa309da064c0cb81ed08d626d40d68b150431001e484800700b6014c02f805d124a229c4c8895f002e0a8a003c9a9155a001c4c84071839e25a2003c00712aa074445381c512be24240a6801706c62d52003c909000e257c0e4896900e2267c49c8279118e2644037c1f10046072c453804512f201bc2d6407193522424003895f021601c40cec06906ea05340ae8646821724240e4896900460d441c5837d114e26440a687b1185616244dc8aa3044228f44bc863f04660f0a060c9b9014f2e0c4da40718396229a003c04912d2074c453800713220df43108279133e25e40ea810a800f01244b481d3114e008c0ce899f0652029c02180710b0e26d4466800701810ca60a689a8854730dc4d4419d809225a401e89af03a6229c0ea803d135e01244b481d3114e25e40378019008601c42c4858715462b6c49589bb033a2424277837d04272bc44c8419d807a26bc024896912f2074c4538019008601bc038858b0b9e1624551825b0786065c0f6846b0b2e08440ce410b809225a40e988a70032010c03780710b0e2b6c1ef8aef155a2642037c151135100f605580490f7a00f4453837709e60a8a01ec4a508fe014c01e899106ba01bc4d4808312f2181c46a89251212) (ReplayFast.packedGroup 6 0x1c6338866900e2199a196c08d0d6a10143e5832d070e040c20744058a32125c1e9c8330c6d0ad610a808d85c60ad4219851b01ea0f4c35d864f0d4a0b2c14c808d161a19d4581831905d6012c3fe8345020604145b786b087a70ad407a851b08660b8c2028b030632012c1a283d307e6040c35a840f879a19ba1e9c0f50a3214b41e94405811a0ad21e9c6b505da125c31d85850c9213fc1898698856b0ad41e7c649080a1b121e6c451110e169c1e1ca4f0fa6142425b40898c9e1014367404987e60e1c1a2808900910e7635b8b990d350ad622882b48717082c0244385870a1cd2196c2e301d223941964387882623ba1c2cb2d0f25035e209804880e7193c36786a501ae193c36780730d490dfe15b852a86f70bb4189434b86722714245849108d100d639e803484cb00b41324329813a0ca219dc46d0a2d0ca604f8bf48337078411c82e30335067e0f0823914c60cec0cf8328867708e40cc807717c90cde16287a6850b047c142432d82fa082e04e820a8653027400842ef85c6104c1dd80490632027c07f42b58ae226aa151c05913e10a6e0f08239040901c6149850b00e10a4608f8b08850b0454008427d822a03740ab425d9046097213cc01100fe2f6a130c4031059097607488e517960274008811f02ad0886319877a814f0b8c2198049014e0c6210cc09d012610540244089813a1e1202fc1fd17de046c1f987f3164e017c20980110112012210ac1fd17de046c22687cf02b61ed406e808300220224024841307de27cc1f8421385c61eb2002c00d000a03fa0f9ca89058a0ba40ef81f30af5082e04f801082d3132c0b4401b8612078417181fd0036042c3be8799083a063a00dc11101ba006a100c2d917a907fe03f815a83fb0b8c54041fb963e18120f8ca6f173107660fc81fb0585075e275875883ab039c04f8bac818310c4060412383c6048a0e7c2f1020a03545a741c5871e12f43ae41af939215dc31a403185c200c209bc16714c204da0d6c2d1177d01364898602806310c44f6831900620c14026808916d906a616f8199048e204a0d3c2db0c3e14bc0d0877e833b0bb411a8a430e75064e11a8042830f0b6412384a7030d06363128ae083130a943dc41878b4e18dc213885b110d05ce2848b6a8297046c3ff40f380ee0042053c17301e6052c3dd852500be029a0c2c2930a0503e607c83ec82ff0a6457c408d889a190c1da843302c605fc30a831907ae05dc28882a5055a0cbc1e5818d011a2fd20bfc44d076a0394079814b0e922fd40088345014d052e22683b50866058c0c5818f0f6e2fd415a8b888283046c098c0e902ad043e171817482170c243be818881f72a3c5b440f98b26120441240db888a2cca061c3e5084d030617185a1013a0c6404f87de81770eac58040b7848e1f6a057c2470e7102b6041815a814f113455740a1860606c411282b70f91023e52586331035021e3988599050901ee1818bae80e710145cc8b3f0c5e103c2ec880e80e30b2c3aa87d280df0cdc3b0406d8062028407d406b847206e2026c44902460632025c01101f203fc04e813080930b8c0bd4045848a2cda021c2ed0fd901062b48788807b10c4594403393321c8c4c2402585aa280c564402394a22e62010ca4b0c66221c5b28426803f05240a288a2803302d40598011024626fa00bc1d703b9005602380870af1001e00b8007130e00544d7836d1351005e00b8969002a26bc00c84a5093e257c04789b8803326a400c88a7003e0304039401f800e261c00a8c1d135d006e212818c802f26a400a89af09ea26e44da8015000e006400b8393003e257c4c388a70036133c3f4822111da255c2c485e50d822e5c4dd401f800e261c00a89af08fa276400c88a7000e261c00a89af1352010c305861109da0a445a3810f105e23b441d88c6803300544d78007130e008c4af89a913ae005c00f899f0706264400a89af0046257c252801912d2001c4c3860b004a165401088c6803f006400f8968804700544d7801912d2005c01184a313220e0c19d4023803225a40038987002a26bc23e802309ea13e44dc899f1012012c012c007130e00544d7847d0c1a179419683bf0c162b6c00b8383135226440a08025119226ec484892502a6036c06385b312a9008e0038987004e01ba00cc015135e001c4c388411351005e01180331322001c4c38019114e006c00a89af0c220a441d58017133d00ce00389870032229c00a88e9135d005e10588ed0902005a011c007130e00544d7847d163a130c4c88015135e12940364019802a26bc0118991094600644af8007130e070c4aa897900662ec446a883e806724940278015135e001c39f8986804701b400cc01912aa07344b4801f0756267a00fc0150afd006600a89af003e183400c401f800e261c0138015135e2a8c06183ce8033001c4c3847d13b1005600f88a7002a00644af401f92f200544af8007130e006c00f80230b7a0a440ce4023802a257c00389870036008c02285e8804700f44aa801512be010c003898700462644024892500c626a455086c1133e26ec019846b035a01044da4033800e261c012839d121226d401988c6809300544af804304fa23cc0d484a902fd008e00a895f000e261c00d80230bea01162c7819c807f016c01f80b6804700540114041842200544af81cf16a2))))) (q (q (q (ReplayFast.packedGroup 6 0x9862c283f484bb031400a421d95921c0210cc2350629085e174823110c90856164892c841b1a3c27086ca83d70ee4289847883430e640f54023804608ec0d041f98e761ac20dfc02f067106de27084f08343068405e81b683772a942b18206836f008c11f82db08a20eb41d3831d11d6258c18080bf0b72266a0d0c9d5004505f6581820a810b0ed40d0817d01090686017802b07ad05f602a8059155d05be0ae814b81620e4a09cc02f1625017602e805303b904be09c88931136053c451412b88da18a2080c5a71496166c5278601020104964b8899502a2228208fc1990efe298a08ac83902e903de29c839281e3104c1c38a0907d902de0dd812f07b9024e008820b012502be0f18218805b00b416d81f90635029e12280d3149902861bc836d1159008e01186b4807f0b5c01f406d874e0bda01fc637174a18e201ac72106561c7a011c0d7004611442b84023806a028401183b90eda149c3ab806d007e091c3d4403f8a26001c05381a103da11441d683a7007e11644ce894b0c0618242cd8585015e1244243897f132e0f042f340af83c20b7c1068a45012a08bc10e816f062e256c13f865880db02841dc80350eda1d5c0d08527000e078416f802308a2152c2c980b7043e081c1028491090e0eb403683a704cd012e17382e90d1100d606b8451014200d405780f107b6012a057c0af0ae103c6050803508a20eb40cc84cd010606fc1ca404b88a20ec41d382b50096152c19680e5887a02261658bbe807f11441d680e4806b035c01f803508a215c43ff8103074e029c22c8601149628fc337403f88a20eb41d383cf132900d606b80350a4e14640508451007e0eb41d380f10112265201ac03501af11441d6808d874e268201ac0a108a200d401fc03f0ae100d606b802301420b7c22883ad074e1ecc4ca808d017e022401a899a811b11340b28593168a1d64434808d086a0d2c21683e9057d035e22680a101ae26ac26a83b5019214541f68a9f0a79035e226845101ae0c9a025c0c70662098402540c9876a0fb40318b32816f0c2422683b50a8e164c0b3877d01920cbc07b403f816e11340b28515076a0b7c2a3814b0ffe149c2c9830d0eb20fb425c803f0f0e2d4c1bf8276821f0bb417386f681431ad4011865d0d3e043c08a80a70cde0bac4008649023e1b2c17582c50ea615642ab84df0a320f3408183870fd6169c2ee8183066e0c5410b86ab045e0284347411f85d60b1441587ff0d56040c14987fc822b1a7c08783b517ee1aac17382930e8d043e011869f0cba036436240f987e20fb408f8ba081e310ec56b40d7876a15c4064c52701f1031e36782f70d21012e34682f70d850126024804b06ae1522025c98f06e2227a024c97d13060d9444e402385c6008c024804b0866146c075817d013a0a143ff40a7887a19ba038c54703c2207a025c0490046012c0908803036e0a0a025c04904ba012401185270a96112c2a382e302c6012c3e58283022a082c0fe8af7050a086405e830b1576138c06b821f09ae29aa025c0490046152c15a83a7065a10f422c8603149e29b41ce40498046012c03880230896149c024832680e3008c05380c908a20eb419380c701e201c454a834500aa0e441ca84c90671031e0638ab501fe00ac54240c983b6104c05382e302ea008c29381030896058c1f680630416032409386b5064e0d0c0928b8d021d04964d581250ace0b942d2866e824b151c2af81e515a5043e31e82cb087a0bac51f87fd0d56292c2ed83a881af11b417740a78046149c3ac812b024a0c34225854705c6058c228810f064e029c1d6821509722ad41be80d717350c9e26a82b4821f0ca408742ef88e211bc1288ad2856b11441d880e5874e2652025c7ff0a4e112c1da83ed00c610cc07a851b05c6076c072804a83b70b8c18c41bf837e076a141c52708960e1c1f883bb0715099e4ca897f120612844cb404987e2012417742158a4e1fcc1868547099a0e5c0158af701fe0b0c06bc2670a81029e19480d707d902362698091073501ce0ed89c5072501c6183853305c6058c411861f0b9a078c0978127002100d6270868e8047023401a80710d761b0c35282cb0746008c1da851b070a193c203829908b618242c28c03125a19d45fb86b080471a94367807308060854586802280e300d404682b5014e01c428d838508660ed414186bd080e1922141c4190506180c28c8a4f0fa614241ea8b870a8101c6207807105031f6459a880280e301c41408405059610ec3d2832708b20e8c35f8b990d390c9e17686010f3e1822140c2cb05da10ec20c832705020f0a207c4d505961d6a053c0a7089a0ad404682cb081e295c26a875a881f00d415a808d042a0b2c176843b09aa106419383c30c1216141d443c38d5a160434c43a989fe0a4c32042b5887600d404684510d661a6c16883a308b2180c527839d0aa214243c98645080e0ea44ca4035811a03d401a86bb0d9e1b0c16584030746116c47b860285030a043004035811a03d401a83c30569101635684030d510f0e35e84030d890cb633684030ce10ad622884190506180c28c83c2806b023407a80350d6e1acc19583a308a20ea44bf408d85c602340bc86cb056a0cb435a840505da1144207866f096e14243e988510c4a12ec11784158aaa1a3a207c6b500e20b2c35587a514d9) (ReplayFast.packedGroup 6 0x10f408086cb05120aec4428887012e005205ac0df102a1ca41fb84030e4a02d439540df8456069c36340b58772149c3b685310ead02ce02d8874811b0c2412f808d0152164c05980b5059e09d413980df03a215042a2855b0386073411240df811a037c2c940a98a1e02a206fc25f016602d40eb408d90fa097c228808d01be28f41c240df81be03b40a9810a811b097c184887d02ca11440ae815b01be03b43cc877d03ce063c20f820f0ae21de4046420f84d6083a1c2c57101190dfe41a875086fb1b9c2e586e08653043c5ac40a98a260ca43ab80a886f70d7c51b41e9917e22641f388b4825304a40f4408d88a20ebc04643298a26143c29b8328868328c41f3893e86531d5c3ac430588e211b429a42d395921baa15cc2d303be0bd40b08a710c4a18b431785d10b8a160c1218795101a297215ac43d065107ee32f86cf09c20b5c39b418d83be08cc0fd8ac880070b2421e82e9042e06342ee82b51496166c0018a3e82030b5c080408f811e0f1213bc43d08ae18242c2821705ea1b6c13b8710851b08d411986ec84cb13dc39b40d181de28f41ed401581a200520ecca59082e03a40b182d905f6091c3b881d91181000e0018182808f10f40264003808e000c52e404b80961a3a128c26505e5092e17986888097012c34f41558a0a0942025c15510a6012a10ec435057105061fb87288097012c125814102aa1b2c4ea877b0c6e293c5388680834f0fdc362415580961ad20a0c14102aa1b944ea81a702ab29640748bcb02aa1044146884682831b8c35d81410e5e05540a086c701d21d2c2088a57043a03a4170817902821b1c1d3845307ee0ff451e8726843b18043018633149e0bcc10e41a78ca6069c3bd424b805a01b436b41d7859e0572048c091085a0ef423a84770a3e075a025c04b0c1e0c5a025c25f00961c5c1748b410dfd012e12583170232055402583050caa244c301819916f21f34348430582aa08d432e81990fcd092e1258305068219dc0258b40860b0ba45a0868084970c3c0f2cc2d04821144425411985be0594182824702321ea40f285228317145453c8a8b0a8a14fc12584b282ab03a45e5874b013e02742088799031623640aa428d965e057212fc02d0c91096e48a825b04be27445f38a1283df0b3417a81ee84af05745f9854484ab044c14641f585a2142c5ca83b307f22eda0f7c1df03ea09540f7831e83eb2f1c12b854f03e90cb619680a186f60284062437b86ce0dcc1ba88b086e3241447c814711250d2e45d8a3306c222ca196c8af11710936031813281c3273c3c185168013002459040cd849a0384066431f8466274a18ec3b50fc50c1e55e854085ef0bb42f042cf81be03b400842c394de1cea15bc44913e9093e18181b10a46093a14ec42f07b1047e0cc8a63023e0a743cb42b18552079c3b240c5944e28e41b788ba8133110c16b8ae105122a9c312862f0132292c2c18887110a09742904003818a000a14fc56905610106293804084e3221c12e8884824f0b7c093426594de2b820f1cafd118604ca0d3ca6f1591068e2c2837a832b042408386f48247142c534403785be0594182824716d600dc13881e50f520994291812280f7137c03d402d858e00b430786c6826f197c2558682818f04240838668805b00b416386c708720ffc0638456805b065414f81a3005a151c16386c70d4e0ffc5b3866b02ca0c342278b45104e1d7c09b87628347214c0164195832a0a7c163872b07fe10e422b8603149e091c16f81990a0e15320cac29f005a0bbc0ca81a30a120ffc21c84570c06293c2a641a3860e151c16f824702c60b0c0f181e5100a069c3b4884300c22ada0cac29f05de00b416f83ff0872115c3018247034606542538650834710e40d1429f858e1b1c21c832d064600b2044c56b063d00b604482c70e6600b421c83ff05070dc422b40c78c06293c0634273856e0aa4139412783320a6a044c43b011200b2091c1230e9900b601686b4822b066c00c806a805b00b408a82c70d8e0ffc21c82cf08ad045616381270d8e0b7411086a50f020452110c4390359049e1638661053e1b1a08ac675024e1fd434b402d85ee0e9c01640c795921a02016c43b063a0b1c363843b07fe115c300863305e61aac16386c705ba058c50389e9047608843218247022a031c01680cf0a0e0a0a110c43b044206b4343422188760ffc22b82210c010bde17b82ef07fe10ec22b8603149e244c564865285ef0e9c177843b07fe114c30182f70fea244c0d6865685ef10ec1ff84530c06244c17b865485df0b1c363429f88720ffc026c04d08ad068e1ff84570c06293c2e9829f0aa5049e17a85d2816f14b4181816305c20bbc12383b911e202dc0948479024e07a443081a3002209c40f38264854308dc1504327852e20da163c3a7069504b6096878c85430b1c53382a1064d0dc641986028697008c1a2c451075a136c4cc434385da2d62167c603149e0b3a19cc30315d90cc6328809b0cc50cb60d6871c86530e9c5f043278956026c2cf431d97521a02167cac90d0909a656486ee81272bdc049417d85c605f2053c2cf014d0996134826486370fec3a1410f85d6043a18bc0230d8d01ae0f0806a85df0c0c28042bf892a0f2a0fbc2c703ed0ad616b8ba685070ffc1e4427785921e2a133c2e905da1a5a10ac2970429)) (q (ReplayFast.packedGroup 6 0x27a4319824a8047110402182d100462d24583822f07422f4c27d86ca8047010c1688aa70045011e5cc843f0585010e00182d10d721a5433985e3088217bc36686d10a1627e439d403f80061c6a016c0030d91008e3ee86ba804314b43ba400380960bbc02b8251031a097c17780030872015c02683f708a202a402387f50ae2008c010811905be062c356402180da0634001825f008e1fd4010845100460b7c0548571005a062c01f402d831a000c02387f500fe01b41778043005901fe023818d000607843fa82df015211442b887c30f8a0ce2036c0a90cea063400180470fea114405485710f861f1453082ef00da0dfc358406d831a000c02387f500d9015e010865c805b1a9c2e5866a804300b43248047016a006c33782ef0096011c0b180b5003608ec01080430d3619ac3e885cb0d4d008603f8047016a006c177802105da023406180cd0cd20bbc010807f1066015a066c0b505c6059404e851b008e03a428c83a70405030e177811305de023405a804702021f94356402180fe011c05a801b05de061c010866a80ff094c177843901c9012e05486ca808f011c0c4804a80db02a4396403f862e10e4328867116f2040401f86030cce0bcc16f82c10cd1015e21e80c28043172c1718165013a03ac35380cd041603bc03f8057021600843004047808e02a433a806d0cc9011e0b3868f00da097c023843d01522efc16b82cb0cc2178c06b404785de1a3c12f843d008e1cec27086370c721f1c2ec810316f2244c098865e808f02a436780a905de1a3c17a83f70b4a0434358825f000610f4141804701ae076433041678d1e10f403680e5815206b435240d781521aec036868a815303940c6800304be02a4072818d04be000c01181e105be151c185816708a206640cf823914c61dac06b87cd045213442ae8013043a297a054c0a902d103960c4804b0cde1a3c0728235074e189a0c6c1890d3d039607286b483130b1c11086c6830f040435b4173846e1a0a0b4c78f1699059621987e08267138c28681690a7d015602a813281a303445f140f98a4e03e42b04043859610f40218a8682b30a4c5af415588e2093a065c0cb02a900b609e802c828308c40f940f1882203c2037c06f129504a603f8a5300210476142815a82270404338410b88721acc1fe84568203139c5bc40f7861614a43ba40cd82260332061c6370b4e180c061845681df04740ac40ed949618cc061c0c3110d03a6548830304aa0042072c451075a0e9c2b589a081bf03ac51e40d181d610cc47f83d70a222d8a05ac3a70689025e55e80f681130b14044408f8ad60962046c2f314820cda044c29305ed00960f8873a802b0bcc35540038006094c00a82ef00961a3c044808d011e0fdc04b8253002a0234347808903be000c025825f0f9a06441468024812f1bec1748b40811f023412980150d1e022400182ef0872012c22b86090b0a085c37c408d90a60b6412980150d1e022400182ef0872012c12f808d0bc629e4328824305aa19d40af8776811b094c00a82ef011a0fdc001804b0ce1023612980150006012c34781b70ce902260018253002a012c3314003812e023c0448003002a0bbc1ef808d05de1a3c17a8b410281025e047808904be000c07482e1002a1a3c17a82ef0872169422b810d0c0618245278585042e1a9c0b98b1a811f023c17783f700060f7c341808d89d20232047c08f002a1a3c17a82ef0b4a040c08682bd0e05023e177808f07ee000c34184e9012d023e04480150d1e0bbc21c84570c021a14047867c8113097c00180e9002a1a3c2f78bad012a0574044818d01a1022607482e10ee207344604003802a0bbc05a83f707fa037c044868f04be000c32f80ef147a196a001c25304be04f400180ef147a2054359400380061ada06fc853002a079417780df01ca0fdc16c825f048e29e400a81fb0d1d039617d824705b20bbc21c84570c02180c3dc82c10cc1037e00a82ef016a0fdc16c808904be1a3c06f87cd14f2064412181df05ea058416a85d10b821e5206fc2d905720df205ac2ef0872115c3018ad50113005434782f505de10e41ef80e501be0af429481030b4a06041fe8a4b0bb6022405a82cb043102d605a876f0e0d022626382d90ad602240e4871881bf039400a868f05de10e41ef80ed02020ff4228857102160b2c06f85150ef2064c38740df833a037a085c0b50e0e14543bc410181ca03b400a868f05de10e422b82770c06180412386d90e1a062416040ed848e097c17783df05b229e407682b316f2037c0c386dc81db0bec16c82470c02180c3dc82c10dbd039606880150d1e0bbc12f885301da0ff408080ef01c904061fb83df016a0dfc38240ed85ea10e42d28457021a1824130870081cb28f433f40d185de025e34285cb0cf5023621e83a708b2180452586c70ea21aaa00ac25f01a203b404680e504be00540808663012e1b1c0858b790ce1042e3018609149e16145ac82e705a5025e046825f002a03a4072810101da198c04b83a7065217742ef8a4f0bb2116421d826881db0234072887d0cd5039607280ec820303a41708163048e0c0c0948b6a81db21f435a40df8e260fdc38a40b58e120fdc385404384ca010a00ac681011a005433740978772149c3b684e509c61d5c0f588790a81005615a808d0cde197405a82110d8a) (ReplayFast.packedGroup 6 0x150c26680c508c2024c07c80f0818b149c2b48543099a0eaa061c5270ad2206415782a50a8609bc0e880b4817b0e5c0588306804b0094249400981fa0024217831c812f111404b40bb89b60cc44624065897e0194222834e81730d244f5815b0bf102d60ae812f0c91003600683970d7902ce1d286bc815f259c4cc84f9135902a60a7815112161a4c4544089872a022435e404980921af2053c32b0d79024e20988ca8123077c119821a811b167405340898112024404680931169011e25680468143053c4b740978bd61192029c053128228740a288b480a7014c49e81471155014e0a48151112d011616b80450886014a049c09106ba22f2048c089011a0dcc1ad88b6811b0ddc1ba837a81130d2c519837906c628d203fc923134e05244bb40798826236a022c443154d007e022801f112a01de0a8891e80e70dc4039813f029a247a039c8a302862252035c387165101861da83bb01fd017e2b78bc480bb15bc418405b819610b201fc23d007e15bc11f84db136d015e14a82450a1627f2029cae105760a24312801d1496060412e8182808f09fc27e86190a3a000430e85bf00e9000e001840a8067000c2044021888a27d200cc2d705a2195a00bc9fb0472011c0198057054e08e403581b1099a01740ee8017010600640104033808e27ec11c8057054e00cc09580f7153100ce0238239075608245528032804306c458c830300422ac2023c9e5022a011c324823900d62bec02d805300ba2f7c29c8b7d003e249a02bc1e1149229aa025c0590699011e00582130492067a022c973113624640ad81470c9100d6218874a804b07043c88006803700b421880230d8e2ca43ee800b0d3e111401283ab003600d408782370d8a0614355403596ae0e0c3ec402580461b1c5f7805717d9006e00580230d8e058c3c9817917c61cd419782ad158a0afa006c32d01420034062836b145900361bb8a248017008c363800b04fa08ec006401185c62bdc1058204801b07542b98291002202f4057400b80461b1c0fe801b08622ca41c0800b001a012a00dc0230d8e009400d82e302f200d428c852700061a8c36886730d9a07c4213403580461b1c01281fd006a0b8c0bc827d008e02740ba80cf00061a8c35c86af05260112023c285002209e41f9815b068e2dea01ac1fd05c614b409080e9070e02740bd402580461b1c012852d00be011c01a405f83fa02f405780230d8e0a1413e80f302b5012e13c83aa804b008c363805f017a008c36381fd015e0a141f9838708460b8c18c802500b2012a022c0030d461abc02286cc809707f401186c7015e047201ac0030d461a5402586b8804b039c06e80928047000c0118bd90d91008e34f802d00462f5c016802507be01dc03080bb00fe06bc03c803500e6033c044407380e618d2044c08d052602240228172811b1ab40fa86a8806b136c4b586250c660bcc01a871f0e420fe4517407f81d62f8c039c8c300e501e60168077004a1f7403c86ba80e718d40ab8afd027501860168023004a0f7c06f8a3d0106133407380dd02b6018409d877d0ff10186030806300e501e635886cf0d0a0a4c173850b0bed01de016838100ee00b41c0815b00c2016c54980790862168404a802303c21f7411c822301660b9426f807f011a0e84231843701221b2a046c08d087e02461e98558811b0b14361839f0d9d01fe01687dd0e5a10fc2ac8637149e25aa03cc02d070201e40ad802300c2013611c89cc804b00b4012802314ee02340d880830ff6133412b4025805a009406f807e804b00b401281af00da008c1818a050fba10c41ef81b114aa0e0426d82b1009a08bc04880970e9e02e410f82a703420a2c0aa81bd0a6e14e424d4097887e08b426f8097058a0bb45218558812f0b4439b86f8812329540d883ab060607340ae80e7034a29d41168afb0065013621882b103620c0c0dc8225064a1d3c57d8a75054e18d40d2886d085500960168023011a00944f682a7009900960168431004602341588a0507be230c57d8024811b0e042d081fd013a0034094407f8756034420d84dc80db00b43ee86ca809b0c0c0d887fb010610ac1458575012d009618181b10106133411685bb00e5008e0168bd90d3e00b4011804d07be00943f880bf185a090426d820d1421015e152874e809b008c023802c8097000c17482d10d5e08d40ac404796020e042d0809d0756003408b81fe804b2d14088830d0b26151c218844902c61e1c3b18be30121008e0128023061e094c02380eb009618d454980951596090402686e902ba29b426d802904b607da026c0eb0c6a02543ee8a9305a219d4331843f0b85011e01286f1004a012c3ee80468097000c3394025804a008c18782d100961f745498c2d0482259417583150bb603b4365404b80061c6c0128023005a2a4c1878241185a03ac31a809505a21f74175816112ca23f418a85db0bba03b40a08684804b1a3c01280430d8a2e64312863300460bac220830f009630b428181610e7607bc342404b973218ac2e486250c66142c1d9843108820b44171838103fa0c64005800d019e2cfc13183f9009604a40fc404b833a1b0a012c003008611043668695004a1b42021c0030fba1b22011c043004619ac33285e317a6011e33880470ce9008e02180230d160b742f18bd30d221a5c5cc856f0c4a))) (q (q (ReplayFast.packedGroup 6 0x1ab401e865f001a0024104804113c100260e881990d4201ac14980090d6d01ae51080ed143d0106045803d0cbe003406282070d420b6c40386b6807f0b245794039808208d4337801d94961b2c00e8270801b00fc049803900d600340a9812b00f2023c1f7800d015a2dea035c05d0a7201ac03c808f07da018c03c808f00ba14e461883ec807f0174065853b0126057401f80bf817e020c07540cb819609d40cc84da81970574047805d00f2032c29c88d107d9032e04980bf02ba00fc075815d02ae024c01f838f07d615043b38a96807300e455540c5814a022c5224053818a032c06880528197285c0658a1a818b287450f80c5143100b607d83b502a603e200dc01b005902d605a802c81d703ac01640fb96ea00b207cc0ff005903de080802c80cb019401640df81f200b206dc29d005900f601e802c81b327fc016406b80d600b2018c031005901e603c802c806b00d401640d58aca00b2060c0c10059033e246802c8193108401640c397b200b205fcb29005902c6502802c813f18d4016409d960200b2049cb2b00590246583802c811f1114016407f885e00b2038c44700590186224802c80bf15a4016405d88ce00b202dc45d0059014e0618a148093262c049898e808b034406f8996805315bc0164025804a1b1a008c045036a06c400880290092016c29a8477060a0b8c02981c30c99016e01682e30862058c2a3844700b601c2029c02d00be192406081b1026a007a024c02d018201140d8805f002204d4171805d0c9213443b581c3003d004601680450366010400881b100be0b8c0608431110200b402f801f0c9100460168445036a06cc11c819b05c60784060843102c6070c14d876b00220eec54c84d1166208a2014c02900ba00b42228045036606c402f82e3018210c410583bb11020fc2014c02d018201140d8805f026a06cc11c82e303c200a4324807300c201242668052805301140d982e30396070c2a0829b0ed6123c04e84d708ee00a453e40538c42014a030c1bb01621dca024c3d1009101361db802c808b00b40478045088a018400b805f05c60304218817b0632119404f801f152a2c3c064853900fd011601680c1002e017c09a86c700c21924022802d00be19240608017026a08ec36380610212041c0ca86f305320452022c04511320134074408f805a017c324406184720182043c97312320f8c4b74061805a0b8c0f080c1086205ec4378223061600b403080c105c610c40bd886f044e02340308017010e1b1c30b8024811b01642dd4061805a005c043805f08621114046802b00c20fbc1518b28811b00b417183b6810f00b402f82e3018210c43fb881680ff08e40ee405387e6014c36380e9022e033c07b407787ca24ea024c393009101a6251805080bb1684016402981f600a40be80a280af20cc2ee404580d204540a28076807f12440df402180121aac016856f02d627a416d80a509b601fc47340198d5a036434c4009805a15bc00c8a77007e015c010800901561922004c13d0011008601689f5083610bc01086d48013002433380d305750026016842f04f605ac1788105008a1a945ad808d010e1b1c28485190c2a002406d401980321b1202bc019005a0adc3624019805a15bc00c80910c910066016808f00ba05ac06a801900ae1a7a047c08f05b200fc016856f16920c8417e823f09b602fc10689b2811f023c070c02d0ade024604880ab899a04a2048ca7b0059023e01f8649011e142c046408f8cce044c352403f90a600fc048808f0cce05c41918662811f0efc016816d0ade2c1c04783ab01c21de2048c03f10a600b40b684df0602057c07886a10dfa186c0558bd5011e0b6c34880910d0503c6405802c807f214c0b5801901e20bc4180802d088e057c5a48bd513ea0b6c3508683048a026c18f803e81e3214c016830117aa0b6c34081710d3d006e5ec801a816b0a5c21086aa80ff026c340405180a203c202fcbd900150086010805f00fe02c457f8201005901fe13a81390169017e010802d00be02c42b7845480bf008428a8274804300b44e28aa5085e15b402f887d15ea02fc1068649004204ec03f4021805a00844e2405f80be00b2077c0ef11462604067898c81df048407780e512f9043e0318b17025d028648080a11319043645180df113d03ae086845f0222043a066c0cd01d6260c062898e81d703ac06b897c819b262c4bf80cd132d04ee09a875f05fe11243b1413192ca0f844b0412981061de42a1815b157a05ba090c89f0196227208ec8df11c603b4470402380461b1a08cc46d16f5043e4c1810f1345024612282cd0121045e07481e8822b226c4b981471231044e22181ce81e3251407840bb814a02ea088c11101d603b44ca41119302024c4bf410f8186265a086c9ab131203b44d8410b93460f944904101805e0ccc07fc42f13dd03e622280790f4601aa07bc341144500ce1a8803281e70d4419f40f186a20cf2077c36f0d7903b61b686bc81d70da435e40e988021af2073c3650d7903961b186bc81bf0d8435e40dd86be1af206bc35d0d7903461ad86bc819f0d6435e40cd86ae1af2065c3550d7903161a986bc812f0de435e409386e61af2020c02d053e01042b480930a4e2f0c4fb89ff012e0e1c0318aa101c214f2061c3670d79024e016844b0a4e15a421085c70186) (ReplayFast.packedGroup 6 0x2401186508013003c1658a6d0c4a292c3188585003e009453686310b0a189452582cb061e1f5c1fa80270052032400483131682004433c402994da18c42c282cb0fae19a40bf8698804f13a407a866915ba1b1a012c30f0dfa197c1758add15e60c4c3eb86c7007a1a8405b86ac803f003c00f86c4802f29b431885850c5e160c007816b042a1cc400b86ad035204da00fca6d0c62161401380250542085414483f5012a14543408037003d009601386430049009e013869e802f29b43188585054208541fa86790d32005c343402794da18bc2c180270e6201b40788660804f29b40d18630801f003c41e85a30c6229b2007c00f004b29b4318858505961f5c1fa86590caa032400b866106861b6a011ca6d0c62161416586d30fae0fd436d8659002e1952007c0430046003c3378a6d0c4a18c42c282cb09761e84579822f082a1aaa007c02305da0b2c536862b0c6217ec2c280250d56003c14b80c1062208d4347402597e200c403586c6804729b4318858500461fb411b82350d0a1a5c00b84ff0d61008e18782e70012099c3588031025a1a9418d86c68043008433240118cae00443434021802e19a200fc1270d11003e35583270d01000e08d8002801b0324365400980120be400f40098cd60bb433a400785561922002c0010052033c0044001800a016c0008007008e00ca003c0010122016c4d580010066001c0a4800c800f016c49340058122000600080610cdd00060078071000e000410680050f8d007e175872c800f001c007c0710d95001e047800100461b1c35a85cb001e176c1a180070db61f9432c400780020be421b801f084e18e42d48006803f1ad400785db007e08bc04786c70b96146400f85a90c722f3c03d86aa803f000417c8437000d003e00082f9086e292c003c181000b040c0014001800a000400780650c92023c03084110836007c5c881ab070607141eb8693051e023c0308006803f003c324808f00c2043c00f4005801e192404784b511a20d3c031801e8003003c0008021000a0004012800f0c92023c09780b90bf20d3c546802e804b003c324808f00c200d4071824d003e0086047802a8003001400780650c92023c0308001006a038c126801f172223440d58383038a0a3c003c04b00922472000c005001e0194324808f0d8e01840008613026a018c1268abd13d62b3455b834f025e0a9423984c507061f5420681cd09b202ba000c01f04a601940478061172223440d58383038a1d74003849d02162c8c012826d10ae2b7c040847f0fde18343058aa309da065c000802700890016324800501fa2c8c010800f011e018c01d40058c92104400281db02ee010401680728083001402682a9054a10440bb81db0042003c032808f00c22344046886f045a09042eb40058042003c047800500770d3c23a833a8043003c0478021000a0d3c5468349005f13142a04021801e1924047802100e600ae5c888d103560e0c0e285408043003c0478abd0ee627aa007c00f011e1b1c010804b0c950086007808f0d8e016c015400f809e0084030800f011e184c32486c700ba00ec29d851501120104590802e8077023c030841b01b61a4c025812480430184007808f0c2619243638021159a013c097802f80c2023c09a827b099a02840288053134600ec27c8287038e00ba029c27b07c2001c1438053029e25444ac4053920e01a447d4051878e2652027c05b008e192201dc95d15ce0142016c08f00c2078a010c08f00c2184c01680ef00760082007c649001e016c023400f80c2023c007802d0c921b1c07488a3024a03744c6400f801e1924097804b0c92049402d84cd02961de2023c08f00c226ac054897a801f023c03084110c261a4c02a800f008d012606386c6807b1a4411a86b680670384324402f8262001a001c00302b5009602489728007020c0128003172100961d58033004a14e401780cc804b037c01240338106000c3638b91005726ac4c983e3124d0086010803c801b0454006813d164600ac02c803307be021c151804880672464029838d070625d44b7804f094600ca02cc919022a00341fd8053071a0e241c1897512da25bc02784a301e617543088ace806703cc2f885fd0065012648c808707ca23440d5804880a7012c4b84049838a001a006c11501d204f4024800d0d8d012608a87ab0756045409e805300b22dcc591404580ea01dc506404180920114020404980922632025c06f00960e84337806701221ad2033c2cb14da0bac31887ed0b0a13dc57c8737016a1b2a025c3a1013a019c35a804b0c921974150891305761a042ee80d3042a1a7c0d486aa80df012c324406b82461a7a033c3a10121012e05983a10106133451e8089017a056a017c02f0f560cd4236809300961b1c03c80f701661e6c325404783b6028c04f40419346035c4ca403d914a268c072898e805b184c56c4021821a025c073898c801b023c03f80848013008432e40038006020c03e83350666046401640038006020c1d5400381060f7c02e8003017e07440e585390a7602cc5158a171296282c0238a288007020c059809301061eac006803d07be04f4053800903a607344a5804103da019c2d785fd000628ea020c65f014a1a0c04d811c801300f404180a70cbe1eac0068009014a1a0c037809b03a20472004c0830502)) (q (ReplayFast.packedGroup 2 0x15c01f8a6d05120aec3128a4b000e1d4401c86c6800f0a2404a8a6d0c4a0aec04c803f046a08bc150800d003a1a2433d805f01aa047c09980188003000409e8a6d0c4a18c45258585003e00240b582150576005c1fa807f001e0bac5548007007e053c363822f076a004c5ae89a4801f008405d4009803e) (q (ReplayFast.packedGroup 1 0x192400380030d8e0004324800900be036405583aa801329b431286330002192400380b1002a1b2a003c0010c92001c061800b00361a02003c65d0cde) (ReplayFast.packedGroup 0 0x286b50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17919 : (runProg 6 (evenMask 217) (s17919,get4 s17919 0) p17919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  intro h8 h16 h39 h56 h62 h64 h72 h80 h84 h92 h102 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4017 u8 8) u39 39) u72 72) u103 103)
  have u81 := (R (R (R (R Z4018 u8 8) u39 39) u72 72) u103 103)
  have u33 := (R (R (R (R Z4019 u8 8) u39 39) u72 72) u103 103)
  have u97 := (R (R (R (R Z4020 u8 8) u39 39) u72 72) u103 103)
  have u38 := (R (R (R (R (R Z4868 u8 8) u39 39) u72 72) u102 102) u103 103)
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have good : Claims4 f s17919 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6454,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1137,(R (R Z7547 u54 54) u108 108),Z1137,Z1137⟩,Z2251,Z3758⟩,⟨⟨(R u84 Z183 84),Z6658,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1370,(R u49 Z2530 49),(R (R (R (R Z4805 u8 8) u39 39) u72 72) u103 103)⟩,⟨⟨Z511,(R (R Z7193 u16 16) u80 80),Z511,Z511⟩,(R u93 Z1583 93),(R u113 Z2927 113),Z5443⟩,⟨⟨(R Z747 u16 16),(R (R (R Z7446 u16 16) u80 80) u108 108),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1850,Z3331,Z6200⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6490 u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,(R Z7706 u92 92),Z1193,Z1193⟩,(R u109 Z2321 109),Z3866⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z6785 u16 16) u80 80),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,(R u29 Z1474 29),(R u49 Z2577 49),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z548,(R (R Z7301 u16 16) u80 80),Z548,Z548⟩,(R (R Z1655 u80 80) u92 92),(R u124 Z3028 124),Z5656⟩,⟨⟨Z927,(R (R (R Z7467 u16 16) u64 64) u80 80),Z927,Z927⟩,Z2030,Z3456,Z6280⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6544 u108 108),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1251 u72 72) u120 120),(R u45 Z2395 45),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R Z352 u103 103),Z6903,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u93 Z1498 93),Z2628,(R (R Z4862 u8 8) u72 72)⟩,⟨⟨Z568,(R Z7363 u108 108),Z568,Z568⟩,(R (R Z1791 u33 33) u39 39),(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6050⟩,⟨⟨(R u84 Z1016 84),Z7491,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z2150,Z3527,(R (R Z6344 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6586,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1327,(R Z2482 u108 108),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z489,(R Z7009 u108 108),Z489,Z489⟩,(R u93 Z1532 93),(R u56 Z2796 56),Z5131⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z7425 u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1826,Z3258,Z6120⟩,⟨⟨(R u93 Z1070 93),(R (R Z7517 u54 54) u92 92),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2197,Z3619,Z6410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6462,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1144,(R (R Z7560 u54 54) u64 64),Z1144,Z1144⟩,(R Z2263 u60 60),Z3764⟩,⟨⟨(R u65 Z221 65),Z6668,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1407 u92 92),(R u113 Z2550 113),(R (R Z4814 u8 8) u72 72)⟩,⟨⟨Z522,(R (R Z7200 u16 16) u80 80),Z522,Z522⟩,(R u93 Z1593 93),Z2946,Z5457⟩,⟨⟨(R Z771 u80 80),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,Z1857,Z3352,Z6248⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6500 u92 92),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1198,Z7745,Z1198,Z1198⟩,(R u109 Z2325 109),Z3875⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,(R u93 Z1486 93),(R u49 Z2588 49),(R (R Z4839 u8 8) u72 72)⟩,⟨⟨Z555,Z7307,Z555,Z555⟩,Z1712,(R u124 Z3032 124),(R (R Z5725 u39 39) u103 103)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R (R Z7472 u16 16) u80 80) u108 108),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,(R (R (R Z2078 u72 72) u102 102) u103 103),Z3465,(R (R Z6302 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6556,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u93 Z1286 93),(R u109 Z2412 109),(R (R (R (R Z4743 u8 8) u39 39) u72 72) u103 103)⟩,⟨⟨(R u65 Z446 65),Z6946,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u29 Z1503 29),(R u124 Z2668 124),(R (R (R (R Z4878 u8 8) u39 39) u72 72) u103 103)⟩,⟨⟨Z575,(R (R Z7402 u16 16) u80 80),Z575,Z575⟩,(R (R Z1813 u97 97) u103 103),(R u109 (R u93 Z3150 93) 109),Z6066⟩,⟨⟨(R u84 Z1022 84),(R Z7496 u54 54),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R Z2159 u46 46),Z3566,(R Z6358 u92 92)⟩⟩,⟨⟨⟨Z141,(R Z6602 u108 108),Z141,Z141⟩,Z1350,(R (R Z2487 u80 80) u108 108),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨Z497,(R (R Z7068 u16 16) u80 80),Z497,Z497⟩,(R u29 Z1555 29),(R Z2835 u120 120),Z5208⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z7432 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1830,(R u124 Z3296 124),Z6138⟩,⟨⟨(R u93 Z1083 93),Z7522,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2230,Z3641,Z6418⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6470,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1148,(R Z7678 u54 54),Z1148,Z1148⟩,(R u109 Z2313 109),Z3799⟩,⟨⟨(R u65 Z233 65),Z6696,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1411 u92 92),(R u113 Z2554 113),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z539,Z7206,Z539,Z539⟩,(R Z1628 u64 64),(R u124 Z2986 124),(R (R Z5487 u39 39) u103 103)⟩,⟨⟨Z883,(R (R Z7459 u16 16) u80 80),Z883,Z883⟩,(R Z1866 u108 108),Z3382,Z6260⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6516 u54 54) u92 92),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1203,(R Z7752 u108 108),Z1203,Z1203⟩,(R u109 Z2359 109),Z3879⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z6842,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,(R u93 Z1490 93),(R u113 Z2602 113),(R (R Z4848 u8 8) u72 72)⟩,⟨⟨Z559,(R Z7313 u108 108),Z559,Z559⟩,(R (R Z1759 u97 97) u102 102),Z3043,(R (R Z5762 u39 39) u103 103)⟩,⟨⟨(R u84 Z967 84),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u84 Z967 84),(R u84 Z967 84)⟩,(R (R (R Z2082 u72 72) u102 102) u120 120),Z3495,(R (R Z6316 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6566 u64 64),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1304 u81 81),Z2435,(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z466,(R Z6952 u108 108),Z466,Z466⟩,(R u62 (R u29 Z1507 29) 62),(R u113 Z2713 113),(R (R Z4897 u8 8) u72 72)⟩,⟨⟨Z585,(R (R Z7407 u16 16) u80 80),Z585,Z585⟩,Z1818,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6086⟩,⟨⟨(R u84 Z1031 84),(R Z7507 u54 54),(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2180,Z3589,(R Z6374 u108 108)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6616,(R Z165 u20 20),(R Z165 u20 20)⟩,(R Z1355 u92 92),(R u113 Z2508 113),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨Z502,(R Z7084 u92 92),Z502,Z502⟩,(R u29 Z1565 29),(R Z2839 u103 103),(R (R Z5227 u39 39) u103 103)⟩,⟨⟨(R Z696 u46 46),(R (R (R Z7436 u16 16) u80 80) u92 92),(R Z696 u46 46),(R Z696 u46 46)⟩,Z1834,(R (R Z3314 u120 120) u126 126),Z6156⟩,⟨⟨Z1107,(R Z7530 u64 64),Z1107,Z1107⟩,(R Z2238 u108 108),Z3647,Z6428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6480,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,(R (R Z7690 u92 92) u108 108),Z1167,Z1167⟩,(R u109 Z2317 109),Z3850⟩,⟨⟨(R u38 Z265 38),(R Z6772 u108 108),(R u38 Z265 38),(R u38 Z265 38)⟩,Z1425,(R u113 Z2558 113),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z544,(R (R (R Z7296 u16 16) u80 80) u92 92),Z544,Z544⟩,(R (R Z1632 u16 16) u64 64),Z2999,Z5522⟩,⟨⟨(R u84 Z920 84),(R (R (R Z7463 u16 16) u54 54) u80 80),(R u84 Z920 84),(R u84 Z920 84)⟩,(R u109 Z1917 109),Z3451,Z6270⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6534,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1228 84),(R Z7797 u108 108),(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u45 Z2383 45),Z3885⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z6856 u108 108),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R u93 Z1494 93),(R u113 Z2613 113),(R (R Z4854 u8 8) u72 72)⟩,⟨⟨Z563,(R Z7319 u64 64),Z563,Z563⟩,(R (R Z1763 u97 97) u102 102),(R u124 Z3083 124),Z6030⟩,⟨⟨(R u84 Z972 84),(R (R Z7484 u16 16) u80 80),(R u84 Z972 84),(R u84 Z972 84)⟩,(R u109 Z2121 109),Z3501,(R (R (R Z6330 u16 16) u54 54) u80 80)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6576 u108 108),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1315,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z478,Z6956,Z478,Z478⟩,(R u93 Z1527 93),(R (R Z2782 u120 120) u126 126),Z5091⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R (R Z7412 u16 16) u80 80) u92 92),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1822,(R (R Z3235 u61 61) u64 64),Z6106⟩,⟨⟨(R u84 Z1038 84),(R Z7512 u92 92),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R Z2185 u108 108),Z3613,(R Z6398 u64 64)⟩⟩,⟨⟨⟨Z176,(R Z6638 u108 108),Z176,Z176⟩,(R Z1359 u92 92),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z506,(R (R Z7173 u16 16) u80 80),Z506,Z506⟩,(R u29 Z1569 29),(R u56 Z2859 56),(R (R Z5260 u39 39) u103 103)⟩,⟨⟨(R Z720 u80 80),(R (R (R Z7442 u16 16) u80 80) u92 92),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1838,Z3321,Z6186⟩,⟨⟨Z1122,Z7536,Z1122,Z1122⟩,Z2244,Z3708,Z6440⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6456,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1140,(R Z7550 u108 108),Z1140,Z1140⟩,Z2253,Z3759⟩,⟨⟨(R u84 Z187 84),Z6660,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1380,(R u49 Z2531 49),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z512,(R (R Z7194 u16 16) u80 80),Z512,Z512⟩,(R u93 Z1590 93),(R u113 Z2933 113),(R (R Z5446 u39 39) u103 103)⟩,⟨⟨(R Z748 u16 16),(R (R Z7447 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1851,Z3337,Z6218⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6494 u92 92),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1195,(R Z7734 u108 108),Z1195,Z1195⟩,(R u109 Z2322 109),Z3868⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R Z6786 u16 16) u80 80) u108 108),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R (R u29 Z1483 29) u61 61),(R u49 Z2578 49),(R (R Z4833 u8 8) u72 72)⟩,⟨⟨Z550,(R (R Z7303 u16 16) u80 80),Z550,Z550⟩,(R Z1656 u80 80),(R u124 Z3029 124),(R (R Z5664 u39 39) u103 103)⟩,⟨⟨Z929,(R (R (R Z7468 u16 16) u80 80) u108 108),Z929,Z929⟩,(R u38 Z2041 38),Z3458,Z6288⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6546,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1254,(R u45 Z2398 45),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨Z406,(R (R Z6932 u16 16) u80 80),Z406,Z406⟩,(R u93 Z1499 93),(R (R Z2652 u20 20) u60 60),(R (R Z4867 u8 8) u72 72)⟩,⟨⟨Z569,(R (R Z7398 u16 16) u80 80),Z569,Z569⟩,Z1799,(R u124 (R (R Z3103 u92 92) u108 108) 124),Z6054⟩,⟨⟨(R u84 Z1018 84),Z7492,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2151,Z3528,(R (R (R Z6346 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6588,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1330,(R (R Z2483 u80 80) u108 108),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨Z491,Z7010,Z491,Z491⟩,(R u93 Z1534 93),Z2828,(R (R Z5140 u39 39) u103 103)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z7426 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1827,Z3260,Z6122⟩,⟨⟨(R u93 Z1076 93),(R Z7519 u92 92),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2198,Z3620,Z6412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6464,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1145,Z7589,Z1145,Z1145⟩,(R Z2265 u60 60),Z3793⟩,⟨⟨(R u65 Z226 65),(R Z6676 u54 54),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1408 u92 92),(R u113 Z2551 113),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z524,(R (R (R Z7201 u16 16) u64 64) u80 80),Z524,Z524⟩,(R u93 Z1594 93),(R u62 Z2965 62),Z5458⟩,⟨⟨(R Z772 u80 80),(R (R Z7453 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1860,Z3355,(R Z6252 u92 92)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6504 u92 92),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1199,Z7746,Z1199,Z1199⟩,(R u109 Z2326 109),Z3876⟩,⟨⟨Z300,(R Z6830 u92 92),Z300,Z300⟩,(R u93 Z1487 93),(R u49 Z2589 49),(R (R (R (R Z4841 u8 8) u39 39) u72 72) u103 103)⟩,⟨⟨Z556,(R Z7309 u92 92),Z556,Z556⟩,(R u38 Z1723 38),(R u124 Z3034 124),(R (R Z5726 u39 39) u103 103)⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),Z3488,(R (R (R Z6308 u16 16) u80 80) u92 92)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6558,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u93 Z1287 93),(R u109 Z2420 109),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u65 Z452 65),(R Z6948 u92 92),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u62 (R u29 Z1504 29) 62),(R u124 (R u84 Z2669 84) 124),(R (R (R (R Z4882 u8 8) u39 39) u72 72) u103 103)⟩,⟨⟨Z579,(R (R Z7403 u16 16) u80 80),Z579,Z579⟩,(R (R Z1814 u97 97) u103 103),(R u109 (R u93 Z3151 93) 109),Z6070⟩,⟨⟨(R u84 Z1025 84),Z7498,(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z2170,Z3572,Z6362⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z6604 u108 108),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,Z1352,(R u49 Z2490 49),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨Z498,(R (R Z7074 u16 16) u80 80),Z498,Z498⟩,(R u29 Z1556 29),(R (R Z2836 u103 103) u120 120),Z5210⟩,⟨⟨Z671,(R (R (R Z7433 u16 16) u64 64) u80 80),Z671,Z671⟩,Z1831,(R u124 Z3297 124),(R Z6142 u108 108)⟩,⟨⟨(R u93 Z1088 93),(R Z7524 u108 108),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2235,Z3642,Z6420⟩⟩⟩,⟨⟨⟨⟨Z35,Z6472,Z35,Z35⟩,⟨Z1154,(R Z7679 u54 54),Z1154,Z1154⟩,(R u109 Z2314 109),Z3823⟩,⟨⟨Z244,(R (R Z6749 u16 16) u80 80),Z244,Z244⟩,Z1414,(R u113 Z2555 113),(R (R Z4820 u8 8) u72 72)⟩,⟨⟨Z541,Z7213,Z541,Z541⟩,(R (R Z1629 u16 16) u64 64),(R u124 Z2987 124),Z5493⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,(R Z1868 u108 108),Z3385,Z6262⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6518 u92 92),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 Z1205 56),(R Z7769 u108 108),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u109 Z2362 109),Z3880⟩,⟨⟨Z340,Z6848,Z340,Z340⟩,(R u93 Z1491 93),(R u113 Z2603 113),(R (R Z4849 u8 8) u72 72)⟩,⟨⟨Z560,Z7314,Z560,Z560⟩,(R (R Z1760 u97 97) u102 102),Z3044,(R (R Z5827 u39 39) u103 103)⟩,⟨⟨(R u84 Z968 84),(R (R (R Z7479 u16 16) u54 54) u80 80),(R u84 Z968 84),(R u84 Z968 84)⟩,(R u45 Z2084 45),Z3496,(R (R Z6320 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6570,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1307,(R (R Z2456 u46 46) u64 64),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z471,Z6953,Z471,Z471⟩,(R u29 Z1508 29),(R u113 Z2719 113),(R (R Z4971 u39 39) u103 103)⟩,⟨⟨Z593,(R (R Z7408 u16 16) u80 80),Z593,Z593⟩,Z1819,(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),Z6094⟩,⟨⟨(R u84 Z1034 84),Z7509,(R u84 Z1034 84),(R u84 Z1034 84)⟩,Z2182,Z3591,Z6378⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z6624,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,(R Z1356 u92 92),(R u113 Z2511 113),(R (R Z4779 u8 8) u72 72)⟩,⟨⟨Z503,Z7085,Z503,Z503⟩,(R u29 Z1566 29),(R u56 Z2846 56),Z5235⟩,⟨⟨Z714,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),Z714,Z714⟩,Z1835,Z3317,(R (R Z6174 u16 16) u80 80)⟩,⟨⟨Z1116,(R Z7532 u108 108),Z1116,Z1116⟩,(R Z2239 u108 108),Z3649,(R Z6432 u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6484,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1172,(R Z7697 u92 92),Z1172,Z1172⟩,(R u109 Z2318 109),Z3854⟩,⟨⟨(R u38 Z267 38),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u38 Z267 38),(R u38 Z267 38)⟩,(R (R Z1437 u20 20) u60 60),Z2574,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z545,(R (R Z7298 u16 16) u80 80),Z545,Z545⟩,Z1641,Z3018,(R (R Z5561 u39 39) u103 103)⟩,⟨⟨(R u84 Z921 84),(R (R Z7464 u16 16) u80 80),(R u84 Z921 84),(R u84 Z921 84)⟩,(R (R (R Z1920 u97 97) u102 102) u103 103),Z3452,Z6272⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6536,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1229,(R (R Z7798 u54 54) u108 108),Z1229,Z1229⟩,(R u45 Z2385 45),Z3886⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6857,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u93 Z1495 93),(R u113 Z2614 113),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z564,Z7322,Z564,Z564⟩,Z1765,(R u124 Z3089 124),Z6038⟩,⟨⟨Z979,(R (R Z7486 u16 16) u80 80),Z979,Z979⟩,(R u109 Z2122 109),Z3503,(R (R (R Z6332 u16 16) u54 54) u80 80)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6578,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1321,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨Z483,Z6957,Z483,Z483⟩,(R u93 Z1528 93),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z5094 u39 39) u103 103)⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z7415 u16 16) u80 80),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,Z1823,Z3242,Z6108⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R Z7513 u92 92),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,(R Z2186 u108 108),Z3614,Z6402⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z6640 u108 108),(R u84 Z177 84),(R u84 Z177 84)⟩,Z1360,(R u49 Z2524 49),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z507,(R (R Z7189 u16 16) u80 80),Z507,Z507⟩,(R u93 Z1580 93),(R (R u56 (R Z2864 u54 54) 56) u64 64),Z5261⟩,⟨⟨(R Z721 u80 80),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R Z721 u80 80),(R Z721 u80 80)⟩,Z1845,Z3323,Z6188⟩,⟨⟨Z1132,Z7537,Z1132,Z1132⟩,Z2246,Z3710,Z6442⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6458,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1142,(R Z7558 u54 54),Z1142,Z1142⟩,Z2255,Z3762⟩,⟨⟨(R Z189 u72 72),Z6662,(R Z189 u72 72),(R Z189 u72 72)⟩,Z1383,(R u49 Z2532 49),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z518,(R (R (R Z7195 u16 16) u80 80) u108 108),Z518,Z518⟩,(R u93 Z1591 93),(R u113 Z2939 113),Z5447⟩,⟨⟨Z767,(R (R (R Z7448 u16 16) u54 54) u80 80),Z767,Z767⟩,Z1854,Z3339,Z6242⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6496 u92 92),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1196,(R Z7741 u108 108),Z1196,Z1196⟩,(R u109 Z2323 109),Z3873⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z6787 u16 16) u80 80),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,(R u93 Z1484 93),(R u49 Z2579 49),(R (R Z4837 u8 8) u72 72)⟩,⟨⟨Z551,(R (R Z7305 u16 16) u80 80),Z551,Z551⟩,(R (R Z1657 u80 80) u92 92),(R u124 Z3030 124),(R (R Z5709 u39 39) u103 103)⟩,⟨⟨(R Z934 u81 81),(R (R (R (R Z7469 u16 16) u54 54) u80 80) u108 108),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u56 (R u38 Z2042 38) 56),Z3460,(R (R Z6294 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6552 u54 54),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u29 Z1255 29),(R u109 Z2409 109),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z6941 u16 16) u54 54) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u29 Z1501 29),(R u124 Z2662 124),(R (R (R (R Z4876 u8 8) u39 39) u72 72) u103 103)⟩,⟨⟨Z573,(R (R Z7399 u16 16) u80 80),Z573,Z573⟩,Z1800,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z6058 u92 92)⟩,⟨⟨(R u84 Z1019 84),(R Z7494 u108 108),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2152,Z3531,(R (R (R Z6348 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6594,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1341,(R (R Z2484 u80 80) u108 108),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨Z492,(R Z7011 u54 54),Z492,Z492⟩,Z1553,Z2831,(R (R Z5171 u39 39) u103 103)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1828,Z3261,Z6130⟩,⟨⟨(R u93 Z1077 93),(R Z7520 u92 92),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2199,Z3633,Z6414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6466 u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,(R Z7590 u108 108),Z1146,Z1146⟩,(R Z2266 u60 60),Z3794⟩,⟨⟨(R u65 Z227 65),(R Z6680 u54 54),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1409 u92 92),(R u113 Z2552 113),(R (R Z4816 u8 8) u72 72)⟩,⟨⟨Z531,Z7202,Z531,Z531⟩,(R u93 Z1595 93),(R u124 Z2975 124),Z5463⟩,⟨⟨(R Z773 u80 80),(R (R (R Z7454 u16 16) u80 80) u108 108),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1863,Z3357,Z6254⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6506 u92 92) u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1200,(R Z7748 u108 108),Z1200,Z1200⟩,(R u109 Z2328 109),Z3877⟩,⟨⟨(R Z321 u8 8),Z6840,(R Z321 u8 8),(R Z321 u8 8)⟩,(R u93 Z1488 93),(R u49 Z2590 49),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨Z557,Z7310,Z557,Z557⟩,(R Z1736 u33 33),(R u124 Z3035 124),(R (R Z5731 u39 39) u103 103)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R (R Z7474 u16 16) u54 54) u80 80),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),Z3489,(R (R Z6310 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6560,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u93 Z1292 93),(R u109 Z2421 109),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z455,Z6949,Z455,Z455⟩,(R u29 Z1505 29),(R u124 (R u84 Z2674 84) 124),(R (R Z4884 u8 8) u72 72)⟩,⟨⟨Z580,(R (R (R Z7404 u16 16) u80 80) u108 108),Z580,Z580⟩,(R Z1815 u97 97),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R Z6074 u108 108)⟩,⟨⟨(R u84 Z1027 84),Z7499,(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z2171,Z3582,Z6366⟩⟩,⟨⟨⟨(R Z163 u8 8),Z6606,(R Z163 u8 8),(R Z163 u8 8)⟩,Z1353,(R u113 Z2506 113),(R (R Z4774 u8 8) u72 72)⟩,⟨⟨Z499,(R (R Z7080 u16 16) u80 80),Z499,Z499⟩,(R u29 Z1557 29),(R (R Z2837 u103 103) u120 120),Z5211⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R (R Z7434 u16 16) u80 80) u92 92),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,Z1832,Z3300,Z6146⟩,⟨⟨Z1095,Z7528,Z1095,Z1095⟩,(R Z2236 u108 108),Z3644,(R Z6424 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6476 u54 54),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1155,(R Z7688 u92 92),Z1155,Z1155⟩,(R u109 Z2315 109),Z3827⟩,⟨⟨Z247,(R (R Z6764 u16 16) u80 80),Z247,Z247⟩,Z1416,(R u113 Z2556 113),(R (R Z4821 u8 8) u72 72)⟩,⟨⟨Z542,(R Z7233 u54 54),Z542,Z542⟩,(R (R Z1630 u16 16) u64 64),(R u124 Z2988 124),Z5498⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R (R Z7461 u16 16) u80 80) u108 108),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,(R Z1869 u108 108),Z3417,(R Z6266 u108 108)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6520 u92 92),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u56 Z1210 56),Z7770,(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R (R Z2381 u102 102) u126 126),Z3881⟩,⟨⟨Z343,(R Z6849 u108 108),Z343,Z343⟩,(R u93 Z1492 93),(R u113 Z2604 113),(R (R (R (R Z4851 u8 8) u39 39) u72 72) u103 103)⟩,⟨⟨Z561,Z7317,Z561,Z561⟩,(R (R Z1761 u97 97) u102 102),Z3051,(R (R Z5970 u16 16) u80 80)⟩,⟨⟨(R u84 Z969 84),(R (R (R Z7481 u16 16) u54 54) u80 80),(R u84 Z969 84),(R u84 Z969 84)⟩,(R u109 Z2110 109),Z3498,(R (R Z6326 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6572,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1309,(R (R Z2457 u16 16) u46 46),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z472,(R Z6954 u54 54),Z472,Z472⟩,(R u62 (R u29 Z1509 29) 62),Z2731,Z4996⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z7409 u16 16) u80 80),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1820,(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R Z6098 u64 64)⟩,⟨⟨(R (R u84 Z1036 84) u92 92),Z7510,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,(R Z2183 u108 108),Z3594,Z6386⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z6630 u108 108),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,(R Z1357 u92 92),(R u113 Z2512 113),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨Z504,Z7086,Z504,Z504⟩,(R u29 Z1567 29),(R u56 Z2847 56),Z5247⟩,⟨⟨(R Z718 u80 80),(R (R (R Z7438 u16 16) u80 80) u92 92),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1836,Z3319,Z6178⟩,⟨⟨(R Z1117 u54 54),Z7533,(R Z1117 u54 54),(R Z1117 u54 54)⟩,(R Z2240 u108 108),Z3651,Z6434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6486,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1181,(R (R Z7698 u92 92) u108 108),Z1181,Z1181⟩,(R u109 Z2319 109),Z3857⟩,⟨⟨Z281,(R (R Z6783 u16 16) u80 80),Z281,Z281⟩,(R (R Z1439 u20 20) u60 60),Z2575,(R (R Z4828 u8 8) u72 72)⟩,⟨⟨Z546,(R (R Z7299 u16 16) u80 80),Z546,Z546⟩,(R (R Z1653 u80 80) u92 92),(R Z3023 u60 60),(R (R Z5600 u39 39) u103 103)⟩,⟨⟨(R u84 Z924 84),(R (R Z7465 u16 16) u80 80),(R u84 Z924 84),(R u84 Z924 84)⟩,(R u38 Z1937 38),Z3454,(R Z6276 u54 54)⟩⟩,⟨⟨⟨Z88,Z6538,Z88,Z88⟩,(R u84 Z1232 84),(R u45 Z2386 45),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z6863 u108 108),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,(R u93 Z1496 93),(R u113 Z2615 113),(R (R (R (R Z4860 u8 8) u39 39) u72 72) u103 103)⟩,⟨⟨Z565,(R Z7344 u92 92),Z565,Z565⟩,(R (R Z1788 u33 33) u39 39),(R u124 (R Z3099 u108 108) 124),(R (R Z6042 u16 16) u80 80)⟩,⟨⟨Z980,(R (R (R Z7488 u16 16) u64 64) u80 80),Z980,Z980⟩,(R Z2133 u97 97),Z3505,(R (R Z6341 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6580,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1322,Z2469,(R (R (R (R Z4760 u8 8) u39 39) u72 72) u103 103)⟩,⟨⟨Z486,Z6974,Z486,Z486⟩,(R u93 Z1529 93),(R (R (R Z2786 u102 102) u120 120) u126 126),Z5095⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z7416 u16 16) u80 80) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,Z1824,Z3245,Z6114⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(R (R Z7515 u92 92) u108 108),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,(R Z2188 u108 108),Z3615,Z6404⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z6642 u108 108),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1368,(R u49 Z2525 49),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z508,(R (R Z7190 u16 16) u80 80),Z508,Z508⟩,(R u93 Z1581 93),(R u49 Z2895 49),(R (R Z5285 u39 39) u103 103)⟩,⟨⟨Z722,(R (R Z7444 u16 16) u80 80),Z722,Z722⟩,Z1847,Z3325,Z6194⟩,⟨⟨Z1133,(R Z7538 u64 64),Z1133,Z1133⟩,Z2247,Z3729,Z6444⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6460,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1143,(R Z7559 u54 54),Z1143,Z1143⟩,Z2260,Z3763⟩,⟨⟨(R u1 Z195 1),Z6666,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1406,(R u113 Z2549 113),(R (R Z4813 u8 8) u72 72)⟩,⟨⟨Z519,(R (R Z7196 u16 16) u80 80),Z519,Z519⟩,(R u93 Z1592 93),Z2942,Z5454⟩,⟨⟨Z768,(R (R Z7451 u16 16) u80 80),Z768,Z768⟩,Z1856,Z3351,Z6246⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6498 u92 92),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1197,Z7742,Z1197,Z1197⟩,(R u109 Z2324 109),Z3874⟩,⟨⟨(R Z298 u102 102),(R (R Z6791 u16 16) u80 80),(R Z298 u102 102),(R Z298 u102 102)⟩,(R u93 Z1485 93),(R u49 Z2587 49),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z554,(R (R (R Z7306 u16 16) u64 64) u80 80),Z554,Z554⟩,(R (R Z1658 u80 80) u92 92),(R u124 Z3031 124),Z5710⟩,⟨⟨Z936,(R (R (R Z7470 u16 16) u80 80) u108 108),Z936,Z936⟩,(R u56 (R u38 Z2044 38) 56),Z3462,(R (R Z6300 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6554,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u93 Z1281 93),(R u109 Z2411 109),(R (R Z4741 u8 8) u72 72)⟩,⟨⟨(R u65 Z434 65),(R (R Z6944 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1502 29),(R u124 (R u84 Z2663 84) 124),(R (R (R (R Z4877 u8 8) u39 39) u72 72) u103 103)⟩,⟨⟨Z574,(R (R Z7401 u16 16) u80 80),Z574,Z574⟩,Z1811,(R u109 (R u93 Z3147 93) 109),Z6062⟩,⟨⟨(R u84 Z1021 84),Z7495,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2156,Z3540,Z6354⟩⟩,⟨⟨⟨Z139,Z6596,Z139,Z139⟩,Z1343,(R (R Z2486 u80 80) u108 108),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨Z496,(R (R Z7030 u54 54) u64 64),Z496,Z496⟩,(R u29 Z1554 29),(R (R Z2834 u103 103) u120 120),Z5177⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z7429 u16 16) u54 54) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1829,Z3263,Z6134⟩,⟨⟨(R u93 Z1082 93),(R (R Z7521 u64 64) u92 92),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2209,Z3639,Z6416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6468 u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1147,(R Z7662 u54 54),Z1147,Z1147⟩,(R u45 Z2302 45),Z3797⟩,⟨⟨(R u65 Z232 65),Z6692,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1410 u92 92),(R u113 Z2553 113),(R (R (R (R Z4818 u8 8) u39 39) u72 72) u103 103)⟩,⟨⟨Z536,(R Z7204 u92 92),Z536,Z536⟩,Z1606,(R u124 Z2976 124),Z5472⟩,⟨⟨(R Z774 u80 80),(R (R Z7455 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z1865 u108 108),Z3359,Z6258⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6512 u92 92),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1201,(R (R Z7749 u54 54) u108 108),Z1201,Z1201⟩,(R u109 Z2356 109),Z3878⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z6841 u108 108),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,(R u93 Z1489 93),(R u49 Z2591 49),(R (R Z4844 u8 8) u72 72)⟩,⟨⟨Z558,Z7311,Z558,Z558⟩,Z1753,Z3038,Z5742⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z7477 u16 16) u80 80),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),Z3493,(R (R Z6314 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6564,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u93 Z1293 93),(R u109 Z2424 109),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨Z459,Z6950,Z459,Z459⟩,(R u29 Z1506 29),(R u113 Z2708 113),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z581,(R (R Z7405 u16 16) u80 80),Z581,Z581⟩,(R (R Z1817 u97 97) u103 103),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),Z6078⟩,⟨⟨(R u84 Z1028 84),(R Z7500 u64 64),(R u84 Z1028 84),(R u84 Z1028 84)⟩,Z2179,Z3585,Z6368⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z6614,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,(R Z1354 u92 92),(R u113 Z2507 113),(R (R (R (R Z4776 u8 8) u39 39) u72 72) u103 103)⟩,⟨⟨Z501,Z7082,Z501,Z501⟩,(R u29 Z1564 29),(R (R Z2838 u103 103) u120 120),Z5221⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R (R Z7435 u16 16) u80 80) u92 92),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,Z1833,(R u124 Z3309 124),Z6154⟩,⟨⟨Z1101,Z7529,Z1101,Z1101⟩,(R Z2237 u108 108),Z3645,Z6426⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6478,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1158,(R Z7689 u92 92),Z1158,Z1158⟩,(R u109 Z2316 109),Z3830⟩,⟨⟨Z264,Z6770,Z264,Z264⟩,Z1419,(R u113 Z2557 113),(R (R Z4825 u8 8) u72 72)⟩,⟨⟨Z543,(R (R Z7293 u16 16) u80 80),Z543,Z543⟩,(R (R Z1631 u16 16) u64 64),(R Z2997 u126 126),(R (R Z5513 u39 39) u103 103)⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z7462 u16 16) u80 80),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,(R Z1870 u108 108),Z3427,(R Z6268 u108 108)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6528 u92 92),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1216 56),(R Z7776 u108 108),(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2382,Z3882⟩,⟨⟨(R Z347 u72 72),Z6850,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u93 Z1493 93),(R u113 Z2612 113),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z562,Z7318,Z562,Z562⟩,(R Z1762 u97 97),(R u124 Z3079 124),(R (R Z5972 u16 16) u80 80)⟩,⟨⟨(R u84 Z970 84),(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),(R u84 Z970 84),(R u84 Z970 84)⟩,(R u109 Z2116 109),Z3500,(R (R Z6328 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6574 u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1311,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z475,Z6955,Z475,Z475⟩,(R u62 (R u29 Z1510 29) 62),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z5035 u39 39) u103 103)⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,Z1821,(R (R Z3234 u61 61) u64 64),Z6102⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R Z7511 u64 64),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,(R Z2184 u108 108),Z3596,Z6390⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z6636 u54 54) u108 108),(R u84 Z175 84),(R u84 Z175 84)⟩,Z1358,(R u113 Z2515 113),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z505,(R Z7088 u108 108),Z505,Z505⟩,(R u29 Z1568 29),(R u56 Z2850 56),Z5257⟩,⟨⟨(R Z719 u80 80),(R (R (R Z7440 u16 16) u80 80) u92 92),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1837,Z3320,Z6184⟩,⟨⟨(R Z1119 u54 54),(R Z7534 u54 54),(R Z1119 u54 54),(R Z1119 u54 54)⟩,Z2243,Z3675,Z6436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6488,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1184,(R (R Z7705 u92 92) u108 108),Z1184,Z1184⟩,(R u109 Z2320 109),Z3861⟩,⟨⟨Z290,(R (R Z6784 u16 16) u80 80),Z290,Z290⟩,(R u29 Z1468 29),(R u49 Z2576 49),(R (R (R (R Z4830 u8 8) u39 39) u72 72) u103 103)⟩,⟨⟨Z547,(R (R (R Z7300 u16 16) u80 80) u108 108),Z547,Z547⟩,(R Z1654 u92 92),(R u124 Z3026 124),Z5653⟩,⟨⟨Z926,(R (R Z7466 u16 16) u80 80),Z926,Z926⟩,(R (R (R u38 Z1950 38) u46 46) u54 54),Z3455,Z6278⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6542 u108 108),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u84 Z1238 84),(R u45 Z2394 45),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z6867 u108 108),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,(R u93 Z1497 93),(R u113 Z2617 113),(R (R Z4861 u8 8) u72 72)⟩,⟨⟨Z567,(R Z7355 u108 108),Z567,Z567⟩,(R Z1789 u33 33),(R u124 (R (R Z3101 u92 92) u108 108) 124),Z6046⟩,⟨⟨(R Z988 u81 81),(R Z7490 u92 92),(R Z988 u81 81),(R Z988 u81 81)⟩,Z2136,Z3506,(R (R Z6342 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6584 u54 54),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1323,Z2475,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z488,Z6993,Z488,Z488⟩,(R u93 Z1531 93),Z2787,Z5101⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z7421 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1825,Z3246,Z6118⟩,⟨⟨(R u29 Z1044 29),(R Z7516 u92 92),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2189,Z3618,(R Z6408 u92 92)⟩⟩,⟨⟨⟨Z182,(R Z6656 u54 54),Z182,Z182⟩,Z1369,(R u49 Z2526 49),(R (R Z4803 u8 8) u72 72)⟩,⟨⟨Z509,(R (R (R Z7191 u16 16) u80 80) u92 92),Z509,Z509⟩,(R u93 Z1582 93),(R u113 Z2921 113),(R (R Z5435 u39 39) u103 103)⟩,⟨⟨Z724,(R (R Z7445 u16 16) u80 80),Z724,Z724⟩,Z1848,Z3328,Z6198⟩,⟨⟨Z1134,(R Z7546 u108 108),Z1134,Z1134⟩,Z2249,Z3756,(R Z6452 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17919 ok17919)
