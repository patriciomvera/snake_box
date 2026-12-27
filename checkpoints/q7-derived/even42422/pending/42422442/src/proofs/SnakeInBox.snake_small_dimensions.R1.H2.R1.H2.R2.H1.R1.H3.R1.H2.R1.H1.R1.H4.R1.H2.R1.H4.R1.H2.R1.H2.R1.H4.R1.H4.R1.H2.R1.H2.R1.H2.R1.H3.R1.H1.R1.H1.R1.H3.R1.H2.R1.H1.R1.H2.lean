import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s20595 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 112160387203096) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307602444) (lf 828753599156125734) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040730827) (lf 1044953874094161990) (lf 16040730827) (lf 16040730827)) (lf 1108019665060905138)) (node (node (lf 112710479093893) (lf 10603790366) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751783085) (lf 7305739390291907379208) (lf 106114751783085) (lf 106114751783085)) (lf 119311441748167) (lf 3473693)) (node (node (lf 7822230218758660702340) (lf 864790088797044788) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516123) (lf 127553416003606) (lf 516123) (lf 516123)) (lf 123709890961617) (lf 3473761)) (node (node (lf 87421510402190) (lf 10402988040) (lf 87421510402190) (lf 87421510402190)) (node (lf 46734412161093) (lf 135253889826896) (lf 46734412161093) (lf 46734412161093)) (lf 1071986469458493610) (lf 13087703092))) (node (node (node (lf 4630585349) (lf 8264916049926136627228) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 118760410406980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 62127843418185) (lf 2023639)) (node (node (lf 11745222791) (lf 7084360466799689891884) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 1044953869933412360) (lf 64324987297813) (lf 64324987297813)) (lf 119311441764505) (lf 3359023)) (node (node (lf 711652314142883974) (lf 131953475846196) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362575925) (lf 91270471270436) (lf 4362575925) (lf 4362575925)) (lf 1892547) (lf 3482023)) (node (node (lf 810742502000967812) (lf 882790748511567884) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736550504384708614) (lf 8560036937906308562980) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8855504637150434525356) (lf 131954482479176))) (node (node (node (lf 9597689991) (lf 10469572636) (lf 9597689991) (lf 9597689991)) (node (lf 97318524477583) (lf 7674521149379438624776) (lf 97318524477583) (lf 97318524477583)) (lf 14430150867) (lf 134155989614776)) (node (node (lf 1225023082331226120) (lf 1080958476085690412) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 31339772698647) (lf 972874285930905612) (lf 31339772698647) (lf 31339772698647)) (lf 1007699) (lf 3408193)) (node (node (lf 119307280507029) (lf 918839882200711232) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592287) (lf 11141120038) (lf 4362592287) (lf 4362592287)) (lf 16443613413) (lf 1080947480969371672)) (node (node (lf 3825606695) (lf 891797948303196180) (lf 3825606695) (lf 3825606695)) (node (lf 1679563) (lf 8560118003799113007142) (lf 1679563) (lf 1679563)) (lf 1958063) (lf 15033720928))) (node (node (node (lf 83572078723204) (lf 783713200205316126) (lf 83572078723204) (lf 83572078723204)) (node (lf 62125695688749) (lf 9127854088) (lf 62125695688749) (lf 62125695688749)) (lf 134705007206597) (lf 3375377)) (node (node (lf 83418980840614172431630340) (lf 1080959575597170734) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543157) (lf 108861583835156) (lf 4362543157) (lf 4362543157)) (lf 15101305045) (lf 3490125)) (node (node (lf 10478020865789331144716) (lf 1080980466318344264) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115691389105) (lf 108864805060676) (lf 106115691389105) (lf 106115691389105)) (lf 15638257863) (lf 10940039198)) (node (node (lf 10920940896786848186376) (lf 1769627) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 112713566560397) (lf 972891881070002232) (lf 112713566560397) (lf 112713566560397)) (lf 132507057856721) (lf 8855220865286147522584)))) (node (node (node (node (lf 1335429) (lf 8855446045267516456984) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 1062940781927301158) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730767) (lf 1062963869859545168) (lf 16040730767) (lf 16040730767)) (lf 1675403389523623988)) (node (node (lf 918828891447050372) (lf 8265105202209998159902) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105564995961004) (lf 8707691939896383438856) (lf 105564995961004) (lf 105564995961004)) (lf 119311441649815) (lf 3440927)) (node (node (lf 30238650343447) (lf 12080037940) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564861) (lf 10067378198) (lf 1564861) (lf 1564861)) (lf 15101296848) (lf 3260771)) (node (node (lf 319523) (lf 828747552714588168) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 16510550134) (lf 125908377247941) (lf 125908377247941)) (lf 110016382146554406048989228) (lf 1335350))) (node (node (node (lf 9463472261) (lf 95667980976156) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060967) (lf 1044949473161969744) (lf 61026184060967) (lf 61026184060967)) (lf 7583965261) (lf 16577896633)) (node (node (lf 3288457229) (lf 98967589650476) (lf 3288457229) (lf 3288457229)) (node (lf 103916265447589) (lf 78074720927756) (lf 103916265447589) (lf 103916265447589)) (lf 15101272277) (lf 3506479)) (node (node (lf 963857191877664902) (lf 1008911876090232886) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094074909) (lf 114360215797796) (lf 4094074909) (lf 4094074909)) (lf 1925283) (lf 3309941)) (node (node (lf 3691372583) (lf 1062934733606715404) (lf 3691372583) (lf 3691372583)) (node (lf 44535120453701) (lf 8560081973902582349860) (lf 44535120453701) (lf 44535120453701)) (lf 1957999) (lf 954875284275494988))) (node (node (node (lf 10134610055) (lf 117658213859356) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971407) (lf 91268592222216) (lf 131403384971407) (lf 131403384971407)) (lf 14430134419) (lf 16510730430)) (node (node (lf 10134659219) (lf 8855355984270085161004) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 101164599672846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1810587) (lf 3522881)) (node (node (lf 119309428007049) (lf 8855355995265201438784) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575599) (lf 127555160834096) (lf 12953575599) (lf 12953575599)) (lf 16443547813) (lf 774708756574732316)) (node (node (lf 7046897703) (lf 936833944711200790) (lf 7046897703) (lf 7046897703)) (node (lf 1663115) (lf 7305739412282139934768) (lf 1663115) (lf 1663115)) (lf 70926084202601) (lf 16107724912))) (node (node (node (lf 10201669764) (lf 95668115193886) (lf 10201669764) (lf 10201669764)) (node (lf 4362477615) (lf 972867688592605192) (lf 4362477615) (lf 4362477615)) (lf 8117540287063797563540) (lf 3490065)) (node (node (lf 117110136283283) (lf 8855301942174068244526) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288703129) (lf 129752305074196) (lf 106115288703129) (lf 106115288703129)) (lf 14832803997) (lf 3359063)) (node (node (lf 121508719730837) (lf 16107044936) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115624304816) (lf 129755526299716) (lf 106115624304816) (lf 106115624304816)) (lf 16577781959) (lf 878297596391964716)) (node (node (lf 11611234443) (lf 16510050422) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301325) (lf 1098997068683182136) (lf 121510062301325) (lf 121510062301325)) (lf 1085498367919587536) (lf 810731500642664472)))) (node (node (node (node (lf 1335431) (lf 711654506655629340) (lf 1335431) (lf 1335431)) (node (lf 103915728511117) (lf 118759068229680) (lf 103915728511117) (lf 103915728511117)) (lf 16040648847) (lf 16443547829)) (node (node (lf 3154239499) (lf 131951999451166) (lf 3154239499) (lf 3154239499)) (node (lf 131954281685164) (lf 8560172030501967134728) (lf 131954281685164) (lf 131954281685164)) (lf 135804116066455) (lf 3326245)) (node (node (lf 84023517546404981246148614) (lf 1080962874132201524) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564851) (lf 7674728322658879438870) (lf 1564851) (lf 1564851)) (lf 106994141370981130044981282) (lf 3178861)) (node (node (lf 1466531) (lf 118757658787848) (lf 1466531) (lf 1466531)) (node (lf 954875284410613892) (lf 15570305128) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507057873069) (lf 954868679756480547))) (node (node (node (lf 10000375941) (lf 98966515908636) (lf 10000375941) (lf 10000375941)) (node (lf 91276186993368266130636814) (lf 7674476113383164837896) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 7584096337) (lf 16443580633)) (node (node (lf 5436219407) (lf 11543167020) (lf 5436219407) (lf 5436219407)) (node (lf 134702322458773) (lf 101164465455116) (lf 134702322458773) (lf 134702322458773)) (lf 1008925627905638552) (lf 3473719)) (node (node (lf 31337759301653) (lf 13690830902) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559197) (lf 11006902308) (lf 12953559197) (lf 12953559197)) (lf 1876069) (lf 3187075)) (node (node (lf 126455515504802) (lf 747682759824424974) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535120453641) (lf 1062968270321975332) (lf 44535120453641) (lf 44535120453641)) (lf 16175194343) (lf 13691805772))) (node (node (node (lf 13355901063) (lf 6641602572536254922782) (lf 13355901063) (lf 13355901063)) (node (lf 8781442908838841073806) (lf 108860778528776) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12544200348022960848916) (lf 70926084087873)) (node (node (lf 14161207443) (lf 117659287601196) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 9530507278) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 120960373571738) (lf 3293509)) (node (node (lf 972878684850651272) (lf 116561118134336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564847) (lf 108863999754296) (lf 1564847) (lf 1564847)) (lf 7449944167) (lf 918841536836894748)) (node (node (lf 7046832165) (lf 11811553307) (lf 7046832165) (lf 7046832165)) (node (lf 59928820162573) (lf 1098997068146311216) (lf 59928820162573) (lf 59928820162573)) (lf 62129722499121) (lf 8264852997332330070040))) (node (node (node (lf 1155085) (lf 1008893184392478750) (lf 1155085) (lf 1155085)) (node (lf 401453) (lf 6789149491433807593480) (lf 401453) (lf 401453)) (lf 9003002018649834291348) (lf 3277079)) (node (node (lf 99516071190661) (lf 1080959575597318190) (lf 99516071190661) (lf 99516071190661)) (node (lf 105565532881048) (lf 972878684514353172) (lf 105565532881048) (lf 105565532881048)) (lf 6376054815) (lf 3490135)) (node (node (lf 990895282651873420) (lf 131955086458956) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 581699) (lf 14497136710) (lf 581699) (lf 581699)) (lf 7584161865) (lf 1080971124496269356)) (node (node (lf 1417261) (lf 828752501791981604) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 8560181070686570725444) (lf 130305886822541) (lf 130305886822541)) (lf 1085498367650955440) (lf 10200989720)))) (node (node (node (node (lf 1597579) (lf 86871887822876) (lf 1597579) (lf 1597579)) (node (lf 6936768500368374268044) (lf 1071953478740197424) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 130855843971214) (lf 1684411689229664310)) (node (node (lf 10671480971) (lf 8264925065921484406828) (lf 10671480971) (lf 10671480971)) (node (lf 1089970077883973778) (lf 8560181037701221892104) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1108004270018969750) (lf 3440941)) (node (node (lf 118208171548823) (lf 116560312827956) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466523) (lf 8560181045397803286550) (lf 1466523) (lf 1466523)) (lf 1876163) (lf 3342701)) (node (node (lf 55528894341157) (lf 738675560435449868) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 16509829238) (lf 1630279) (lf 1630279)) (lf 132507057627309) (lf 12885450816))) (node (node (node (lf 13221666949) (lf 8855301932278463594524) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122137102) (lf 7674512142180183867400) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 132506252353741) (lf 135256306680024)) (node (node (lf 5436219401) (lf 8265006130714777223212) (lf 5436219401) (lf 5436219401)) (node (lf 9002839869819446395028) (lf 129751768203276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1007709) (lf 3391803)) (node (node (lf 1261038683667218440) (lf 14362001462) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 864795044384964764) (lf 114360350015526) (lf 864795044384964764) (lf 864795044384964764)) (lf 15906709733) (lf 878297595049787416)) (node (node (lf 3288653861) (lf 1071941932995690510) (lf 3288653861) (lf 3288653861)) (node (lf 57729259970569) (lf 972874287675736102) (lf 57729259970569) (lf 57729259970569)) (lf 16175194287) (lf 1080981565829988419))) (node (node (node (lf 4899151881) (lf 7527046288075924013086) (lf 4899151881) (lf 4899151881)) (node (lf 1450033) (lf 129751499767816) (lf 1450033) (lf 1450033)) (lf 134704470319301) (lf 3482023)) (node (node (lf 29139004497941) (lf 8855247898978539700270) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 7674521155976508391444) (lf 31339772813337) (lf 31339772813337)) (lf 6510321693) (lf 3457353)) (node (node (lf 1286299) (lf 131954281152576) (lf 1286299) (lf 1286299)) (node (lf 11806492703664705601592) (lf 129754720993336) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7986798663) (lf 13087506460)) (node (node (lf 3825606665) (lf 12349038648) (lf 3825606665) (lf 3825606665)) (node (lf 100344827885064449117683724) (lf 8560172056890246201400) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507192107217) (lf 7084324427007554584600))) (node (node (node (lf 42334217805837) (lf 8265006123018195828766) (lf 42334217805837) (lf 42334217805837)) (node (lf 532529) (lf 6789194527430081380360) (lf 532529) (lf 532529)) (lf 12617996332616565440534) (lf 3490073)) (node (node (lf 117108525670533) (lf 116559910174766) (lf 117108525670533) (lf 117108525670533)) (node (lf 499739) (lf 101165136543766) (lf 499739) (lf 499739)) (lf 1585337444088922204) (lf 3318163)) (node (node (lf 10551960965571011592206) (lf 123159664394326) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 13288603718) (lf 1630403) (lf 1630403)) (lf 131957033582820) (lf 963877534318641198)) (node (node (lf 59926403915789) (lf 1044925283906158628) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 1044953873959944260) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443662547) (lf 954846689523990552))))) (node (node (node (node (node (lf 1106053) (lf 116558433779736) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 882796796832153638) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027415695) (lf 1044953874765250640) (lf 14027415695) (lf 14027415695)) (lf 2007157)) (node (node (lf 112711552966797) (lf 7896125284738862252062) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030849709) (lf 7674674271766769500168) (lf 132503030849709) (lf 132503030849709)) (lf 135804250415315) (lf 3490077)) (node (node (lf 7822230220957683957892) (lf 918833285130797108) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1007679) (lf 129752439291926) (lf 1007679) (lf 1007679)) (lf 123709823844560) (lf 3490145)) (node (node (lf 104464276209814) (lf 738675560167014408) (lf 104464276209814) (lf 104464276209814)) (node (lf 97926681079912863791333380) (lf 13959692368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1941613) (lf 105557613084726))) (node (node (node (lf 4630618117) (lf 94568469331996) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 1044942876092203076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5436448841) (lf 16577781975)) (node (node (lf 11745353871) (lf 7527082324569524437036) (lf 11745353871) (lf 11745353871)) (node (lf 93089501971846011145191444) (lf 1062968268442927112) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15101272279) (lf 3408175)) (node (node (lf 7895918115861830975622) (lf 105557948629046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575917) (lf 96768029491236) (lf 4362575917) (lf 4362575917)) (lf 1892515) (lf 3178869)) (node (node (lf 1026919682631049378) (lf 936833944040112140) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503909063) (lf 8707610890496253411364) (lf 15503909063) (lf 15503909063)) (lf 1080994218401956012) (lf 589891))) (node (node (node (lf 10134560903) (lf 7822338307344378200092) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221927) (lf 972859992011096072) (lf 131403519221927) (lf 131403519221927)) (lf 16309199059) (lf 1007731)) (node (node (lf 1225023082331209736) (lf 11543314476) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 65424767508503) (lf 936825696897597452) (lf 65424767508503) (lf 65424767508503)) (lf 104576584825608356753915930) (lf 3440961)) (node (node (lf 101715094462601) (lf 1080969471201968192) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309039) (lf 101166881374256) (lf 4228309039) (lf 4228309039)) (lf 15906676933) (lf 1080971123154092056)) (node (node (lf 3288653833) (lf 936833944576983060) (lf 3288653833) (lf 3288653833)) (node (lf 15772262603) (lf 1044953871946678310) (lf 15772262603) (lf 15772262603)) (lf 1974385) (lf 15033172035))) (node (node (node (lf 9195012228) (lf 7084333437505344225310) (lf 9195012228) (lf 9195012228)) (node (lf 4362477615) (lf 6125057697579801018376) (lf 4362477615) (lf 4362477615)) (lf 121510330671253) (lf 3408145)) (node (node (lf 99516071190675) (lf 11677384750) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953542169) (lf 114359142055956) (lf 35737953542169) (lf 35737953542169)) (lf 15101305037) (lf 3539277)) (node (node (lf 10478164980977407000588) (lf 14227767368) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 869299194305118384) (lf 114362363281476) (lf 869299194305118384) (lf 869299194305118384)) (lf 15638257831) (lf 10603749406)) (node (node (lf 1400875) (lf 15570526312) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 8560226100085774745656) (lf 121510062301381) (lf 121510062301381)) (lf 132507057856689) (lf 95667712540696)))) (node (node (node (node (lf 1597573) (lf 123155503644696) (lf 1597573) (lf 1597573)) (node (lf 103915728511141) (lf 1071947981182058534) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040681671) (lf 1062977069904658536) (lf 16040681671) (lf 16040681671)) (lf 16443662549)) (node (node (lf 918828892453707914) (lf 117658348077086) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131953275027628) (lf 7305793433487435923464) (lf 131953275027628) (lf 131953275027628)) (lf 135804250415255) (lf 3473695)) (node (node (lf 47830836387863) (lf 8265006135112823734324) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548467) (lf 7674674279463350894614) (lf 1548467) (lf 1548467)) (lf 15101264080) (lf 3309923)) (node (node (lf 1351843) (lf 882790748243132424) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 1769600) (lf 117111747289221) (lf 117111747289221)) (lf 13429734148749316948012) (lf 548918))) (node (node (node (lf 10000343173) (lf 810733698457960476) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060943) (lf 1062963871671484496) (lf 61026184060943) (lf 61026184060943)) (lf 62128917192777) (lf 16577798361)) (node (node (lf 5435940877) (lf 864785690750533676) (lf 5435940877) (lf 5435940877)) (node (lf 103916265447573) (lf 90169349013516) (lf 103916265447573) (lf 103916265447573)) (lf 123709622493337) (lf 3424565)) (node (node (lf 963857191810515078) (lf 12885426230) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094009373) (lf 14496858148) (lf 4094009373) (lf 4094009373)) (lf 1990851) (lf 3162487)) (node (node (lf 56628540203047) (lf 1098963530625744908) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 972878685588095012) (lf 57729259987013) (lf 57729259987013)) (lf 13503521126143666995246) (lf 1080976068271767619))) (node (node (node (lf 11208351879) (lf 123155772080156) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 96766150443016) (lf 131403384938639) (lf 131403384938639)) (lf 8929188018558074372242) (lf 2015422)) (node (node (lf 12013707411) (lf 112161729380396) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 114358739402766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1728715) (lf 3547567)) (node (node (lf 972861642219094152) (lf 112163071557696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575583) (lf 135251742343216) (lf 12953575583) (lf 12953575583)) (lf 15369543845) (lf 107212853280796)) (node (node (lf 7046750217) (lf 82471963025430) (lf 7046750217) (lf 7046750217)) (node (lf 1679437) (lf 972878686393401392) (lf 1679437) (lf 1679437)) (lf 70926084202577) (lf 702645109585575960))) (node (node (node (lf 9597722763) (lf 98966650126366) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446959) (lf 8560027915313891016712) (lf 62126769446959) (lf 62126769446959)) (lf 9003002018649834406036) (lf 3522833)) (node (node (lf 86321931657349) (lf 105564793733166) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526453) (lf 135249863294996) (lf 12953526453) (lf 12953526453)) (lf 14832738461) (lf 3408215)) (node (node (lf 846763051944411276) (lf 116561923440716) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115624272048) (lf 135253084520516) (lf 106115624272048) (lf 106115624272048)) (lf 16577781927) (lf 918828892922937388)) (node (node (lf 15772000427) (lf 1269888) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323533) (lf 118759604879416) (lf 130306155323533) (lf 130306155323533)) (lf 1085498367919587504) (lf 98966247473176)))) (node (node (node (node (lf 1597575) (lf 7084261378811794538524) (lf 1597575) (lf 1597575)) (node (lf 130304812916909) (lf 1044931880975925296) (lf 130304812916909) (lf 130304812916909)) (lf 130855844004038) (lf 16443416757)) (node (node (lf 3154239495) (lf 7084333445201925619756) (lf 3154239495) (lf 3154239495)) (node (lf 3691421747) (lf 8707745983091911983112) (lf 3691421747) (lf 3691421747)) (lf 1108004270019068102) (lf 3211559)) (node (node (lf 87421443301523) (lf 12080185396) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564843) (lf 8560172038198548529174) (lf 1564843) (lf 1564843)) (lf 1892581) (lf 3195245)) (node (node (lf 1351717) (lf 1044920334828765192) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 135255768875116) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 130307900154029) (lf 954870336271843392))) (node (node (node (lf 11074117765) (lf 864776894657511452) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122169894) (lf 78074452492296) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15101206733) (lf 16443580601)) (node (node (lf 3288440841) (lf 7527136367765052981292) (lf 3288440841) (lf 3288440841)) (node (lf 6936804533563976614036) (lf 114358605185036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 778333) (lf 3506487)) (node (node (lf 31337759301641) (lf 1080980466318344246) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 96768163708966) (lf 12685058221) (lf 12685058221)) (lf 7047258181) (lf 3219847)) (node (node (lf 1035923583015338118) (lf 792718756098211854) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 118758262702116) (lf 57729259986953) (lf 57729259986953)) (lf 16175194343) (lf 1080980471888609364))) (node (node (node (lf 13356032135) (lf 774706000950558750) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715651726) (lf 114358336749576) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12544308438262509879316) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 8855446056262632734764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 6789194530728616263694) (lf 1515577) (lf 1515577)) (lf 1810525) (lf 3162439)) (node (node (lf 237595) (lf 117660629778496) (lf 237595) (lf 237595)) (node (lf 1564831) (lf 114361557975096) (lf 1564831) (lf 1564831)) (lf 7047274567) (lf 954870333855924252)) (node (node (lf 3825508361) (lf 11812429872) (lf 3825508361) (lf 3825508361)) (node (lf 59928551661581) (lf 7305793459875714990136) (lf 59928551661581) (lf 59928551661581)) (lf 70926084153425) (lf 86871619387416))) (node (node (node (lf 3020136461) (lf 10603642910) (lf 3020136461) (lf 3020136461)) (node (lf 4362477613) (lf 972868788104249352) (lf 4362477613) (lf 4362477613)) (lf 1761367) (lf 3375385)) (node (node (lf 117108257235077) (lf 11677532206) (lf 117108257235077) (lf 117108257235077)) (node (lf 516157) (lf 118757188960276) (lf 516157) (lf 516157)) (lf 1843297) (lf 3539287)) (node (node (lf 8117414155484147122316) (lf 123159530176596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 127556637229126) (lf 614467) (lf 614467)) (lf 13282160193960349040712) (lf 11543273516)) (node (node (lf 26941055082509) (lf 882795697320525860) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 972891881875308612) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1085497268139327664) (lf 7527136356769936703512)))) (node (node (node (node (lf 1335443) (lf 6641602571436743295004) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 882806692436803640) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 130855441318030) (lf 2023667)) (node (node (lf 11745222795) (lf 8855220876281263800364) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 972891877848776712) (lf 1482805) (lf 1482805)) (lf 1108003719927611542) (lf 3457325)) (node (node (lf 118207768879239) (lf 117659824472116) (lf 118207768879239) (lf 118207768879239)) (node (lf 1400987) (lf 8560226081394077073430) (lf 1400987) (lf 1400987)) (lf 1876131) (lf 3162479)) (node (node (lf 88255274414894044026257412) (lf 747682759690207244) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687899719) (lf 6494001601647080685604) (lf 56630687899719) (lf 56630687899719)) (lf 130307497500845) (lf 13087801408))) (node (node (node (lf 13221798021) (lf 105563585773596) (lf 13221798021) (lf 13221798021)) (node (lf 97318524510375) (lf 82472499068936) (lf 97318524510375) (lf 97318524510375)) (lf 131956429430988) (lf 135256306679992)) (node (node (lf 1225005487863463944) (lf 8855301941074556616748) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 9002857884217955877012) (lf 135249326424076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 778315) (lf 3473723)) (node (node (lf 1261038683667202056) (lf 1080987063388209206) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1564735) (lf 14496874534) (lf 1564735) (lf 1564735)) (lf 16443580645) (lf 878307490654584856)) (node (node (lf 3825524773) (lf 738675560972320788) (lf 3825524773) (lf 3825524773)) (node (lf 57729796874249) (lf 8560081975002093977638) (lf 57729796874249) (lf 57729796874249)) (lf 1958123) (lf 14362632278))) (node (node (node (lf 598025) (lf 7822194193255813709854) (lf 598025) (lf 598025)) (node (lf 3288719405) (lf 130851011411976) (lf 3288719405) (lf 3288719405)) (lf 117112149942421) (lf 3514795)) (node (node (lf 46731190542357) (lf 98967723868206) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543159) (lf 96766955749396) (lf 4362543159) (lf 4362543159)) (lf 6241820749) (lf 3539273)) (node (node (lf 1302683) (lf 954875276826345544) (lf 1302683) (lf 1302683)) (node (lf 11806492703664705601584) (lf 130854232637496) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 6912794663) (lf 878297595452440606)) (node (node (lf 7046897713) (lf 13154607172) (lf 7046897713) (lf 7046897713)) (node (lf 100344827939109294114947084) (lf 8707746009480191049784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507192107185) (lf 8855211858086892765208))) (node (node (node (lf 95118293049483) (lf 8855301933377975222302) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583834161) (lf 972874285662470152) (lf 7583834161) (lf 7583834161)) (lf 12618104422856248672278) (lf 3375389)) (node (node (lf 117110136348821) (lf 117659421818926) (lf 117110136348821) (lf 117110136348821)) (node (lf 1007677) (lf 107762206408726) (lf 1007677) (lf 1007677)) (lf 12987084341976450695248) (lf 3375457)) (node (node (lf 10551960982613777399830) (lf 131955757547606) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 14497218640) (lf 1663171) (lf 1663171)) (lf 7449976939) (lf 11678277678)) (node (node (lf 90671650296583557193433100) (lf 1062939682415673380) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854107422429315212) (lf 1062968272469459012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577880275) (lf 1008889885857742872))))) (node (node (node (node (node (lf 1138821) (lf 8265105198911463276568) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 936839992360697894) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730823) (lf 1062968273274765392) (lf 16040730823) (lf 16040730823)) (lf 1675403390463148084)) (node (node (lf 774704907278172292) (lf 112160789856286) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132504104607919) (lf 972878683709046792) (lf 132504104607919) (lf 132504104607919)) (lf 119311441748119) (lf 3359007)) (node (node (lf 7822230220957885309060) (lf 1008905279020384308) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 417835) (lf 134150485868566) (lf 417835) (lf 417835)) (lf 123709823844560) (lf 3514795)) (node (node (lf 104464276209806) (lf 747682759421771784) (lf 104464276209806) (lf 104464276209806)) (node (lf 97926681115941660810297348) (lf 15571026024) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129722712141) (lf 107215269134390))) (node (node (node (lf 4630683653) (lf 7822203199355556839452) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 1062957274601717828) (lf 1433647) (lf 1433647)) (lf 62128917192781) (lf 16577896681)) (node (node (lf 783713206178758790) (lf 7822230229749414133804) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740197) (lf 1108004264716713992) (lf 101716973740197) (lf 101716973740197)) (lf 123709622509721) (lf 3440943)) (node (node (lf 963857191877664914) (lf 918839882200645686) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4362575901) (lf 101166076067876) (lf 4362575901) (lf 4362575901)) (lf 1990891) (lf 3228021)) (node (node (lf 1026915284114751620) (lf 118757658820620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430036103) (lf 6789194542823244169252) (lf 14430036103) (lf 14430036103)) (lf 1067481769849749676) (lf 1597512))) (node (node (node (lf 11208302727) (lf 112160655638556) (lf 11208302727) (lf 11208302727)) (node (lf 105015240155279) (lf 8559964864919107715080) (lf 105015240155279) (lf 105015240155279)) (lf 14295916691) (lf 1007723)) (node (node (lf 1543675923) (lf 7822338316140471222316) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 82472901722126) (lf 30239992635415) (lf 30239992635415)) (lf 1810643) (lf 3473729)) (node (node (lf 119307280507017) (lf 12885491776) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309023) (lf 114361021104176) (lf 4228309023) (lf 4228309023)) (lf 15906676901) (lf 10201096216)) (node (node (lf 7046832167) (lf 1044920335634071572) (lf 7046832167) (lf 7046832167)) (node (lf 13758980235) (lf 1062968270456193062) (lf 13758980235) (lf 13758980235)) (lf 70926084202605) (lf 15033983072))) (node (node (node (lf 83572078723204) (lf 8264925058224903012382) (lf 83572078723204) (lf 83572078723204)) (node (lf 401455) (lf 6493992579054663139336) (lf 401455) (lf 401455)) (lf 134704470204565) (lf 3440913)) (node (node (lf 117108257235091) (lf 864786790799114286) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825639449) (lf 14496727060) (lf 3825639449) (lf 3825639449)) (lf 15101304989) (lf 3391829)) (node (node (lf 10478164998020038606868) (lf 14362001480) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 869299194305118384) (lf 14497120324) (lf 869299194305118384) (lf 869299194305118384)) (lf 16040911047) (lf 13087522846)) (node (node (lf 3154485291) (lf 15838961772) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323589) (lf 8707800052675719594040) (lf 130306155323589) (lf 130306155323589)) (lf 132507057660081) (lf 810731499434704920)))) (node (node (node (node (lf 1138823) (lf 131951596797976) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 828759098861748272) (lf 97318390243469) (lf 97318390243469)) (node (lf 13624729743) (lf 134154915151988) (lf 13624729743) (lf 13624729743)) (lf 16443662517)) (node (node (lf 918828892453707908) (lf 8855446048566051340318) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1080969475564880044) (lf 7674728314962298044424) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 135804116164807) (lf 3490079)) (node (node (lf 47832447000599) (lf 105565196386356) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548459) (lf 972878684648570902) (lf 1548459) (lf 1548459)) (lf 876645) (lf 3178857)) (node (node (lf 1368227) (lf 891797947497889800) (lf 1368227) (lf 1368227)) (node (lf 125908377182341) (lf 129757942218856) (lf 125908377182341) (lf 125908377182341)) (lf 13429734148748914294828) (lf 1597494))) (node (node (node (lf 11074084997) (lf 810733699665920028) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810471) (lf 1062977065811017832) (lf 61026049810471) (lf 61026049810471)) (lf 6510223433) (lf 16577798329)) (node (node (lf 3288457225) (lf 954857684640120876) (lf 3288457225) (lf 3288457225)) (node (lf 101716973625493) (lf 91268860657676) (lf 101716973625493) (lf 101716973625493)) (lf 14564368537) (lf 3359031)) (node (node (lf 1253401) (lf 589878) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 127554355527716) (lf 12953559221) (lf 12953559221)) (lf 1990819) (lf 3252619)) (node (node (lf 88859811120685952352403462) (lf 10403037198) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 8560118002699601379364) (lf 40136939708425) (lf 40136939708425)) (lf 16175194347) (lf 1080976073842098252))) (node (node (node (lf 13355835527) (lf 131951865233436) (lf 13355835527) (lf 13355835527)) (node (lf 7010555477762724118670) (lf 101164197019656) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1744981) (lf 1949886)) (node (node (lf 14161191059) (lf 8265096202707324796972) (lf 14161191059) (lf 14161191059)) (node (lf 93696104703966975552176150) (lf 14496677902) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1728667) (lf 3195205)) (node (node (lf 972878684850667668) (lf 8265096213702441074752) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1581247) (lf 11812208688) (lf 1581247) (lf 1581247)) (lf 9003074085041038983332) (lf 918823944650850332)) (node (node (lf 3825606693) (lf 11007123492) (lf 3825606693) (lf 3825606693)) (node (lf 59928820162629) (lf 8560118009296671146032) (lf 59928820162629) (lf 59928820162629)) (lf 70926084186217) (lf 85772107743256))) (node (node (node (lf 11476787339) (lf 864777994169139230) (lf 11476787339) (lf 11476787339)) (node (lf 7583703087) (lf 8707601867903835865096) (lf 7583703087) (lf 7583703087)) (lf 9002984002601856041108) (lf 3358995)) (node (node (lf 99516339658901) (lf 918829986596061230) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622745) (lf 9933160468) (lf 12416622745) (lf 12416622745)) (lf 6510338135) (lf 3424599)) (node (node (lf 990878240020267148) (lf 117661435084876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115490054320) (lf 13154385988) (lf 106115490054320) (lf 106115490054320)) (lf 15503777959) (lf 918841537910636588)) (node (node (lf 15772016811) (lf 747687708499165220) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629957) (lf 7674737355146901635140) (lf 130306960629957) (lf 130306960629957)) (lf 8892402629997261095088) (lf 864774695634255896)))) (node (node (node (node (lf 1204363) (lf 7526983236581629083676) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 1044931878828441648) (lf 130304007577741) (lf 130304007577741)) (lf 114362766901390) (lf 1103514964915290292)) (node (node (lf 3154370575) (lf 7527055302971760164908) (lf 3154370575) (lf 3154370575)) (node (lf 12148170899) (lf 7674737322161552801800) (lf 12148170899) (lf 12148170899)) (lf 972895731106496662) (lf 3424553)) (node (node (lf 118207768879251) (lf 7822338320538517733428) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564827) (lf 8707745990788493377558) (lf 1564827) (lf 1564827)) (lf 1925349) (lf 3244397)) (node (node (lf 3557138469) (lf 698139315498287116) (lf 3557138469) (lf 3557138469)) (node (lf 1026937276495052932) (lf 135255903092846) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 132507057823949) (lf 963875879145463872))) (node (node (node (lf 13221601413) (lf 10469425180) (lf 13221601413) (lf 13221601413)) (node (lf 91277957880799342247591950) (lf 5534689829625983565832) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 16174948557) (lf 16443449529)) (node (node (lf 5435924489) (lf 7822284272944942678060) (lf 5435924489) (lf 5435924489)) (node (lf 9002857885867424759972) (lf 14496661516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 761939) (lf 3522871)) (node (node (lf 31337759285257) (lf 14227767350) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058205) (lf 101166210285606) (lf 12685058205) (lf 12685058205)) (lf 7315693637) (lf 3416479)) (node (node (lf 126455045701766) (lf 118757658837006) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874309) (lf 8707908128071660404772) (lf 57729796874309) (lf 57729796874309)) (lf 1974511) (lf 14227767363))) (node (node (node (lf 1122313) (lf 7084324430306089467934) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715618958) (lf 14496628744) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 119311307530437) (lf 3350935)) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 972885281181564942) (lf 35737953558581) (lf 35737953558581)) (lf 6510321749) (lf 3260743)) (node (node (lf 253979) (lf 8855446067257749012544) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 14497022008) (lf 1581121) (lf 1581121)) (lf 7047274535) (lf 1080971123422527516)) (node (node (lf 7046897701) (lf 11812167728) (lf 7046897701) (lf 7046897701)) (node (lf 100344827939109294114947140) (lf 7674728341350577111096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 111225898279995991998988336) (lf 6420241640352802766872))) (node (node (node (lf 5167620109) (lf 864777994706092062) (lf 5167620109) (lf 5167620109)) (node (lf 62126769446957) (lf 8560036922513145774088) (lf 62126769446957) (lf 62126769446957)) (lf 65426780905495) (lf 3408153)) (node (node (lf 117110136316053) (lf 112161863598126) (lf 117110136316053) (lf 117110136316053)) (node (lf 499763) (lf 8707908119275567382548) (lf 499763) (lf 499763)) (lf 12987084341976450695248) (lf 3359067)) (node (node (lf 1302559) (lf 131955623329876) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 129755660517446) (lf 680003) (lf 680003)) (lf 16175145191) (lf 13087637548)) (node (node (lf 59926672416805) (lf 891802896575283236) (lf 59926672416805) (lf 59926672416805)) (node (lf 8117504253868195217548) (lf 8560226106682844512324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986913395) (lf 8855301930079440338968)))) (node (node (node (node (lf 1597587) (lf 774704902646890524) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 1044936279022436408) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1712209) (lf 16577880279)) (node (node (lf 96217938911367) (lf 95669054717996) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864357) (lf 8560226073697495678984) (lf 64325255864357) (lf 64325255864357)) (lf 123709622509781) (lf 3506477)) (node (node (lf 118208171532435) (lf 8855446060660679245876) (lf 118208171532435) (lf 118208171532435)) (node (lf 855787295240175770) (lf 118757323178006) (lf 855787295240175770) (lf 855787295240175770)) (lf 1925351) (lf 3285391)) (node (node (lf 99517413499013) (lf 792718755963994124) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504451858498) (lf 6789149506826970382372) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1080994218402152652) (lf 112155286896707))) (node (node (node (lf 2617434119) (lf 918820090991411228) (lf 2617434119) (lf 2617434119)) (node (lf 97318524510351) (lf 7231799291609604079624) (lf 97318524510351) (lf 97318524510351)) (lf 1728595) (lf 135256306548920)) (node (node (lf 1225023080049508360) (lf 105564659515436) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9002857885867424645268) (lf 9396289548) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1007711) (lf 3506491)) (node (node (lf 84122774184073) (lf 15033172022) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592311) (lf 127554489745446) (lf 4362592311) (lf 4362592311)) (lf 15638241477) (lf 918817891968114712)) (node (node (lf 2617548809) (lf 747682760227078164) (lf 2617548809) (lf 2617548809)) (node (lf 12101532530700077023300) (lf 7674674288259443916838) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 16040943791) (lf 14362001475))) (node (node (node (lf 4899151881) (lf 8855211861385427648542) (lf 4899151881) (lf 4899151881)) (node (lf 35737416622125) (lf 134149546344456) (lf 35737416622125) (lf 35737416622125)) (lf 121510599237781) (lf 3547567)) (node (node (lf 46732801155093) (lf 95662343897134) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558553) (lf 101165002326036) (lf 35737953558553) (lf 35737953558553)) (lf 6241820701) (lf 3391821)) (node (node (lf 1269907) (lf 1080976068271767624) (lf 1269907) (lf 1269907)) (node (lf 11806492703664705568816) (lf 135252279214136) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 16040927463) (lf 864777994370547742)) (node (node (lf 7046832137) (lf 13288824902) (lf 7046832137) (lf 7046832137)) (node (lf 100344827939109294114897932) (lf 7674737348549831868472) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507192074449) (lf 94568200896536))) (node (node (node (lf 112710479093899) (lf 105563719991326) (lf 112710479093899) (lf 112710479093899)) (node (lf 925745) (lf 8560081958509419560968) (lf 925745) (lf 925745)) (lf 12618104422856248573974) (lf 3391773)) (node (node (lf 7822122132367603810436) (lf 123156980039726) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516147) (lf 108861718052886) (lf 516147) (lf 516147)) (lf 1585337444088922192) (lf 3408225)) (node (node (lf 10551960982613777399822) (lf 131956428636256) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1728707) (lf 127557308317776) (lf 1728707) (lf 1728707)) (lf 16040960235) (lf 11677491246)) (node (node (lf 90673421184014633310388236) (lf 792724804284579878) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898083468) (lf 8707908145663846449220) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577880243) (lf 1080947480969412632))))) (node (node (node (node (node (lf 1204357) (lf 117657945423896) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 1044926383417786406) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027382927) (lf 8707908152260916215888) (lf 14027382927) (lf 14027382927)) (lf 13724904574675183108148)) (node (node (lf 918820095354028164) (lf 116558836432926) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 132504104607917) (lf 8560117987306438590472) (lf 132504104607917) (lf 132504104607917)) (lf 135804250415303) (lf 3408159)) (node (node (lf 1237015) (lf 1080962874132054068) (lf 1237015) (lf 1237015)) (node (lf 94905178124558540946620442) (lf 135249997512726) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15101296856) (lf 3539297)) (node (node (lf 303139) (lf 792718755695558664) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 15839461484) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 62129722466349) (lf 131948912074806))) (node (node (node (lf 4630814725) (lf 8855220867485170778140) (lf 4630814725) (lf 4630814725)) (node (lf 26941189316623) (lf 1098986071620747332) (lf 26941189316623) (lf 26941189316623)) (lf 6510223437) (lf 16577896665)) (node (node (lf 1006739465) (lf 8855247897879028072492) (lf 1006739465) (lf 1006739465)) (node (lf 101716973740181) (lf 8707908112678497615880) (lf 101716973740181) (lf 101716973740181)) (lf 14564384921) (lf 3457327)) (node (node (lf 963853893275631750) (lf 954868679756480566) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094074925) (lf 108862657576996) (lf 4094074925) (lf 4094074925)) (lf 1925315) (lf 3277173)) (node (node (lf 1026919682161262724) (lf 1044920335097200652) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035945575395639430) (lf 972874287541518372) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1080994217999302828) (lf 954875276826345539))) (node (node (node (lf 13355786375) (lf 116558702215196) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221903) (lf 90169080578056) (lf 131403519221903) (lf 131403519221903)) (lf 16309215443) (lf 2015470)) (node (node (lf 82814444134824463330082835) (lf 7896125292435443646508) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93694038668630720082395158) (lf 96766553096206) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1810635) (lf 3506497)) (node (node (lf 119307280490633) (lf 7822338327135587500096) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228243487) (lf 14496956464) (lf 4228243487) (lf 4228243487)) (lf 16443547845) (lf 13087473688)) (node (node (lf 3825524745) (lf 10403102742) (lf 3825524745) (lf 3825524745)) (node (lf 1925323) (lf 8707908129171172032550) (lf 1925323) (lf 1925323)) (lf 62129856946225) (lf 16107044931))) (node (node (node (lf 10201669766) (lf 8855220868584682405918) (lf 10201669766) (lf 10201669766)) (node (lf 7583703087) (lf 6789140484234552836104) (lf 7583703087) (lf 7583703087)) (lf 9003002018649834406084) (lf 3457297)) (node (node (lf 117108525670547) (lf 8265006131814288850990) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543129) (lf 127553281785876) (lf 4362543129) (lf 4362543129)) (lf 14832804045) (lf 3424597)) (node (node (lf 10478164998020038606860) (lf 15033172040) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115624304824) (lf 127556503011396) (lf 106115624304824) (lf 106115624304824)) (lf 16040911015) (lf 783720904101576748)) (node (node (lf 11745468587) (lf 15973179502) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 1062968271664152632) (lf 114912724033677) (lf 114912724033677)) (lf 132506789224625) (lf 7084360455804573614104)))) (node (node (node (node (lf 1204359) (lf 6346391615862070296604) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 882802294390292528) (lf 130304007577765) (lf 130304007577765)) (lf 16040681615) (lf 16443547861)) (node (node (lf 1171471) (lf 123155906297886) (lf 1171471) (lf 1171471)) (node (lf 131954281685166) (lf 972885280778911752) (lf 131954281685166) (lf 131954281685166)) (lf 118211661586583) (lf 3522847)) (node (node (lf 47832447049751) (lf 954862082686779444) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 828744803398647830) (lf 1548443) (lf 1548443)) (lf 942181) (lf 3211625)) (node (node (lf 1400995) (lf 936833943771676680) (lf 1400995) (lf 1400995)) (node (lf 1026937276964839618) (lf 135255500439656) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 132507057873101) (lf 107215269199936))) (node (node (node (lf 13221568645) (lf 7527082315773431414812) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 76974940848136) (lf 61026049777679) (lf 61026049777679)) (lf 7583965257) (lf 16577667257)) (node (node (lf 5435940873) (lf 1080958476085542956) (lf 5435940873) (lf 5435940873)) (node (lf 134702591025317) (lf 96766418878476) (lf 134702591025317) (lf 134702591025317)) (lf 15101272217) (lf 3424567)) (node (node (lf 13745439023113) (lf 963882476215304246) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 135250937036836) (lf 12953559213) (lf 12953559213)) (lf 8929278100447367282850) (lf 3449251)) (node (node (lf 95668720124038) (lf 738675560569667598) (lf 95668720124038) (lf 95668720124038)) (node (lf 57729796874311) (lf 1044953871812460580) (lf 57729796874311) (lf 57729796874311)) (lf 16175194347) (lf 13690830915))) (node (node (node (lf 11208417415) (lf 6420241643651337650206) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715651750) (lf 107761266884616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 64327135043605) (lf 16510730430)) (node (node (lf 12013723795) (lf 116559775957036) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 135249460641806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1663131) (lf 3260741)) (node (node (lf 972878684850667656) (lf 8855392024062220468288) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819226783) (lf 107764488110136) (lf 12819226783) (lf 12819226783)) (lf 1892455) (lf 918820090991370268)) (node (node (lf 3288637449) (lf 11141341222) (lf 3288637449) (lf 3288637449)) (node (lf 44535388872717) (lf 1062968271127281712) (lf 44535388872717) (lf 44535388872717)) (lf 70926084186193) (lf 7084261376612771282968))) (node (node (node (lf 13624270987) (lf 918821190502891550) (lf 13624270987) (lf 13624270987)) (node (lf 4362477613) (lf 6494001586253917896712) (lf 4362477613) (lf 4362477613)) (lf 9003002017000365523092) (lf 3277077)) (node (node (lf 117108525703317) (lf 954858784151896110) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526425) (lf 7674674278363839266836) (lf 12953526425) (lf 12953526425)) (lf 6510338079) (lf 3473751)) (node (node (lf 990895282651873428) (lf 123158993305676) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 565315) (lf 114362497499206) (lf 565315) (lf 565315)) (lf 1908841) (lf 1080958479508570156)) (node (node (lf 8633859947400709554314) (lf 792723704772952100) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 972886384317087812) (lf 121509793800333) (lf 121509793800333)) (lf 1085498367919390896) (lf 1008889885857595416)))) (node (node (node (node (lf 1335435) (lf 8855148809891132719132) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 1062946279485440048) (lf 130303739076749) (lf 130303739076749)) (lf 130855844003982) (lf 2023543)) (node (node (lf 96217938911371) (lf 7822203208151649861676) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 972886380290555912) (lf 16308936883) (lf 16308936883)) (lf 1108004270019068054) (lf 3391789)) (node (node (lf 87421443301511) (lf 112162266251316) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466539) (lf 7674737329858134196246) (lf 1466539) (lf 1466539)) (lf 1990885) (lf 3309933)) (node (node (lf 29140078338053) (lf 10403020812) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412670172895966150788) (lf 135256305746036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507057823917) (lf 963877535526600768))) (node (node (node (lf 11074183301) (lf 8265006121918684200988) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 81372987424776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16175079633) (lf 15638143161)) (node (node (lf 5436219405) (lf 7896071249239915102252) (lf 5436219405) (lf 5436219405)) (node (lf 9002857885867424759956) (lf 127552744914956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 761931) (lf 3359035)) (node (node (lf 1261038683667218452) (lf 1008923970718318646) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12684992669) (lf 108862791794726) (lf 12684992669) (lf 12684992669)) (lf 7852564549) (lf 3383707)) (node (node (lf 1035923583015338118) (lf 1044920335231418382) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 6789194543922755797030) (lf 44535120437257) (lf 44535120437257)) (lf 16175194287) (lf 14228676692))) (node (node (node (lf 204809) (lf 774706002158518302) (lf 204809) (lf 204809)) (node (lf 8781505959233624260750) (lf 127552476479496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 119311307530389) (lf 3449251)) (node (node (lf 29139004465171) (lf 131952938975276) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825655861) (lf 82473304375316) (lf 3825655861) (lf 3825655861)) (lf 6510321741) (lf 3424585)) (node (node (lf 221203) (lf 123158187999296) (lf 221203) (lf 221203)) (node (lf 11806208975238779568176) (lf 127555697705016) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7449927751) (lf 10469531676)) (node (node (lf 7046733833) (lf 12349300792) (lf 7046733833) (lf 7046733833)) (node (lf 100344237589254090412032012) (lf 972885284000137272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507192107241) (lf 6641602569237720039448))) (node (node (node (lf 5167751181) (lf 7896071241543333707806) (lf 5167751181) (lf 5167751181)) (node (lf 7583703085) (lf 8707610875103090622472) (lf 7583703085) (lf 7583703085)) (lf 12618104422856248672326) (lf 3424537)) (node (node (lf 99516339626117) (lf 8855392014166615818286) (lf 99516339626117) (lf 99516339626117)) (node (lf 499755) (lf 96767089967126) (lf 499755) (lf 499755)) (lf 1585320401457348688) (lf 3391835)) (node (node (lf 10551816850382935736334) (lf 8855446079352376918102) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1614019) (lf 135253218738246) (lf 1614019) (lf 1614019)) (lf 16175145189) (lf 107214061092910)) (node (node (lf 59926672416781) (lf 118758262923300) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707800064226900869260) (lf 8707800059272789360708) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577896691) (lf 105563317338136)))) (node (node (node (node (lf 7158066364012550996100) (lf 7527046286976412385308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 936856485035114564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 53331750395977) (lf 2023655)) (node (node (lf 10671480967) (lf 810742494550982700) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864341) (lf 8707800026287440527368) (lf 64325255864341) (lf 64325255864341)) (lf 14564384981) (lf 3522861)) (node (node (lf 118208171532423) (lf 123157382692916) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 8707908120375079010326) (lf 1548349) (lf 1548349)) (lf 1990887) (lf 3457393)) (node (node (lf 125906229502117) (lf 828747552983023628) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664485213765386246) (lf 972868789983297572) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1080994218402152620) (lf 112163272884296))) (node (node (node (lf 4764917767) (lf 954848888547246108) (lf 4764917767) (lf 4764917767)) (node (lf 105015240155303) (lf 7305586267904576503816) (lf 105015240155303) (lf 105015240155303)) (lf 5839167571) (lf 135255501242552)) (node (node (lf 1225023082331226124) (lf 918828887084433452) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 31339772796967) (lf 6789194529629104635916) (lf 31339772796967) (lf 31339772796967)) (lf 680011) (lf 3375425)) (node (node (lf 101715094462613) (lf 16107044918) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592303) (lf 135251071254566) (lf 4362592303) (lf 4362592303)) (lf 15638241445) (lf 918841536568459288)) (node (node (lf 7046750245) (lf 882790749048438804) (lf 7046750245) (lf 7046750245)) (node (lf 12101424440460528091144) (lf 972878685722312742) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1958119) (lf 14362894422))) (node (node (node (lf 83572078723204) (lf 94568603549726) (lf 83572078723204) (lf 83572078723204)) (node (lf 3288719405) (lf 135249057988616) (lf 3288719405) (lf 3288719405)) (lf 119311307415701) (lf 3383707)) (node (node (lf 46732801187861) (lf 1008901980485500974) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655833) (lf 107762072190996) (lf 3825655833) (lf 3825655833)) (lf 6241755165) (lf 3457357)) (node (node (lf 1269899) (lf 13690830920) (lf 1269899) (lf 1269899)) (node (lf 11806492703664571351088) (lf 12349079608) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 16577798375) (lf 1080950779504255006)) (node (node (lf 7046897673) (lf 13959913552) (lf 7046897673) (lf 7046897673)) (node (lf 114912724082885) (lf 972886383511781432) (lf 114912724082885) (lf 114912724082885)) (lf 132507192074417) (lf 7084333434206809341976))) (node (node (node (lf 95118293049477) (lf 1080950779504295966) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583834161) (lf 7231952413996934955016) (lf 7583834161) (lf 7583834161)) (lf 103367511432038389123694614) (lf 3440925)) (node (node (lf 7822230220957885309074) (lf 131953073193006) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516139) (lf 14496743446) (lf 516139) (lf 516139)) (lf 1585337444088905808) (lf 3440993)) (node (node (lf 855771350710796430) (lf 698134917183275016) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 129756331606096) (lf 1613893) (lf 1613893)) (lf 16040943787) (lf 12080144436)) (node (node (lf 90673421238059478307651596) (lf 828753601303609382) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027415751) (lf 8560226107782356140102) (lf 14027415751) (lf 14027415751)) (lf 16309182643) (lf 10201137176))))))
set_option maxRecDepth 524288 in
private def p20595 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xde432a41b7831a06da64bc37d192d31ee1bb8c7a98930d2462443ed86ee0fb2639c37718e533f602781b488c301442304c718ac631c260ec1591839034e0ae80d283df063c0f741b1831a06c20b5c15902d505b60ac816c82e705640b941a78316069a0d1c18b034506960c581a487230ddc1c8439786ee0e5a1d3c379074d0a660c8829888970df422541a1831606820c0c15b030105fe0ad817e87270ddc1c9438f86ee0e3a670c04f18b915a62b48ce099f7013c663452180961482367c0530d9d31861bb8c6099f30f9c1c94c7d8226007a186c14318f9088e1e484d0843b0874186822299ef131c20b45ed8b7217b2243c379090e195267ac4c708290fbe2a183ee99e71bf427b4cf187820fe2677c04500c933b60c6856b036133ae1e0841298bb063462e4ce98dfa1b9639a86e488c719f41ab445b88c6116a1c2c36f070932a6027818d1951339e04d801e99cb15f42ce4ce38b8231d2666c0511999115e22b84d099c30de40288491074d1cce273846a872b00e41ca839308c6337a2efc5df0af11c4e399871299bf0f042684cdd8a6e113c3034cdb83ee14d41e98cce999314f422f8cc88d6f1cdc35b830699b30d341b445a18a7215f42eb85a0873f0dc41cf4cd5828e3352628c18d18a1335e253814c88e304f4032446d88da13142384cd580560192669c4e902d90fbe1bb83ee854f0aac153831c99a30f0420b4ccf8af61622666c56108c1148612081b287e31484291801e87df00d41f8839287c30fbc1f084d0891b12342684c6b8aae16aa398c61b0a5d1cae398872a827f04fc6354cc986ee3322665c6690d0d332601c8394998f158c0da4cc58292019a386c3530305084622f80fc840b0844102831c890b121426846d38da61c32648c3791921330e2208496998317dc2a3852e991b051464646558ad2011c1d3452b8a56147c32a471d800e000c09046718006048a185c71d0ce10af6310812485730af418582b898a3014c6284cbf81de13a42354cbd886e142265dc5b50c8d1cb61a8872c99732434094c321064622a2092c129001e049265bca3714ba0a845234cb5831600cc0d04cb3868213bc63f47ed85ca0b5c17087ec8b4f0f0420a45a38b4e14542d1469b8e421a6a34fc6cb0d3d32c60f2823688b7116c2684caf80d6021204cc099003d06de1a781b6995b03240914c4b8a86312a655c06b014930f60ad8c3d09a1039e0738ca2995315ac0db43dd86920f72653c505194b131c20946af8e5e1aba651c4e906bd06161a7818482e305640b84ca180d6021a64fc4430c0132760c781e9003d0d8e1a483629937004429747278e3a1c9a64cc14518f9325e068848508951b9e39786e6992b1704052841499270ddc648c02f07290e0e1b78382873b0dc41ce46d38e621b4a647cc8f19222cf40dc8b2c992307440e28b20991f2c8c5a481bf1665323602180609917011c20a4c8980a61052643c3c107e917e62fc84d095532aa405b80a915952aa655480b11565023606480fc81170d4c3264005811600140464c7f98fe13e2642c155068a04240bd4c83869a31e2640c4fb18ff0d6c25bc7030e0a1b1a0c1c15b03050f760f3828104a50f661ec84b707b90db61a6864c82f313c40aa810b02f20dae23d81058cae1a2207fc0ff000e0412034c36d06120daa033c0690006019a63ec04300cd31ee01c839098f3186c3254c498502312263bc13b0dfe19de397867698eb0d443274c738a7a0e3a638c53f0af106d60c681b488c30de432a445988b2118426841b3831a158c0d94c6f89ce0fe2636c3790ac20e9a635c0c9024d06be0c681ae98d30ddc1ca4c6786ee062c01d801e98cb110426843ed8a860fb41c74c6389ce134238dc7310e35123e1ff848f09a126e64dc84d098c3152c01d83928da31be436846918bce0a3a32ac489074d08fe32a8690847708fc11d831c98af101c20282528cbb1a3c27d865d0e0d1a1662b868498bf06dc2b3856b0c9d31762b581b498b706340db4c598192048260ec4e5183905be19b816e98af1cdc37d4c5581f2039c00f40e581ca03cc00f416f89d205ba629c4e708d106160ad80a303091cb62e0864c8d9f06342b681b68cdf0cbc1b340e181c21b3c38e866e8e2b1cb438a46cd8e661b32628c56d0369313e37d86e98e6e1ba2378c6690df91a5e39a86968ddb1c1437846578cae1bb2626c6f10e0a1aca60fc4eb183d312e2be859e8e3f079c12746598cb21c7a624c32f06c5311e17a82ca988b063c0c8831c918309fc13988c098870c341274c41837e2cba32fc65f0d5a0b2a617c33d185d30fe32c8667017d19f636086698e6a19f232dc65b0cd130f6068818298770dec1be84d0987310fc23d4c37864a210261ac33501da0d7a619c333051e087a080c17102da0cd408048dd867e0cf446e4c31846e0c141654c2f85260b2a616c0f502a11b2632e86c88d4f1c8435346a18e6e1a82615c0c9003d30a60ad8184984f11042354c258d7e308e39b86848d1b1c143464c218666086a60fc1590106307619b81708d070cfc192815304ba0d6c03986c702ce196c3414c1b82a601cc0b38c19817e305e33e87350cc505be0ac80ef02dd0d7e0ac816e86bb0d7c179835c982b054c26c832502c913fe0aa84ef068205ea27ec4ff096613f2609c2dd067a0d72608c58106361342607c3c70825) (ReplayFast.packedGroup 6 0x7cc6eb89a883e707cc0fb89fa844f08a41158227141508a626784c9099a26c411489b884cf057c0ad80a4849b07d4187831b043e133c0ae83150992057c0ad8a17133a28644f7826703f20fec1bb801f031a093c4fe8767045e02944d941f5861e0c6c10f84cf02ba13240af81f5142e267412689ef04ce0fe41fd8377003e06344fe85230a3606fc6a38a1284cf27bc0fc815d02be1db41e98a2d141d0936187831b043e28aa0fac30f0636087c3b48dd5062a07d412681f5099e0574264815f140a07dc3b382671456282420a801f0ede17741fc83cc882b133c1bc87710bba1052515c15d02be28aa6eac769061e0c6c10f81f5099e132420483f9079a28164cd81b9038a266469289a6879b05740af81f70eda0f341e88c67140a06e45944a2d86ee007c28d8392945706940c58519003d287e1a083588edb05740af876b0eda007a1e6ca1f07a20f344d04a1f93460f4c50f4a25944a06e40e78984944b27b40e18982941328240e881c513d928264fc81b9140d1da6187831b043e07d40ae815f1412289400f818b0ed12896187831b043e07d45048dd50ed306e44fd41f5899e0574264815f031a007c1bb851907f607d44d48769034a27ea3b4c377144a14642b381f30eda0f3c51581d11a8e28b20fac4c9099e0ddc1fd876903ea1dd23b4c51906ee1da40fb876d07a606944f94769834a26623b3c15d02be1da43b3801e9baf07d44cc4dd58a3206926e9c2af034501e603c81668b2b163c2ca852e8a83150c2a084669ba31abc361411f89b2358208ec11d023e007a1f9c37706f60fca6e7c27100ae030a6e6c4d917e9372e08c81829b9313645fa8dc78de213e26e2c4d917ea1bc427d4dc384e2016c0614dc1810205ca6ddc17d04031a1427c41fd84020bdc0fe4db9894236e2668c43519a12fd6195807302cd2a765fa8a9d075a2ffa540c3a9076e2a025dac48309a1114e21f845297470c8c12e8dba94db29b45da81cb17450956310864a84a3095418982509b470cd46d14dbf8c4232ea6dec62119c536ee0f281fe9b6f16dc6db4db981de11a26dbc3510c9936d62728c349b670d346d34db186920a2a6d7c02b00c536b61a48dab85de36526d4c2591ad5369e19682e906cd369602581ae9b4703b40b54da18a8a06926cfc0cd0bf717ec22540cb8bfa032a6cec2eb06cd366e2a281a29b331a343544d97895e142a21cc43909c6142227ac3db097613d26cac33106cd364e1a4828506d136460f2826103fd363e1e083f29b1b165c2c8852e9b1712bc6c4c4370a15361e2a18c68989b31341654d858d5e1a226c1c547072536062b381b09aff10dc2824d7d837a2eea6bdc34d065e35e617783669aef15140d34d7581da0ada6b9c32f1ab30a046ac4d71888212526b7c3a30a5d35b60d482c89ad70bbc0344d69894a141a6b3c0f5056d359627284af0a0d32f62728cbc9ac713944204d6181b205926afc3170435357625d83da9ab703ec1af4d5986920da26abc4e51a05355614986b68dbb1b741eb4d538952354627085068dbb1b7434046758cd219d239bc46b08ce00e439b4d4f806e06826a6c53f0345352e333868a9a9314fc01681a4872b14f41ca4c2b809230aa065c0cb053119b611b86a70cd90e1622783848497012c1254d478bba15e26a2c0330349350e2a481a29a8314f42bc4d3b8a9634ea69fcc4d08f50ac601b85490562069a2bfc035072107be2bf81ee9a7b1344066844a9a7700ec6344d398902134269bc45f18f534d629e86f9806a1be2699c40d09a134c61e185809a5f15842bc420b841606d428981a704770a9411d81ae8417082c15481a08d23080c18e4361848a0d843484d2d805a3232695c549034d34a608a80d29a4f01146634d258a7e0692691c54b034d34862f385789a3f152c0d24d1d841a0692385c04700c5117607683fd866a13ac1af43f787ee131c1fe424b84961c2a22bc45d08ad346e27c86b90df9119623283969a3314742ce4d1786960da268ac61308cd344e1a58c289a2308542ed828a9a1f19a460a40e981d2034a1c2c537070934360178d0b8a7a0e4a684c02f1a0f011c0324d058b72316a681c33106bd34061a5817e99ff00a40314cf9808a018a390c721175a2e740e28ba499b7132c1fa4cc18a8633c262fc04718d930be01780628bbf177c20c49f593ea134260dc5390bae15e22fbc6410bee18fa39bc54307251cd626584148e5f13940b647218e422ea40e08ba08e4307240ed8b9a8487090c385c56718b51c261a98c288adb15b41d3439586ee0e52080c15902011c161958c1a8e07063462f46f986ee33e237bc02900bd177e2ae85de8deb171c66d419b86ee33020b2c15302c905de0aa817682fb05540be4187830e066a0b3c15302cd05860a9816082c7054c0b1438786de0e1a365c2d5185d05ee0aa817a835b06240d643a186e20e8235ac6cb0d691a3e365868e8cd71b2c33546e18e0a1c0a36fc7050dc119e6382867880031be400046dd8e421b7a36cc7210db1199e39086668daf1cbc36b46ab8e5e1aaa34ac72f0d291ae639a86b88ca71cd432946bd8e6a1b72261c7370985031e39b80c68d5b1cdc35645118e16144235dc7090a21130e37a84c28d731bdc26143078d7a0c1a336c6bb060d194e35c8306818f19b406340018ca60002669c15919a514ae028852a8cab)) (q (ReplayFast.packedGroup 6 0x26140e48988882b133c38887670b42000c20a471b8e22076c38d86370edd1c6e26784c90b42083c019803b07ea1c6a3b7c4cf0dea0fc420a84cf19121bd22edc15902be176a38dc2290b45084601c82108deb1c6c37a89928ecf1d9c3b4476d936e075c4d7476983b62602388c1db130217943b385450b42083c01b81a305220bac1878319056e18c44eb81df13c517862f087108ecf1d9c31b83cf0ed2074c0e389ec8ed327fc0de89f08ecf27340eb89e28e371c6c50381bd13f11c6e0e581d713d91c4650e81cb13fd1bd64c281bf130517860ef81c7140d0f3e2f183ce8bbb057c0ad82410149176e10a8084842f151410b81a4879f158c11541db83b617744e78563079e15ee2f1822a879f17744e780450bb6274c0d9857b079d17762ed89d7038206ec2ee41db8bb6275c4f181d503b617764e685d913a5176e033814913c115ee10b857a8bb300b42d045d78a3a167a2d0c20f1b411056121841687e309040258243099e175a114c4cf07e208a420a85e50b4209042ebc6cf0825168611484150bc6057c0ad856713c6273c4c08041014a0a0c2bd81bf1399159e4f181cb139d105611483f10829155e6128358882b06cc02684cf082606cc0258041130217841334229845217944e989ad0152265a114c22907e30fc42eb85d90bb606cc2678415130232241334415899e322a1f8c5db0bae06cc02580410aad08460ae81590421099e13389fd03ba281a133c1c30396284a114c4cf082d07660ec89fe844b188424941f38366274c4cb80a9016626b40208980836707cc112802d036610544e942258366274c0e28229036a273a0d9c9e3044a06cc267831b062a14e42f085790aba158c2b0824f04ce106a112c22507e2159c0da441583a227321f8c41503e608940c689d302ba057c2d08a2907e20de400f802d03a22ca22d0c1f3044a0634267815d02be168401685dc8b43274c20a85a08bbb007c1bc84128b4302dc4cc81d1134d10566638224879f27340e689d6844b07cc4e981b3079e10541f88a090a72089462f8dbf0af1105620a85dd0822277220ac9d306360c3c1e782190366133c2d0851b0a52105c20a8a088b4307cc2d0815d02be0ddc017801e8b43274c18d830f079e08640d984cf09920fd450485a1082d17761cc83cf13a60fc450481b30afa0c3c18d83cf043214e420a45a58a5216921e7c9df02be057463384cf09920fd40c581f3005a007c2ee899702be05740c5802d003e319c4ed83cf07521e7a2eec37913b9162618d831502be056c0528411049d15ee0168a2a882b175c2cf41f38af6274c20a81f312fd155e2ab89d31326070c503457b8aae278c2c4857b099e17742b0841a8bbb092c0d94589861e0c6c2c48219036617842bd831518e2093c13345d18a7234642bc45c7899e106a2d5c1cf03b227c22c4c1b30a7217842cf851d0af115ee0d9857d0bb215ec2c485390b3d16262ab89e28af7155c4f1855d03661764187831b043215142bc455793a607744c04415817202cc4d143f1899e104a091c15d02b6122409143cd8a860f941c9424b8bc208ae29c8578845305740af83f0844b133c2ae85610825087e28e85a483ef05740ad812a836706cc4e941f5903a01d445f41b393ca06cc4f041f3816e263a0d9c30f0636087c0fa81b3045226040f9802f13b61324267802f07f600ac01681f707a608ac4dd82251386174446481b9137a159c682422587a6132426783fb061e0c6420288bf13820eac4e28631057618dc112422b8496101445f822b13ba0eac4f1424b845600b4504824b155108ae017802d005618c40ac881f061e132418c84cd057611bc45180df118907ce4bf802f005a00ac0f9899903a2269c1158631134908ae4ca899913420c3c2648319099a26ac15d846f079908a60598996844f073c4fc42258992133c1fd88cb07a6286c51389bf053e22a20d9c1f50012002c187831b043e133c18a84c9099a30440d9824f044a073c0ee81d904520c642668999134e267c29f856318ba089a114c0b30449089e2978dd30c01089618d83150366093c26484cf099a30440fa800900160c64115822506fe089c0e881cd132626242b1853d18ba14bc3198600844b08ac4bf81b313ce171c2bd822513161bd4388871b18d608a2115c1f5005e279c1158227039a286c6628a2084570c6c18a81b303ea00b40f984c9099e00ac2e3857b049e0894187821f099a08ac4cc86f50e221c6c05b85ab1652155c62b89f48457171c18784c9063213340e881cd04560f4c4d38995133e18cc66289ab08d60aec1e6c44f05422292115c5350af61624388871b0b56153c0da422986360c544bf898d016e315c4c74227844e00ec0178982844f262c01689f28367089c0d98229045509362778dba8457260c51281dd18b6158c4fc42298366089c51281cf03a2316c2b189928367265c26484cf03ea00bc1fd830f0636087c11381f3005e06cc11589f2836700bc0e881b904520f4c51181b31405089e26484cf02be057463383fb03ea00b4187831b043e089c4bf81c31336316c2b181dd134d089e0fb822704570f4c114c2651129089e4c581c31406316c2b181dd144507d6187831b043e28ac0fa830f0636087c0ae831502be09340f98227049e06343ba801e844f07cc3b38267099e05740af8227031a007c1bc841a83e7) (q (ReplayFast.packedGroup 6 0x7ec30989fe859f23f4134884b064a1f143e0893d11be0b3c0388a1312fa286407180f1142219a4360835b0b8e27d44474a1990960bb44f88a19111e025450786870d1619a433381670176137402a8973095a054250cc7c50f82022c2ed85bb05f9284e47e8269109628642eb8a1294330c9450c49f586a627d2167c93d11be23f4134884b064a0b3c5088a1b8cd21b0450b42cf91fa09a442583250f8a1f0417689f1059e286c4478a19141d286e04585db05fa07ac2be8c32859f23f4134884b064a1f143e082cf1426286661186bf142f0b6c1ab4a13911e23f44cd8dbf12f10b3e04585ad059d284606a80f502ca13744b94a0f812a266c0bb8979020e335a0f6c1ed0b0127062118dc28af710a426d857a8d4b19843338c230d421b140bb835d06b60b0417b8230859323f450289c10d7e0d5c17b82f504621a9435789d905910b166118095058a12f40be48cd8cfa0faa0b0c0d501ea05940b084dd00e62332506c46307d5282e1a98702941301d460c4221862608824e0c9c113b3185c65d48218b6a1932116c8210d7e175c4ec85b519762d6c30b86ad109623f44478325045a0254162482186ae20741928820940f0c941f54a05835223f2501c08f19a10f3e2da83ce93ff064c15c49fd8d820d6a4fdc28303ce0d442db831b04a615ac38f49bf8b8226fa35bc4d318690b160aa8c230d420b1435b49f9822e31f24fbc04100c527d604c8c289377020c4dd49f385820d5a4f8c19f0c220ae24f7cc3f0d15027e14485ee8133027c04c49ed821e13c41ab8c2502f5270635686a103520b6c4e043058942110465f422d860a08b416449e7868e05f2168c0a119cd0276118830505a1025e04e8096833b067407882b893c703dc6e049df95a636945db499b812a0d1c4cd49dd8d361a024edc68d0d4e1afc16649c5811e06024e0cd6d060a08c22cbc3330b2e067c110467d8cfa0d6a49bcc2506b521c6612817c90cb0cfc1a088648e071c0c0258c28900b0b6c5db47d1900a043c3e84097812e007a3f7c183187a049a300c7ef126e042c4384297852e180233cc6790d8d26fe1a889a103ce028c3b88ce104ad26f63108c748b030f1c2c042c584620b140bb49bb89d605ca4dcc43d08f5094e12781b504a526ce1af89b302e126de1348273113126d60198d2491bf0cfc46f41b5809606d24d9c031011126c633e835c91bf0cf446f49af816a2aba4c6c98d057526ae2ab8c848d2330941ab42a586660a9434849a994962ccc02281ae934f0a345a649a584fe09cc46949a380e233c24d0c3530c9d267e07d8172933b07ac698499b89e205f24ccc0331a39231619a88c4932f043c278817a932b0ccc07d808302e5264e07a846c93230b9c1ae498d862e08824c5c21d0442079c14745b3846e1a8435f45af8b5e16cc29743f587820fd24c4c4ed1871261e2208db8930b0cd46ba4983865235824bfc53d1a41055e0678126818f055c0634079865601e22d5c4e30b55048e0288122919315846a04385804a0e12462c4e91ab5069e29f81a6844f151c11348bf8076347a2b6c0530ad9229626b842509f501e626f8078912b12ac283481f98c20fbc10c40f981f205ca40ec32304e60d5a3cfc4dd17e90fae26f83ea8ee30d3c051817e87eb33041fa476f821213fa3b6c4ed09b213e23b4c5b701151d9e27184330a050dae1b5817a8e630b6c1ae471b82fa352c060471189e2042c0bd45e1988e0d5a2eec2770e09176e1a9864a8baf16d404542b58666357c15a45cb8b7e187c32345c7812a09ac33d86810cd2308c35086670d8205dc05f83570b960b0411c45ab878210cc1fc4591885202fa2c4c6210c7915ee05f86610cc6308c35e8d5d02f9159e3108646879f0f3c20b445b8072116c6c344658b7614ba20ac34d12890fc621a8cf087d701d40b343cf99560134209431b86a216dc32442fd8c3e1cc2167c3530116192c2d8873084cf0c1419e826706ad0b3619e825d03ca0d5c1838267857e08c2115c2cf05fa0b320dbc1b70305089e01c8464842f317c29e8c911a1a085627383c118c904f602180c9027a049a0fbc051091207da0f9c04d0b11076e0098c9a83b314cc1c141b393ca08540ec876903e6085c0d982670096076a0f9c1f31426075c4f741f383ba089a0edc76903b2076c0ee80ad136d076e0ec8a1303ae27bc10b81f283b308ac2af8c1b079e085c0d981db13020c6c0ec804b00a6171a18dc62d045708ac18a855d0c9d08ae1e782170366000c6928539034e004c0c58319099a0c6c157822a863714e41e782170366000c0d3801303b626040c5831b062a0c6426681d9009606c4129857d0a5e183430041d987d607644fe43eb8386071c506422b8c0214bc2c8822a842f00cc10b43cf83b60f3c4c3898303b607344c4863713210f3e1e789ef0b5618dc4fb43cf83a6073c5068637142108564f2821507d60f3c1f889cd037a273a1f8c539041e178c2eb857a87d7076c1f88990842b27941f881db042a159c4c8421593ca08541f885a10066076c1f58991136a029c4d24215842a1da21f5c04b0bb908560ed86f5082a0854001804b0eda029c2ed89a6842b076c37a841502b217743b680a7015e269c514821507d6001220ac1d713990fc60ed830f06321c4438d87670a8a1684107803703460adc31885e107e210522f0c5e11326) (ReplayFast.packedGroup 6 0x1c6a2e9cdb106cd07f6405864f03c32afc0fe86990d3a1a5432d81e10ba6373a55fc5cd0b9e078455f8dce82db02040b64d5b830a223a223c61d088e124a6aac4e918c9045e04c8117003d352e34486af0ff5194e0f283270ca5345e1988d168ff70a4c16c87fa9a8b0b8c4d889829a830b543484145828a060a65fc2d5197d34c62da89a09a47005c00880a499e318846784d1f85aa0d5a68ec2d9059534361a18d548bff17fc22482988b2309b42c848cd864a2332506c26914193416204817e99e3127c6614ced865e0da2123c10b026d035e04582470e11031e06b80c699cf0c246144ac9959219fa66bc33d103909260ad83530e12022c12a8183143a049c067831d00db092403646278c4e054264fc60b193d2afe34a8664847301cc55f423584720bfc11a4cc18a7e087265fcc9b0d9532be2b181b4993737441ab4c8b8c1e1902644c32909ba037c0b24ba5867a0d6255fc195157e32d45d24997868a265a355c03b1a450a8e33f86ab0545304608784f1059636140bd4a2d850a0d8a482ca2d120a0b844944a2d85ae0b6c4854609800e003c02f46058c1e14ba2e3c0170012021a2c6ca2d16ad143e0578a4a859318242878604834b000c07e408d811a0692044c00d000602220b0c58d030a30444ab81611016223c1a082c911aa09cc191858d127a0b741ab86bf1846171a608c2eb0b1a0d246084a7d94fa095a63ec5b919a1284e05187710b82338c4aac569142522e64d288b904ee2552444c10d0212222263ccd4b02ed31d60c7818d049d31c61e38c6498d7361416341a585660adc0d24c6789ce306262dc03100660ae2469c27104fa234a4d4c4e718c9226632781ef94ae29240df8a4680db01b40f7458d8b1a0b2444c8c5b0512193c2bd89a88b1b0bac2c649c5820e27124f1c4eb066a278a62ec66917e9316e176858c98af0c8c1ad4c3f8d122b2633b8136936f105c20c83c71add239e30984e918ad152615b8d4505650ade1598549056d163656482c911ce26dc0b0858d05122d0a4dbcac912ad239e4db8c3f11cd2b26564833511bd315e07d8c18988f1a341834c3f84d2097c45c49dd93ba07fa619c049024130c60f281fa9833127c6134c0f806a32ba564c84b18620b246198ac9051a23f460c8b43187e2b1c46a8073155e32bc018802915b6292c09a880a9593175c6188c3311fa0b2461f8c0f00e62b242c5c80b0b16255a564cab1159232ac0018cae987f023c04a8709111d30ce0b0895698630cb446f499f868e1a844cf823698370d344104c1984da097c4694365869a0d92607c2c911a92eee0ea8bba94eb2354039884a94e317946074a6394e2298c0ea8a7498230cb41b3489984ca09c444c4ba988762e0a5cdc43f06d713c41b546758cea04ea51ac4dd14692d6e655800319412b4e13c827d12a92aa6189818f18f2119253ecc510835045e08b8180945728ac5d48d7d14f928ae51581cb03ae2e6a532c4dd064a28d606d8164945b06fc59a4a2b94ca06fc5374a298016007407e4a2786960d9a0b1c07502c5289604c81808c1b111c30e860d052d16066c685810a5d288e1d58a949443036c0868a34943b060c0248c2881ef0ccc07b807f02d5286604c817e94270f0420d4a1180ae06a4524499589d22652507c41116f128162d4836c88cb172c232864c93ff27fc0e981c7164127fe52481bb148d27ce356867a8d9f129c367422d830608b461449db83aa2c824d1c1a905be29c24cfc5a90c992616021812685930b244ab82eb0592255c19988df869a0d9a432cd8119da1922164c355059119ce3568672900b0dfc22847fb82120b2a3e0c4e9133d1c0e04184eb19e11b3e67686cf035e013c24c42c984f20b24396828f0d4b172c0d8857c859327ec2eb88650d4a0b4c47e893d111e025416446a582c216340338a4d0c9f015c02d87fa8b8f202c44787111b7a25e22c6c2e71015162e16e893c8afb2ccc2bdca05127914760338a608a1b022c2ed8183185216a430b8107011e30c218bc43513450b3e2c6850d0b1504662538118858b0bdc1ab4119823205320cec61301ea0ae20b0c72d02c2237c49e88fd033a2354191831712fa0b3c19a80ed058a1b0434b8d9108ba161c4b7431791aa23f4191826914221afc167c2db10390b16038807702e613ac4b7419d91fa09a43e287c1127a03b419a82ed137627c4162888f012a171c0ce859d0a3a15f432683110566083c50281b1100906760768335137625bc47e82690f821f14162888f012a171c4be8429127a237c176819d0c2625cc1678071017e15ec33086670d4a171461186a10d8a08dc0bb823905ee27ca167c335059e30ca0cec7c50f8226140ce8317052a30cc1478a0500f60b6c00f8bb700962b4a2e3c93d11be0b6c16442cf93e21f143e0893d062e0c4c0f582b305fa080c3278d8114250b161a98da3030630a403f822d822602620b0c8df05da24f442588fd064a09a416788d500e607944ff822d12fa0a3416280f502c225cc34085c709ba1a6c44781ff06a630a42e7808f0e090b1646f884b11fa0b3c46a81e504d20c940a9893d05da1c0c44789d5012a283c16289db0d151c0e47e8269127a0d4c3818a13940a2012116c8fd04d20b6c1164a1191fa23540f282c50bae223a4ffc8d503ca01cc134832505da0d6c34186c109ba19a434b897302c2)))) (q (q (ReplayFast.packedGroup 6 0x1c3444040e38a361464496891305b6188415c8965030e1ffc07180f1175604f408789f51101061e0868bab027b2c34670813d177e06f454241038cfa3052013c62b0c4a18b42bb85390a7a07f44ac853f0a62009c16d893e804f2564694896917ae2eac0138a85075a345c5ef402797ce2fa45eb895912d209e45e58291004e25c4211838117c225d46a8843a804f07c401383cb059e1c5c38c86d1047e0e1c0c3844d089e0a6c5788c1f020534a640682e716a907f62bb862d03f9348e06a846c914707e44514d178ad2053a688c4cb098e119a676ca2700d20cbc145495d885a109c4ae4103820636ba0d2c00f034919be37884f683fb01a41a6866f03f933a667484f6997f13940b94c2789c212746134cb59306332c3884c5b84ea315a04bc34f0e12060c0898096912b0ca40b2416389be058a354c32518b516f62708894823f0ca408f41ed8b7a07b2166c6a9059932a654783b51541316e19588bc988b129c1d3419d85da0672157c0e3055d0e5e2a38396849b02541264bad86821c424f3c09513cd2b4e02883a6959b261427d4acb89de19ec3348c230dfa05f405884fa9467295456680ad168d143e67084928173143c5698a3301722b2a2c0c6110b01241648283908b03067c2a641eb8a5e07ac2c04ba197422a3c5d68aa09867144c1d3446b8996131c2354c1189fa12dc1ae4c018c2611ba07ec0cd01f90d8e196836297e7136442047c1866a1f02074c44501d12fbe02c813897870ee45f94baf864a059a5d0cba117f20eb46004bad87562a5a5d0c3b307722fba5a4c4d709aa251a554cbcb14f6074c5d343ef87de237a525ca4b1692072c5994449885a2aa2157c449055d2e7e630838f18f6151c15c4b9d89aa254254fc32310bd29ce6128c56920b00ec48248ed94622a7c1e98a8c91bf23b446f456b8ad629cc0dc8a688ad7073c0e18b9e836f15ac65481b6901f01d44074adb8726002429740e9852a03a22d2c51b0b490abe14a8d28843f144c10f42ad855a0aba569c50f015a02c45294ac789b2135c422458d8b1a2c92559cb47039a2caa4a0c42712812aa6213895e94d726841a985690305299e08a814c94c7136426a884693c3150c1c749af864a0c8c411498d808e261e0168062930b1a140bd450f958e143c5a2420189de08040bd481580ee01cc40a4977805a27da49dc93b130a25dc0df81d714c5261649d81df0392298a4bbca6703962e7249dc93b12ee06ec0e98a6292ef2f040de8a8692772eb45d081c714d5247648e893b037e075c539493b94d2072c5cf491d975e2a840de8bc2920b0ccc01a80391319218e427886291db23b455980b314a523b605b80b9145d237e5a289af1495234e26b8884913309e444c42af98c20abc23648b989ae252a431c85504be218a44cc26504e2224a381c599086a1c0a446c27904ca218a444c4271195213e1398269109d2196277834109f61a140be424d868e09323eac33f18ae217a313c42d084e23b2302c3431ad9180626b84d512d515f637084fc857b016421683be849309a413987d4840f13b423b42039912332c4cb4103801e000c08141e18c1618120d8c15b049205fa09fc0ff15b5035e09f8d168197032c06b83510b9606c41a8828f15a615f206bc0cb0e5a0a3c44c40cb83c20cc41a68d9d0195033e65a8d4f02d5032e1a681e106620da41a6872d03c20cc4325836d0516189c06582ef0c2e033c12a862d057a080c06b8b091602173458140cb82b23444103816b01960c72101c2030c0120261a28d4a8fa313a44c3462783c20cc446f458b9a462194297424991720c72104c0151865080e44487d081af202448e893b111a25dc14982d911a5033e0f087c506a6060c38485db02b2033c06b833501da368c1768c4500d627e462d80290c4d035e0f085db06a6035c68b8183020e185c396893d15a62612067c35303c2035c68b8ad30f8a060c50e8159155e033c0648203066a092418e816b1552082430882ba8407162c1788b4281af080c1a981e102b2241406b870903060cdc4f08c450f8a0264075c07f01d605aa482c35303c2241450e818313c22abe1a98255024d278619b8159019e0324102816a930b247c47e8957067e0c8465f49058406035a352c33d197d080e0f08331144e0bac09fc5db0662289c1a98183143a1c24045815911720c74036820502d6095409f41e183c22b4c101890506a21a92482c1e104062266325889915a618bc5a3489995a605844828b4283c3080c0f0834d19d91826304898480bf00b402f4015802a003c052486583b6006405242038406193e396828e840707841a68281155e2264101864b05de186c317832f069a21940b089e10c9e15ec52449e18c120a644f0831c91330d3432581e105020d34557886505de18b40338898955f078419788de81af035c1464a75868a0b5c1498c109173033c2fe41e183c222e4148816111aa29d448f8aaf032a357a15fc2bf0cd917f62fe82989abf32d459149a58526234e1a28c1083c3078403481fd8e5a0a2a0f0c2ef03fa0d544d2816112fa0a445a6880b11aa29d40f0891e83fb255c39688d302c20a2c5a6806905a6247c4be88d311aa29d40ca81fc82db13ac075816c957f184c6b349bb866e26ea0f0c19504fa015c17281e081f313a419b807f01f11a661a58d788d2b0d2c0c1465b812a) (ReplayFast.packedGroup 6 0x2b622abc557147204cc5774557826204bc541400d801a000c043417b8aae05ea3dfc99318c206723dbcd530c291ece1a08269126e279a1a7c34f18511e4e31084a30c8e141c28584c50f251ec621684fc8f5b135c21385308f4b042c10043dd8b820f723bac4330a11140e2768774892f126424b8405098a140a3d0c4ef13cd1e6e03989dd1b991e5e384840901151e4e20284928f1f30a400581828f1b1cb4470478586821e0661f817a8b7f042c5cd406b8b7e16ec297403180d600c4005477998520c240b8477784e626c45fa471f83ce1c7c184821a815f2e0456780af14bd02ee05d8c1702cd1dd626a84f88ecb0d4c61e475989de261427b47558ca20802005c00b1855025e00580968ea3002c56d41eb801607aa0f0c00b03c1045e00581168e97002c4fc4747801628923a1c00b136d16be00585ae88cb002c232473f80162862116c00b04590b4600582d08133002c04c42fd80160bf239dc00b1b190476005811c81cb002c072459580161652390c00b18a91b9e0058c9c8a5f002c297401f8016007a33ac02f008e0e9c6488215072519c601783908c930b545d245d3819a30f4184835e8b3f0d0419284d902ce19a456589fc8b3b0b8c373445b8882127423343f987f2116c643452784fe10c464045198abe0fee013857887e72be4526812f15b90de6003867086ef292c1bb8a5703862cf21bbc1dd038a2922117c47516e10736218827f182106e621884fc8367343c37e40fb967e2e541178ace80271c8400981cd03a206e45e04013802606ec5dd40a58ba601a200ec34d0c9100661d783bb1515004e5db81bf1799002e05280fb00161074586801300321d543a884210e95004e00983f280332a840058019095e2c341bc83770f4a1084254873f14522b7c1d48ae080331eb43d084a9095e1d0c58683770f6628a406d8bb88027149c28c85830b3a138c0d98c3a8017004c550800b003203ec586808500390dee1a08c5a803b149c28c859f06f6138c280801d16fd0dee29385190b3e0dec1bb8c3b07f6279400ec7c90eea161c3d8401380262c3407d4013954203ec009834d0c960cbc317836680271d6400e8013001619d425784a909461e14093873b145201843c787930f2e01645104675864a12bc254878d0e8e1e943db805905ba19d225bc33f06b505164f7817c81f71f1400e8013028a12dc07d40c184fe030239cc4d917a11b9e5d68c25143d134e192864e81f71d945f080fb06da102426980fb056a185c396834d04aa1e043b284ef028a1b9c39c87790eee308c08583450df613dc1b5c4b506d5134e3c084ef012a0d1c0be8c230df626b461d84d309ed03ee3c080fb0f351e0620e8be081f703ec05287c881f719443b2827f02fe03ec3ac417f89b20c9429840fb8eca194427984ef02b21efc190878101f605fc3db47bf8ca209fc29884d3187519be3378c888dcf0d3439686e6828b05145504753821e2e6a112c34d1b5505162568225014a13cc511814517c210ec5e787530f7e13b45ef84f68ea7136426a875297bf1bec6118765132e2f7a5f0c37900260dec00c8c9508252f7e37d8c2317be266c3b24bdf8e5a1dda0a2c709011610245f080a514460d4c0a28bdf0f492576218895c97bf0de41bb8bdf153a0eac5f3c3b315192f8631585da97bf0de41bb8bed0eb62ffa33aca3501b619d2112c4a7044912de557870c86fb1a145d6426f84de315a052cdb706f2004c1bd801901490d6625b8358814b16d420d85d7014903ee07d837c97af0d4c12a470589b21c125e8c4f70de2047a342c68509ed2f3e0ac84eb18752f2e1a38cb4977f0434327465b868e196a4c9c613095a264a5dcc38115bd0df61bb837d09d230025d5c3531b952d1e1a58d9c8f531bc427e473f8f52036c39f417f8f8a1354218827f09f61c1c36487310f1902f6083812f02fe023c05e4b258b0e2ae2590c4090a152c360ac84e518752bc6031893a959b18543204aa195421e92560c2e906c52aa627285069543002c009806315410e862ac83a095430de41bb8b6516e20eb452a4a8589de0d145664a2388621f221f9c4e307e51d6e1dc8a228dcf1ddc3ad899704aa1de2112c37906fa089236ec0750db90e1e33f86e708a10e16227838681c3113c1c2829f01c129a65508a6903a229ea011c53500450e0e256846c8047008c1c149ff989e13da4fac55d1a8d05060648141024d0e0e1e98382930f188c2494045808a261a4dac5011a711c66198816a874300fc23a83a08e2f139c66d846e8cfb07bc0eb81cb1641193e06d8ac914690da6197828706d114c61a084ef1901038e071855f0af111c61a98da6856b0d34325429d8212321416c8c3e83fb0f0463141f988da35c4021802b08e1061e3158b8a827b08344da40278aee07f432780270c5a18ac09e827d179504f6013827d027a07f429c853f0c5a18943158ba715522f3c5e881bb053a2ee44868045056a33fc45e81f9158104f6013862d0c5609ec09e81870a622f2c16d88b08a63061c013827b0c5a18ac5e58539030e189429f862d056a0b8416d8908847f27fc5928b35037a29320c3c57703fa193a09ec62b0aee07f4013827b03e20a445a340e383fa2514496862b0c4a18b429f802701c60b8409e865117d504f64b382e10c42141c4b384e11ac6258c06f8af11756259409e8107021e)) (q (ReplayFast.packedGroup 6 0xa1424f80130076005c292851503da178c2ca8641000a08a401b846d0cea22fc0f7403781ca02b2012c8bf006e11b200bc49f0016061404d80a10046101c12082830026005c661861d0a5e012c2a5846d006e00946a7404b893e330c120804b004e0904072806703dd02b615382f08097009c24f846d071a011200bc03b0882127c24880170e6611b400288bf0c7a0c340f785770bc614bc306804b16522aac05a8a468097012c0de8aad016a2ce2025ca53145e296465b83d11145008e050809b0016090424f81850026110422384931ae2005c01181e10a5e11b4013838d0a96011603181ee804716e453881ec802f039462c400b8b72002c220849f04a231440118d708027110424f83a3130d002e050809b002e002c072849f015a012c057849f008a03940a8802d005e053424880130c4a07e2057c6290c5a11b46178376815b028404d80170016039424f85b90882330c2498407015a050c2f885ef0c660fbc23640ad82a226345598b548017012c00b849f0882002c2038067088e261c1bb824b0aee07b4297408989c235fa005c5b900960224056800b0692310c6c940ad81420614220849f18c202bc66180ad092902be38e8c5908da184c69540ad8746005c24f861d092202ac236803705a203a40d38d770bd902ae307861303d6350a044c3c1042a07cc20940658882127c0ac84e900761c846328d3308d20f1c24989870335002e0c2804b00ce127c005871d1986323c316823e8017002c025c441093e31444c381b48017005c168809b00ce127c025800b191e08fc3198d0b08d9012e07482f1047d005e0c285b90882127c00d80110012063463a825106120c5410a801700c601940908cc3092a103424684e90095019628d80090022018c1c987d10097171c46f4017842a063c0c584410806134427485c704321d2400b404581ca299c00f403d888233dc2a08742807713a43908c18804b03a4168402398a2143a010c03b16d600945c7802107560ee45bb8a5f18a22634055402180762dac0128b8f0a6627a401e8a5f004207740ef81cb03ae2d2c5ae8b3f165e01140258b9300ca15cc38786cd03b2008c1e58abb00660834044820a80cb27a40128b8f03ba2d2c0ef8b5d03962cfc0eb8b2f00962e4c2e68b988097151410785a10346000c154823a808b00940258b8e807b00945c78045165e075401e404580ca011459f4065804a2e3c0e4803d96ba33145c44025815a2cfc0128b2f15de06ec5ae4025971218dc0578a5f171234b4583806515d6031401d8b6b004a00f45ae813101c22b72032c0af14be2e240a38066807b2e240578a5f01622cbc016803d16ee011c2b08c4500c900f60568b3f0c6e2d740578a5f01622cbc6968b07058200f46a481f1005a14fc01d8b6b0752156c5c089f513ee2e5407d81ad0d261c4c0e08b4b027a176455d8b9917260f4c29a85c5199d02c631b8b5d015a06ec59f40af9642071c056cd2714be02b40578b2e815b349c52f80b1169602b46578ace8163349c52f8521054902be0e98b2080a714f401c8392807702bc5c7803b16ba077c0e48a5f042e2cfa025c55300a62dda01dcb8901622d2c4f481c5167e073c52f81d1165e00ec2a5820b1332012c55d80a7159d07460e28b3f1712073c52f80af03ae2e3a0e7c02f029233ba0e2cb89015e2e3c0e58cc514bd014e2aa8551167e2e540298242816302c459780af03a22e3a058c0b114be01140578b8f038a2cfa058c0af03ba2e3a057c0af1696073c56780b1170234d40548aba859f0b2416787150e49085e0178cf88163073c0578b4b01622b3a057c1cf0a7a27a45c48361015e297c10b85de815f073c5c480af06c318dc5ae836114be25fc2b181c7838e2cfa1b0c53d192612b403340af80aa02ba152cacf027a029c55d41cf839e000c020804b14be2cfc5868b2f03860a920e7c1cf165e331c59f803b1616297c5a382a5969634940d3813d157627a40e38b5d016a0a941b08b80968f2c2c52f8cc703862cfa0e7cb0d167e14845a581cf185e297a590caef16b92c3658581bd14bd2c2e0208c2e95df18dc5c44add8c622e5a221c44303f92b6e0138c8a95b30e4c63483e307be11542684acb800e000c0934111818a0b0c0988110957f047c378876c95430c9463f459d864216724cec32d168d0e1601283848eb70ed43ad445b89c2116a3f7c593133914361a1850c85eb28743f742cd8d8e0b3204ec3430139099e17a8266920b278448241eb8b5e07aa352c3210d49270603b89c095170bb455f47fb868a1fea525c0ef137529261a0826e94730d3412a4a1984be2862514c19d117e264a1acc35909f121c61a08d41132d02ae6208b3e810b0c941a084ef02fe0d6c0558870802f062c0048017010a2aac0c68aad002206f40318a2e82070c940814a2584d22862205c4cb0816124a511c6690dfa22923b5c32907d51d263b58748944301dc5d14a09885228245034a198f4202544f7476b80e601d43b54635857618d415949fd895e2c824fcc08b16421c224eec4ef190926de12e8356936318bc2ed49ad867e31fa3bac4e30ee919f6291851b031a0024008818b00c615e40f7c67d03de2cf40de8b2c8f0b09e41ab474d89e2042c3c247498e9201dc3a649858526347249bc2d513491f26024805119e91f1613e80c28aaf155c5208b0b026a) (q (ReplayFast.packedGroup 6 0x1f1a073c1cf002102be25080e681330e241c5806b013202bc4aa89a0837b0cfc0de40e789ce039a04bc34b012e344a0f7c31b019504160878997020a11fa08cc6170569020603e8081003d025e018818280231d5c04b801101831ef451c8798802303041b783750f861ef43108dbf0f8e19440da827f039a1bec37e870705a6308c37286c903de1d8c00887b509aa114406a81190e8a304c3c541ef818207bc3e141df8b62159a0dac6510371025e3ab81df012e03041b783750f5e1f0c21384ed09ae06d406a80ef0f6a33a422841b581821f0c26b84ed084e0dbc1b981b509ee1bf435e83d700ee1dcc19b816a836b03043e184d709da109c1b783730369025e0ef81f90ec6117460f816d0efe1dcc3c5820b0f3209cc16a8cd70d7e0d4c04b86a10d5a14343be420b82da0d2c05641f9838213b40f9c78b018b0dd41b880c483df1e84671877c83bf077c3a241ed86ea0dcc27c81ed0df60bec17c84c283bf077c086878a813302640fe41ed86ea0dcc1ac83010606346a0f0c2670595077e0e0837106ea13b423c86ef0db20dbc15e87a28133111404c41dd808a334a0d1c1e50345070606087c2836b01c41eb86bd19e5035e4ce80d6834306a411540c181820ad41a681b5034218bc6ca41a183421d5a0dac1a115521d5a0d0c1b50f7a077427881c109ba03041b7837506e20ad430b84770dd61b940d0874508a236cc06f877e83bb1d8c0608d1306da057420481dd06e22dba0eec7a3083a142427187af0842030460d87c683b31394681815906da100422b41c19aa61ed20daca39018105be1e1803c818303043cc415d8e12104453540e787823194220815f02ba039c08d83a51ae1039e032801f071611a2062c10f132e041423c40c1818a03040ef81c1095e12a439e87a7039e32f43a740c183be03040f084a302dd03060ee827f03c203140e0879d0e7a10bc02c81d9095206d407387a70db601c40e7866b0e9e0304272808f0ef10766062873d03b21e720e0c1e10ece10cc0e281c083d70d4c05641e1895e077e06287670f5d077606287750f55076e1c9845a81f331ec2bf8cbe818b03e46c480c50f8d07661b7837100b229545b28d0916e103e625780f9038312a40ec40f9997a139425180c50f7212bc3a080f90ebe022c1a981c508020bd20dac36f06e201641df416f8e8a1ef407c8762822f0e441c780031865039e02c836f06e2030c1df86d70cc9031606281db09ca07743d1811701ce141a08bc78b06820424396877d00b2025463c80c081f313c40da81051759039e2578744818b07043ab8763022e077c26d87b50f461084272837103c21dcc19b8c1d00f605bc07c835f01ce01143a280c5008601640288a5083c30dbc2c3807707b1045e3b181c10eae1b8c34f81170ee6161c0c28a210ef9045e2728337183a01ec1af807f06a6045a0efc7a308420dbc1b983d507ae161c0388c1d0ee5077621087a283b707043ab41d98eae1ed40e7874483a3043435241c1885207020e7c36f06ea071e26e80db070e29920e2c4e50a1107061b78373140e137c36e41bd84d223320d0c4f1036a1bcc347815503420c0c38841b586ea0dc408584788277015c172813a835b01d44f3809504da27ba0d3c6f10ed5068e1a181a904ca08c2008c01309d2056424f844109260e9463283c7079200420d0c37306ea1ae20cdc4330b4d01360268c6c83230f944f0418f878213ac04c81590ba613420c6c2691901062e60f843a82d30cdc0b8414783ce095a09ec43319d504862188dc4823b047409087cb01be1fe2090c0d901ba20fa08ec82d0fd2036c487403b8abe009c6904011802200ea018c011006101ae008806a822f00443c740978022025a07dc01103d503a600881e081cb004408b40e180221d2a062c0110e8d02d600885ae8163004423240af80221cfa056c0110459026600880988157004417e40a180221cea04dc0110239019600880e4809700442ca404580221c8201ec0110a5d007e008801e806f18844d0402594da00945e381bd154d00960eb81bf14ed008e190887080370c5432640178b6a3342008c72d0cfa1dec29485230a36004400d852d0bae36fc3b0858b02561eec3c48095021e2b12005cc9709a100260098441093e16e4005801718fa008c2f385770bc6105c20c8cf703da133c00481e11a220e542354009831614b4004818d0ea21c2c11f863308cd008e24f80250016012c661830d004600da01dc1e1007500de14186390c26350c0f74025802e31f40058283093e16e430e8025006e00f42f44025802e31f400582830096127c314861d0046004c2f281ed008a14bc012854d071a07bc0318047061a35c2012c025055a0682022c18b00220024022404b8b72002c00b8023093e31f4141801300ca187456d86410c26350c04d85e503da076c02581e0813717a42d2874280cb127c31f404b80122bc2011c01319fa110424f8c510929005e0058283050a0904050823d048a005c24f851b001206440c584410046018c0258215063a0e4c11f863308da119c0b482a70671012e4e689cf037a260201bc5a50bd1008e004818b0089005e0058245047a028404d824105060a1424f80130882005c305861303c202ac0f680650bc60ce40f7806700c60394003802f08d20a64264831c802f008c0058245047a028404d82410506) (ReplayFast.packedGroup 6 0x1262125c4c506bd04562db89bc803f045400f42458dce0c72120c4ef0cba1e8211bc14509660b020cccc0f1b1d003e00783a6832f09642f54001832e06640004229864610c426b80770b0e08dc45284bb07b61b8c364869f045108de19186fd0e0e1a5c3648229835a0bfc62d41ff81ba04da0d6c0770b0e07fa0b6c05705ca04e2008c237002206b40b688d104be23ec13b822912f505b611b81ad00220c34197816d04fa25ea0d6c245002105fe2e58cbb0b6a186c05085ea8227044c0c1401180220d8c0bf401182fe1dd40d68849002223444bd8073060625b20d6c2371aca05fe0bf8c1b035908f61a58daa835b25e44bd817f002208dc396843111a223ec0d6870506e506b604780950e12222a0bfc97912a605fc6db801111a223ec19f85d711161e8461186bf06de20720bfc011046e25e44a9897b11a20bf4328833f18b61afc36086c5184619a433387a11b9a222c424809d0e1225b404780770b21004611b8d7b0021031619786988023004411b8d8b0e5a23ec11b801112a625ec062888b012a359442484af14121d9c4b640c5818a1c22008c01102fe0a1c6b5823682ff1cb44bc895311f60cfc0bf888b0f42308c35f81ad10920c941b78356835b25e447d817f111606b460f896c835b1e8461186fb09de135c120417f8bae0046008832f1ab225e44bd843111f605fc44584ef012a0d1c38d805b12c905fe11b82fb002300444bc897b0862254c32881ad02fe0f2c0f882bc835b25e40d6801082ff222c0bf8c1f109106b64bd89530ca210c447d833f183e2124192835b0afa1b1a058c60f016100464bc897b086208dc4b6824b06e2222c0d688fb0022246c1ba884900ea1dac3408667047a02fa1bac23712da089412541ad89de10c40d68373844a21221b8c18512f225ec21888fb0e1224e46d281a908762ce2125c97912f6254c328824b111613bc45287070d920d741b7c2db1271092e1258651037a0d84424412b808604aa1b2c02f02a100ee31e803b0c810d8e6c5823686c30d4c05680eb866e03aa04cc46d03fa11142218353013108a61428d6a831f0cc40b6c2ef145900461408ac080030004008409d82da13ac0c7818104521de200ec1a9046a02742d4861700390c066658dcc85f70bbc676424584f2254a11bc0a90eea09144a9827905fa0bec4458807048a254c04a834112720b7408481e183c205dc30b868b1846191c35386bf0b5208da0f0c34105ba04240bb868b0d12308c35386af0d7e078217dc72d100e09144a9896d11f60cfc17d8849064a281c33486c105ce0d5a17dc0a90f2e0712122c24504ca0bf2122c96d0152091444582fb11f60d24070830110910bee1a680e105f62122122c18504890c3613288fa860700142d18b2486030bec17ec72d11f50bee03a809505f61644410897a85f7025417bc6610cc6267c33482f707d50be60028abc85a3181c39382d08023004428842d180221aea000c01100010b2e22a81fc858b0a1c1b242c1812a02fc330866318461af46ae89e6815302a44bc42bd937e284c463425786862612054c0a9100e095c4a985d712f60aa613f8651054a2642153c07106fe0f5a152c6c70dc206d211bc2c5046d0a66134833f03ca16cc40e428389ce0bd2133c2930c09095e4bc872d0152035c47d8939056a185c403884904ce246c08f82d90526095a133c08b141624e447d8807183625ec218834b05d6015c0d482df13462ef43048d0484af27cc302424b830a23ea122c34b030630a447d8807127218246d28a10815302a44bc41af85ba26aa054c1af0e5a02a2121c08f002d02de20e81048153201c445895311f613bc1a082690f42308c35f86fb016e234412180a906ad090e19283211092246c60f88c512da1804120c42709ed02de40e80a985ba24e2042c59f010a02a405b8864835f25e439681ae847b023c1ee41af983606ba0ecc34d1b3906be403888b11f625ec277843101c903de084875881cb02541a3805704ca1c6a027cda5035e013c68040e19aae13940ac836d056a1424554840103b2367c26840d381ee30d46d180ed098a01ec07081830622034c072423b90123212118c64b0c3602c2116c2ed13e108a603e80e083db09ac0e7c33f1901070621b8105997616d430d85cb014203ec2bb85e881cf0a041758362811312a404440c593fa022a060c1ed1341004600880c50f320c9406081050f160b6c5d240c181821d143608669002207041148c1501aa039c36386e10d8a1b6408284d906de0dc43b689830f7a110424f81cf0efe184c39987af0f4610942b883bc845303143cc40e7818203143a2879901ce1ed2060c6c70dc203020f6c411030103060608353020a00440e0876d1b961ef2060c0c10ec503160608763069a30a40828371141e022a060c0110382136408284ef018207b416d878a81830704277878b018a0302105c10719e107ce2a3838e820b082c060820b03e6041210bc34d040f320c0588adb0c9507ce103821703e61d8a103c5db0c2e085c0e080c1086200440e084d906ea0dc44ff8206842f070427680c0820b1f1c10b820b0bae36fc60d8cbb0f2a1d7430b81c109da0dd41b88104842f082c3c18c1b0f0d082e0e08651039e070432887c70f7a13b43c580c50bae1d8a0fcc4ad05da264c0ce86130a9618f405587bf0b5a1fbc45f41cf9b7e))))) (q (q (q (ReplayFast.packedGroup 6 0xf642798427035a02f40b1801109da13dc37d87010dd219642eb83d7014617043b88ce3020e185c23e839906e10f5e21388eb0a1a0f720b1c0bd035a0f6406b8005084e13cc00884ed0bae168c0b1843b096d058e2138dc5090902f605e845709da135c21384f70dfe19dc26f892a817b06b406b84d708ae109c27684f70dfe19dc38086670dfa1af433486fb0dd206b41a982b50462185c01380bd09ae109c27684f70dfe19dc26f8834817b01d40b1876b017a11ec25f83db07ae160c1bf858109be24220d6c1ad099e1cb42374467867620820d6c50f084e0f6427980111836168c0d6889108ce10ec60441ad89ae109c27684f70dfa1a5c37d8c2313361e9417f82f30e5a23fc0d6889c8a1f0cbc28745158c5e0ad2288c9971155143e1a682b506ce18bc5c542c186860b02286c5a90115095e30b810d04ad13d6266887c88df135c43e84cd11d50a9e2748173054e11ba201c4ed080613e213dc3e504f6219a160c2df0581137e08684c289bb01d43e244cf87b20042266c3470f49132616e81cc840310ac27e41b3864a1364277834109f20d640d98200835f0c8c0d744c380ae0b7c09c41ff85b207fa25dc2730451121603b8485157112de56180751045004e00980e8896709cc19187ac87b31cb41ec449b883e109443f449990e60b7454f8ba480f3206403c885e88ff036c23f448d8df61bf46118669190a260c484448b8b0e1094245869d1b21122e26b86e10dbe13d21ecca3907b112162c3884c88ff04243c04479883e1d6223bc2df034111b603b880e88d7236408f882688d3161c3ee44678b0e217a1ecc44907b106ce09881b287ab19444b841ad84ee06b20e6c65103990dde1bb83d488cb05646aa42058642081222bc03f0021076619681d8870b14dc1c242cd86460b320bdc34102f50cae195879a888f0d043aa437d89e20df2222c4d909ed108620f8968882f0b74498440d89ae047213dc27b1321100e38386c907c90f764ac83dd11790fee3f98c8512490fe647a889d04e608a41f7c5d711fd0fa612e87da87cb098c4c843e3867e097462b43dd8b0e09842ea43d99b7e13cc01f83dd07aa0f621eec03f06ee13cc1ecc28d08762d121eac3d511d209dc44943d584da097c45d43d38c1a184401e437784fe09a4139889a80bf017c1bb42458bfa09121e8cc61103e086a0dfcb3b037e2caa032c06502a1017e02f8c8e879314e466043c7805e00ac23443bf8086011c6b843a5886225c21d0c62307f507262c683a10392276a1d0cb2d03762cf21cbc02f072d0e7e0998a36873b144c68c4313899a0c4a1cac517070f147c2bc437589ae20021b9c5f7159900fe51c803e86bf13cc21d895d00ce0c7602b8a52862717fc18e42c789ae23d2102c329107504ee26c866e816b19dc09d403f9b7e02d401f8bd704aa0c5460f821514c60c34163403f807e02d43288bd71b7a095449f889111fe0c5419d82690f42081461189210d7e0c8468f40b5816a127c6de862104aa159c18883090626327c035860f0c7214e429f828f043502d65eb80b516920e34163c72d11d621f408ec7a109de1a1205ac0b517ae1834199803f0ca21cb412a856711fe22444ae806b144a01c41b940b597ae00fc328872d04aa24fc19d88ff1242224413487a10642350203dc441093e3452030c8e90f4221ea01fcdbd00f600fc030860d016a067c2bb8b8b094e019c163403f80c201ec01f8b8a80f701ec030860d04aa159c18a811c86a3249c492838112450c36218842d12850c2e3d088ea858f298459881d7172100fe2e1860d093e0b1c186854f0aea0e8c5b68b9116f214cc1d585730da600fa102c60d0c42191c325811d86260c4419985cb00d60dd40cf8373040a308205ac0fb016a0e8c08e42c7871e151c482424b8882124c0288cc2843309e41ad418b89fa10b4420416b84d212da042c4d9010905a626c883a82bb34ec10e411d878210d420941118f523222030cdbf00c103062138240817310b44b1406180c213cc4f58215077d018617e8060814f0c2410c403f88e60e741cf8559007e0e52030c06101fe11cc5c5807b078201fc5c18aed13d6047405c8b09014e2de40608b990c56120c5c884d107560f8c5b640c1807e0e8436a830b02220b1a053c9eb078234e420383e915a22af4053851c817327ac244848516f20f8c5b683ad0a3901fe216843112d101ee27983be80c301842538dbf09e6307c05c40619b7e13cc030807b00fe26ec05cc43b12ba2dea03fc4f300fe01440ae8c5880ff36fc3108493070e020c018843b0e6901ee0308dbd1b7e0cdc279848900fe26ec21d816b00f60d7c3e48cab19e901fe0308dbf09e601fc04183be80ff36fc2798bd7183e05a421d87c918b101866de8dbf0c420cdc279818b06a205ac03f824b01820e946558061051e02e2125c24b09350d466df84f303160d441dfc95d17510d460ac84eb01060f041fc4205840a0d4414743bd84d209fc3f043958042122c584438d8862109c4a443058fa2360c1824387898a05a21bac59b0b2600f215dc2bb0c520aca1b9c313033e165c147821881372a743ad8be717d901ee03d807f01350dc621d841886df09e439843638642192200fc11b003d0c3605080fb0aee1602181c42d12810bf62538b8a858f0bc45af404180c232340208180858306a416342bd874a) (ReplayFast.packedGroup 6 0xaa410487e30fd610c432882a508ae13b4214837506bd10a621884ed0ca210a41afc4fb0e0e1b241af835c8853136426a87cd132a200a152c7dd0ca20a941f1442186461f7220cc61318cd0aa61548402882f170c1aa827f0ca2269a209c6e10f61100e20185d71019103e364836e8817136455044038bae056c279829d127e23fc19e826917ae176c054861709da100c21e843f03fa25d2201c2dd021a11ec37986c90d6a178213dc27b0d850196250806487f7366c6a685ea87f30f042738c6f1896321a1fbc2930352265c0878c6a82df0fdc637838902dd0fae6548a9a83972a8c60581cb17890fa6047866c87bb366465842f7864a0bda1dec3bd07d21fd21dec26b04c21f6216dc279142d070616d82e10fc903e619f8263142d022640580f9038202221afc2db0fe10d664cb87f08113202c07c88010fba01dc21b808910061ffc03383810846016c518857f15190bde64482e108c508de13a8022841309b41de87de81f3202c07c880d100203843e68075041200142d184691571082640080e10f9a01d41a68d730fc609b410487d31a261a5404781070b2219843f886a10d5a0072070c2b506da056427280e1155214242008bb484130254136807505ee16420a2c72d0fc503e640587f701f21f4c0ff87cd064a1fc419e880d100209fc50d8a0681f31fdc40687f1067a200407c87dd08d209d421480770e5a1f8c04a823681f305d43fb880b101a1fc419e8801085209fc39687e3012a28243e684e5066e1ffc07c801109e2265c01181450d0e1fac03886e502e61f0406a880309b610fc1c0845081f31ffc39688010ace0d6425186210412102c232880301f20e0456a41ff81162f5c27281fe86b3128c31084970acd0bd63108567020e125a14ec35f00df175c03741ff86a61c2420782f480df0f6403c8c1b12da13b4051888503860f743448c230cae1bec0ff8917118a180427b841d020a01ba01ec577007907fe03c8c1b110a24c41ec896d09da0f7461186bf0d121abc33b81c3014607fc3fd829d05b2185c06a831b06b20cdc651896a86b3252c47a82f31195028e0e9807901460d641eac3d512950f9616e8263193611da1acc5d701460f64092807912da070c1ac43dd975a0fea1acc35915f20e9620b894a86b30f7457f40a383b2028a153c2d904570f944c141d380f205b449881d312960b740e685d712e105b60ec83d900f208ac0e98917002213b4498810d05b2252c190833d06c60d6435f86c7096a1ba4370847b02da185c698422b8456035c1ec801100f204940e18917163a24c416c8515161d08ae03c83d909e602a456381630dfe19dc11584df120508ae55f884483a70f64092807912da2c240e1c10d021621ba0b6c3a509f903760b6882f01ba210a0b6c0d901b6245208fc673098502d6344867702d9028e03c8845122e047c06c80b50cfd01e61ec84d7014601e432883eb0386074c2ed861712f613b449f82dd021a109c27b86fb0dfa1bfc35686e90d7a19dc3658c3908f604dc4908975097e10f406a8335054d070e051807907d6074c1fc84ed0bb6185c32884d7109a24fc08681c3084213da0e1c32505ba0cf437d86ff0e0e1ab433b86c9045604e40e1835687f3028c1ec807907d619444bd43eb8bae074a1edc2dd05e5074e03c83d9084e074a037c8210b6a32ec184861708fa0e642098419194a01bc4d942f386460cfc4db41d389ae074c276837d07f1074e26b888b0682259423c81091271039e0e981fa80f30f64179895300f224ac08680e7084e176c30b84ed0116056c26b84f70df61ba461c847b12a210f427484d1081e1c22179c07901ae039e1ec80e7084a135c27980a909da13dc38086ff0cce19dc26f883500ae1372073c3db084213cc1ec80a909da0f6c26b84f70dfe19dc26f893e80f301e41ed84d707b2039c4a9887d02160bcc1ed807912b2039e1ec80e711160fac26b84ed084a0fe627b86ff0cee137c43943eb9122039e26b83d901ce1094008810b0eb20d1c1a2837b8e5a238a073c331069a0f644bd810b024a0ad41bd836680f30f6c03c887d07b20f6c03c895309ae042c07382f3884a1d641a2892a81cf0f6c4ac807981ce0f6400884ed09ae0bcc21d807885e7004417981d907f10bce08584ed09ae13dc3ac86fd05e60d1c33483eb0e5a20a2073c3d9002213b426b81d901ce100c21dc6690dfa126c27b440390d6047c40c40e789da135c08580e707f313b421283f90d121abc3438669127e1cb416f810b08d60ad430b81a087f3321438883470f19039e3ac84f7068e0d1441a848d01ce238a1f2c0d915910f6e2eb83da87bb18bc65d43db983621f460d83d900220f5c26b8821067611e420a42a78c260a9a1ebc10d021621b21bdc62f15fd0dc637f827b8cee137a051c4d707b20dc4396837b014609ec1ec83d706aa0ddc60983f907c622c21bdc3d9014609ec1eb84d706f6058c37d8c23175a12621bdc97b11a20dec44543d78bae135c410872d06760dc426b83d70f4a217c1f1886887af23441f188fa84f7135c1ec827b06e31b1c3708163002109ee051827b0bae05d44df83e5017a1324471427b8146135c1ec8371002213b427c86fb0e0e308c3648bad0e5a09ea1b8c9fb10420cec09280110f4a2c24201810d10c106b6086887282c713b427c40bd912226fc47f40a389ae)) (q (ReplayFast.packedGroup 6 0x1d3416e893509aa1c4434486770d0e1b9405b408380de221c439810d05ba020c269881881070ff460f80d510be04dc33c82f280fb21f404188c500f9058e63783c30996184c0558647052e16c40b74083810621f205bc5bf0c2e11cc279824708a60b4c30184b10c79020e1a3895113b216fa00dc01f029a015400d8083047a1fdc05b880d067e13b4135840b0f9902de3fb88c50fa6203440184d5088e043c3f84083853a058c0cf83470e22308c35f80830ca202dc426832501f224fa05bc651033e0d1c05b4083833e1c44343810b053a020c0b4830d0eb1020e372819f118a020c27589bb173a03540ef875882c705940b18167099a06cc5d68c23109a1bec27e842b17e5059e2768891067e09ac205881882cb058c0b484f482c7307c14e401b803e053402a81af00360ef411e87f7067e26bc1ad86bf18460d643e9401b835e11cc0b1819f068e042c3888687184619a435f801b0ca2235c17982dd127d006e0cf829d107605a4354816502ce1d6451a80d500e210744a886130e2e0fe4092801b05962bfa0b1c16309b201ac0b4882304d20d1c5398bac82c713340b141af845a06bc11ec2bf0fed06be1de81af068e1fdc11e88c5100508f627684d5084231fa116c22d035d02de05b893e845b042c2398125051a0ddc57b41df883a2e744a88403190d06be0cf8163118a06da0cfc8910ca221f20b1c19f02c61c1c36487d510f9007e00f801081ef097c658401f9472007a040c4d70181007e00f801080fb05a44a2842d0239007e6df801e80d7136440c401f829a015403e808112f60f64306862104aa159c18a833b042a22444ac893f003e2134035897509de203416e847e803f007c05bc4ef101a0b74084876f0f02308c06a86bf13760bcc46b40818ca2254c1ec860d0ca209542b3887d12560c5419d8215173a02043fb806b85da01ac05b408181ee10ac4a2401f894e007a03ec011029a01f44ac826903bd01f60a6822d035d007e157833509d6278c076817300fa020400f82bc845b09ac0efc03f134d06de26a8886835f053402a887d035e22e40d041af80aa053443e803f051a0ddc4e98215173a06862188240833f067c135825d10b9067e43d826110a9067619187b2829b02a446d412b845a13da07ac32d05da03b46d5871906221522054c1d90151034e17681df016e159c2d683d2816f129c2c440a981520bb402a819d066600fc05b80f5095a2a2c14a814d025630b205bc19d00aa067c0698869034223ac05b81ae834321a44758829018a02120cfc19d08ae02a402a80ed137621a4475809911ea0d042138759021e238a0cec0a905da067c0ce84ad0c2630b46a48640833f015443484ef0342034c0cf88eb113a23e441483410f3e19ec0d78c23084e05f42da8a0311e9067e06280d3033e22720d0c05510d202a419a80ed034223ac04c81af083a109c47a84eb07820f3c0b941af91c60d043ac810f1b7e23ea0d0c0c511f2227426a819f89de23ac47f834102730c8c29340db93b22e6a069c4d909aa2092054c8db03b202a2064c9dd11c502a602a80a90fc60314475886911c601bc08482dd13ba1a1c34486690cee032441484d9064a059406a80db083223ec09288f306fa2bfc57c8139077618dc58040c990d223ac47189dd18461afc16e834100de307c40e889c818b0d7c47540a98fc6015405481d310d2307c475834109de22740d788e2815321a447581b31051026626a88f880bf1bc46e6405580aa017c4ce88da80bf015404c88ea80ab0154054805f0132031448640c389b2032202ac0a90186026402f890d06960bbc6b58a27115220c412c831f03ca373403984d90d02013c34d8c2903f6023c0c980bb00aa08fa061c0a9047a030a054c0a900be02643f585db036e243422b861709da034c0cf8431106224241b88444833f241c16f810d09be19cc0d040d3865e0b14143862f00ce015c1328a7a8187017c04c890c8153017c3f5805f0132067c0db835304aa13cc2eb80f1015220c445484d909da034c0398dcd0d0219a433386fd018613dc2e78910833f017c04c81b709e60aec276819e857702a451c890c836f035c486419f9062372445440f184da097c45340978662025a02fc19f01e2017a0cfc05f08e202642eb8377051a282c59981a91255032621885dc80d71844035405f83b20d4c3868a1d00be00fc1998127052a03242ed8231033e0aea02fc353143a175c14685db046206dc013805e881f0a743fb4403887e20120b8c4311099025e2758d03012e05c21f7c42d09ed030e02c842d0185036e3f180db11f10d7e32888fe8657159456942bf8ca22032114c32304ba30c2104c28d06ee2d320f5c6e109ed034e0f2832a813308240f5809901a6115c46d84ed067e0aa41b0883081a707ac2e1835506ee082404c88db06aa32e4328816b0d8219a445482291b9a245c04e88308133105c22b80d309da026441488e3067a0aa204cc15b057e2b1c53180f5095a026215fc4ed067e0aa441a84310ca213ec20787068553194426c83250a4d0a965d582a48133184c04c41eb83d60fba116c42d11e507ae15f8209055203c61a98231045a03c40f542a985520afe2eb8920855309a419f820906aa0bb42eb828d0116282c49f88d70b520c8c0f2870913aa27445a18b33011e0afa152c4ed0021082620185c306aa) (q (ReplayFast.packedGroup 6 0x5608c8014813b0d3417784ad040d005600a88cf0162005404e81a7054a208a04ec2b9002b02ac00a801f013a0cc40678b31032a246204ec0ab013a221c277884701723712055c0ab0163089400a40ab81560bf400840ab89da372428186fb1846027412a8818802b02ac45e801509ae02ac04e887d09de109c27d87010cce27044a240af89da13bc43b4015815600544a540ab818602ec05780ab1186135c00f812909de107c27d87070d9202c2061c01f015622a205dc0ab002a232a057c09d10be02ae05584b3015d02ae05780ab013a36fc06140af8156005405780e7002a027405d888481cf03bc3e88cd3006a0c12055c0ab096600544b680ab002a039c19184ef0f6623d2073c0ab002a007c073831b0c2e245c49b893081cf245c4b88237126102ae04e888b002a0274469832309da02ac396884f10d2109c0e740c38976224205dc601047d02ae00a82ba802f09d444540158156005400b40ab8df6308c00a809d015636f4185887c81571bec6118015013a0266008826310f9005e3d88944802b02ac00f81290186005404c88a9017622c200ac0c3068213bc00a80ab003e1bec3838c230d9213fc0be8107011e33c40088997002e04a41ad827f115d030e05582b8802b02ac057809d01ce13ac0ac80150185039e073885b0a0600446df885704022172073c6fb1846217c277834102fa023c00f812904c2149c00b88d681870d04277801f0252098429388d6815702ac1918a490d7e1b1c61186e1013313bc27f81070f6602646788011132e0dea04cc4ef0f66030c0088dbd013204aa061c9970a0624d205dcc230d7e0d8a055c3c1015e13ac04e80bb086a1cb41e78cbb07e20fd42c780aa81770274135401599be36fc3968017002a17ec65d40af8176039c26c80af17ea22f2057c0af011e02ec04e887d018613bc33d8c2308ce05f2061c0bb12b2039c05d80af011e030c45e40e7907602ee0798085013a217c07984d90176317436040bb81e602bc047832509b201cc5fa826f04e61ddc05d868105fe1a6c07340f3815e023c00f80f309de0d040be8c230d7e292440d8321043102be04e801f022208b426c80af04ba215445988a109de109c09c425d813a044411680af10fa13bc1818dc4815f005c11684d90222027400f82af10aa228445d84ef086213ec37d86fd184619a464488b5015e0972157c22d02220abc277812112b10abe08882ae845b20ec088c09d057e0214088822d05f1044615f8017010a027400f82c510ba214421882c909da0044057811110b50b26042885d05520cf442942c5810a13645fa86690dfa06d215fc82301e6292436386e103150af61498c47132d0aee04e88848573027442f42af813a21f2152c4d909de371c64441df85aa077a14ec33f10d1069e00f88a881e7027440c40b185c2287a056c15b08860d4c058835301e602b209cc1a709f5027604e8119895a2e2a07ac6690ed503ce079838b0705027607a8bab013a046400884ed0c02035c2eb88cf12a224d44ba833d027104660c2805509aa03d404e8bab01ae004427685d706ee046414e88bd12962564193807709150a7600f81291359046626a88e3113a23ac47f8327057103d615280f5030a046444b8a0b115a06a45a041199b92211c07acbab06a60abc08c801109da140c37d86fd0dd219a464480f5053904661a982bb0306004408381190a050aee41d82af89aa004427685030dfa19a41578c89064a372402a801f0ed2227c45382b9867a149a157c0110a061c1c36482af06c620d2157c0110a061c1c364801f103609bc19e882a81eb060c08380f4853b007c6e488a084b7061417d41198df61ba407ac119131102a612d8195174d01ae44884251109007e00f829d05361cb402a816f11a61174035401f85361cb400f80a900aa0a7415780f509da13e438386c907c621f207ac16f01ea0a6c396801f09da0abc14e80551b922062157c29d05361cb402a885e853b05bc15786b705390abe0b7829d1452298a14ec29b0e5a093405442978d6e298a14ac301133509ae13581b5836a224213dc953021e24aa13ac503110d09ae38386c9026e09ba131c9971255098626a88ce84bb144445b423f864608fa12ac9971069091e6de8010847f09cc659422d88da205442c41df821e05ea0d7c067147505be14d872d0035059e26a880282cb0a7411e84cf09da0dd440687d30fba1fdc400832304ea0d042128c8082c710c45424137867a21ca02fc05f0889036e5528a4308ea2a5a05bc631057101f6098839e80df135408e401b83b2007c0a68055003601bc03e833f0fa61fc44cb810f18461afc05b88c50f9a0c9407c40b781b6200a041c0550fa501f63fb806f8036170c00f8473029a015403783cb00fa020c2268613016e07c42cc81370216049458282cf160504de04188c5067e2064192826305ce21cc13d8356816f01540a6801f003601f404188c5016e007c0a6833f0e22308c35f86870cd2042c03789af0c2611342398055024a04dc57f8b0509b230545d782c906fa03540388723083a1c5c395838908aa058c2c780ab00420a5c2fa804b0a9e03e430c40b790be21cc08682dd05e61b0c440867717dd020e19f80830e221a1c61186690d7e02dc531837d083a041409b8a65126a0f6c467413790460f6c41a40b7867e020c03783fd01aa) (ReplayFast.packedGroup 6 0xcd407684eb02e601c412180be8097007420e804a813b01bc1928001029a008c03c886b02de034c00884ed03f206dc27b87070d9203e4439404b820a012a03fc435009501be03c8023003a21f2011c06f004601fa037c09d004600741ea84d70e5a01ba04ec001013a05bc04f80c5066a13ac076817300e2028a062c01d004600040e784d90189028e51280a2813f02740b7801d004600040638335183e13ac07681ed02e601c404f40c7803a00040b480c5823a028a04fca1901450276011801d0002098a037c001023a0532011c72d00461124011841d020a008c20e801d009716d465d85cb013e186c025402380020534011816f03f20a5c08e40238002008c0088457022a159c0a685a9018a22a2011c023085a03a2011c0010146008c000840d122d008e000802313f6053404e806f12310276000802313f605342cc84e7013a0c5c512409d803a000448640238002008c0a6831b0c2e027448440238f42308c37d80c7004603a60008912818f1e84346809502aa007400084b9121a22a41668908818b097c0b6401d83b20074000886b0123022c2e08054803b02441978d59000205341328095147200443d0868b0d4e1a24357801d00022422048c0010146306c000809101e228140b640a38e5a0532048c00111510076087801c80f3000402fc76900a9016602c865a804713b41f740018e5a000427980a900462f5c00885db0c2e017c08880c500f2194413481d1127d01e600080a9018a13cc02f811100462f5c00884ed0bb6185c0ad8079053608640e784eb1256337c0868343087a34fc4c2405f8e5a02a4000829b00be008c2ed8353018e073c26c808b08ae13b450580910ca210c449582930146039626c8254818f056c19b8a1d01d6044c12240a3895a187c2dd823101d2009c56d82d3051e09846474091815200040e78205004624fc4ac88ff04d20cf416a83570d8219a4644876b12ea02b41ea40238e5a0004054819f00be115c011865111d6081c0e94023800202a40cf805f08ae256447f8269004624fa02fc72d00020244328805f12560a4c05481ed04ee022c2d48327051a23ac1a181e50e12275405140918e5a02a402f8001127e022c2d485db0c2e07b41bb8090814727441f4409192b223fc16a86a5138a0a6202fc0a9000207b4193805f03a60a4c396819f03a60d140f682770ca2055414688eb0f4207940b6868d060e16a42e486470a32285202fc0010152067c0e9872d015200040f6837700be00442b385a902da23fa02fc0010152008c4ac400180be022c2d485db01ae0d340638001065e115c0518d730862023c0488835023e20a2047c61705361fc43f1826d068606a40ca86b10d4e023c11940a38152017c06b80c7000203dc22b408f83c608d404781b080031cb4063805f011616a42ed861701ae056c51c80a9002213b407b84310002028c048883510520a4c1a1810d05b2261411f86b3108e1bb44dc81fc80031fc43f187cd00021f72063c05f0152096a02fc0c7086228e402f801109da089439682b50c2e05f407282e514ea1fc20bec86910e6047c3e9416d8f4202541a383dc81cb26943f880e511c5031e51c805f00220894054893f09da0ad430b88910476203204ec345021e0dac3ac405f80be0cbc66c828108ae02740d6823c813b017c1978cd90502115c0c4828108ae13b40b68431018e027409d8886818f10c426c80c7013a24d410388f882db02a4448828104b2115c054836d013a16a411687a1012a1a1c34586690d4e322411a81a91265017e396805e81ef2134406817d127d017e02f8a39002203dc218816d031308dc414416d84ba02443f182950fb9017e3968189086228e400884ed02da206402f885e82db10c404e8a63056a185c0d58829068e05b20d5c0c711f20a5446741898e5a03de51c80110152235c448884d052a23fa063c4ed0cdd024e0aa82bc812313b439c400186860a4c19481531b9a01cc0f2825f0cf61a0468686a10d361304321864501ee08cc0fd808f0122024c0c481ab0302000408380c683d31e8404a83470d161a9c50280f6810f086c10e854d03d200d41f3808684c30ca414d81930d56348c130411f8526043408f40a9983602a208fc11f0581099e3fb823b125507ae19082e10f0902a66df80a9007b1cb465d85cb086a186c08282890079065616b826681531cb400885d7032a189c20e829b0b6a32ec08282890be20fec444862b015106562768195058e21a427b86fb1846265c471419583d60b5c4ec819483d721cc08e84d712610656276819504ce234c0f586b284c72484328890c84c30a8c44a425d8fa605f443942558cde254211fcc4d131108f6471882902fa1f8a0d6c1ad046e05f410387d282fb13640be41ad8fe220d40d68872846f20641038834845b219c470814d040623da10cc4d9121a05f4495420785ae06520f6c8bd0ca2235a0e9c93f0ca224aa0e7c83b0ca221320d6c4d91795069e08581ac807b012c01e4195868e0fda01ec5ef0be616b401e417d821a0a9a0b6c8470ea620d203cc3d500f208f209cc3210176203206fc97501be2482095c373070e1852094c0bb1051044611e880a81e709fc50440e7825a05b2067c12d02dd006e14d801a818704b40e94079879601e2051c12d014502ee32881ec8173194429340b185de053a055ca390021)))) (q (q (ReplayFast.packedGroup 6 0x1841a98045025a0f0402c847309da0a0c1908a63011d018602c804b0002018426c81b3157e351422b807e80c3012c0378059008a0184123406f80b2006c025800100de13640d98abf1a8a115c431406f80960164022801b0002018422b820880c30b8c000859d0125016602c818500b2056c022801b009604b400080c305360f040308abf01b2004422b89a906ee0a3409f4061808a006c41d40598096000402c8061157e091a030c045003600040258169102620e4277843109f61bec61189dd1065012e03085d700960614030404b813a136400d806f00f2000440687e3009610c404c8138813b01bc02287cc80f301bc00d87f680df01842eb806100de01e40008015137e0c8422b84ed02ea011414d808f013a02f413481bd067e040c4b880ad01bd02760228001002a115c2768321137e01e4047809d015a02e419f88f51446281a04ec431064202ec09d88f8811f21340b8812880f3011453180ad158d01be03080450036000400a816908ae13b441d89590862039427d80ad0dfa03d44a54061811e018419080450036000401e8ac700f2005403740799976186c2e585b50002041405080fb00f210742bb81970a6102662768456811f0184022801b000201bc00a84570642011400084ed011e025c0ef8085106901be03787cc812f2064154889080c3018400d803d0e5a022e00d80010156046404c406180c2006c0008457013d01862398045003600040b4887d12b224ac13d816280b3011400d8169013a2562022c0610bae022c030804500b20b8c00080c31426006c000837706ba1b1c37087b1039a25a202cc06100b2203403080590002011404587dd09762004190809714261f8a04bc00102d61b1c37082010ffd022e03085d700c201640228c1f0002030c40682e1039901e622b84ed13f6006c0008821020a0cec20e888d190101860308045000201e400a808b10be1f4c13982e306ba1b1c20988808117000400a832109de02bc3d9814480f301e402283210002307c4fd8457011613b404b88d3110a21a4213818c812f13b4000832103be1ecc471407f84e609fc42e407980360114030807900fe000400a8097014502be19082e30b3a05ec1058010812f13bc022832102b2000410a80110b3a077c3f8407f800200540b24079807e00442768c1f008a0c8403c889111a6023c05c407989da0114190800103be24fc13f87ad126101860308dbf0036018401f8045064236f41bb800101160d6c36386e100f213bc0da40798002022c1ad86c70dc201e427c406180c20114190801b002213b439688210676025c03f8001002a13b40618601049231fa04bccbb0c36208419d85cb0b6a00043818105014203ec300841d0aee065c6404061802201140008061002a025c051c7d305c6073444840978002005427683210b3a0d0404b816718fd01860088c1f0c0213b402283210002023c05c889103be24fa022c06117ae0112030c01b008a175c4ac804500220164218801b00021fdc27e86ff0cee24ac16c810d17de251202cc00106c20052022c15900c2016431083d9088226a424f824b078a01140ee83e118a50166030805901461cb400d80ab183e01fc4ac40ab8002030c45c87f30f9e03043ef40a389d2006c0008015095a03bc525833700e205cc055872d014502ae0008cbb0b96186c0c380fb02fe2bcc307820d181a0a845d940a3800221ec474838d0481016600d80af0146103c60f805919c6185c133887c80b3170c0578377086221f43fb88eb00b22512051c01b00020054038872d0139018600d800100c236fc6de803f0411018604c801b173a00040578c1f09f21bec61180a30e5a006c03f80608147006c3968b9d013b000404e409f802a1fda04cc01b173a0f64057809907b20044000850309f6109c4a3409980360f6437d8c230131027643e81a111d5025e13f82730fb5024e0e68816811f0d0409b408b86820a7203cc4d5000223e43d981b680e322e45ce8a4b02d101be00087f7010a1f4a025c7f70fba1a0c3f1401b8e5a006a00ec001002a007c3f5401b8156000400e80e70036025c02a8c1b157e20a40b882b509fa20d430b86fb05260b641a1810d0cbd006e00e812d0036306c0258057829a21ac00087a118461bec0dc89208097007400080e71836012c000803f00222afc0378891103210c44dd82e500ae13f406a8c7680df042c05a806e8097007451c8011069a0004025843109fa1bec61186ad00de21a4325825710e501be3d080c88097306c46b88ff03d2224200ec01d009601bc02a832f069a01c415a808b0b52023a038c04b18362032037c04b0fc6007401f8011009600043e9899b18461bec3d887fe809735ec00e4023800220643d08c230df6062a00ec01d01ae000400a801d00aa306c40687dd0fc61f340a981e5064e00040908dcd097a19ec68687f0803b28e40118001002a007c00e87ea8047000400a87e2803b000400a87d30002005409283470fba201c3f881e5064e043c4e580928003012c011801d000202440cf404b8e5a008c037800100f221ac0b780d3002213b40fc81b705da05340258885084e13dc37e86690d2e281c40c833501da208465d85cb0622186c15982b7032603ec42f80770451012e037802300f200040a6826910d605bc069801109da07e40db804b09ee027438088190cce) (ReplayFast.packedGroup 6 0x2561d8801681270ebc00b4091875a005a047c3ab002d02161cd801681030eec00b407d8afe0302038c53d192500ae272872f0056040202fc79300bd01ae0358afe80bb12a42808d3c80b309e413e826511d1015e0a5807c8093012400b404b8096005a027cc611a760f7c4d4404981b22a0453f83b117a5011602e80168033006400b403d9742005a01bc381002f00dc0ec8913008a24b46a9803d0ffe0b6400b88410652258c5df8a3912c900f602284af1b2e35ac177803d0c7a19042f380e2807b36cc0228091007a14ec2bc851f0f6d00f66d982ef002e00f46248d43009201640028ab71562075455540498eea011201ec0911ad635ec1454017807a021400b403d8eea00f40224037806e251201ec4e50a0e056401b80e1082a1424326864b00c2170420484010c2e0004472870909a221d421e8483012a05e40084037808a01244968057067e09fc01b84a9094612bc4b180110ffe0b74027807103fe210201bc04900ae170c0228037155200f202bc72d11e501263968045125a23740248841064a015c047809100020b7404984a90946004404088ef141a256a049c0451b12023a048cd8b0089023e02b804910820c94396804511ba24b41aa80c311e225c450386690d820d5c16e808e80af01244208325008a24b402b87670952128c2578961002202043fe405788720112024c72d11e601146b2804900ae10e43fe4049808a359449681ff00920002047c7fd095e00da044c2f11499021665e804481071dd40004081821a0b74327407d81960002039c3f300fa02ba036c2df1201016603981f480af015c2e18aa90946004449680590bb6307c05f86171182074448940599552128c00884a9009d015e55484a3002212a40278aa90946004449685db183e02fc30b8439124223040e8404f925a0cf44408963010616fc04088f28093020c440403d925a1d9c00082dd1082012419f8269007a01c46a98960809324b419f8bd70bb62aa430b8c370ece0004008810d07c900de4fc8d650ece210419f803d12e221fc50380950cf6308c4cd8036807b1d9c420888112be0254079403782ee0bd4008401f8e1a0124384401d8122023c04282030131002604e801d011601b4011803705ae007c004818f05de0d2414280a106d2015c1388238801302743b48059068a008c01b82d70036018413c80890142024c17b8008803f01b400e808b0152007c177809d004600dc16b803d00b2013c59a403d80de02a400f82ef04ca02741a18023006e0b5c1498155040e025404989df0d9e0a1c50080570ca61a8c0d1401f813a008c01b801b00c20c8405080c70d8219a4503803d0145007600f801d00b1007e0368c1b003d00260048096803f01b404e801b00460b7400f403f98461afc063401f803600dc1908dbf0126007c01f806e81cf2bf40978ae0819f033c0e1892e80ef138c66f407383e201dc039883c81cb076c22d8039184d037e2708c6481b32f545ee83ad1505035e2e1801680ef01d403b8822819307043f687e681370c2411040198192026c3ad801881ab2c0c52c812f15d1034e580812f15cd033e0e181091105032e5728a55025e2bfa064c09b01920edc1d48a9881932a441d88bf0818f0cf416d40c58c26309a061c8f104d2250a060c9e102b902fe6da81fe817b12bc32040bb8866138c0cc85aa817312a410b40b589c6363a057c3f3147604d456b40ad938604bc4e440ab96b2296409a8ae881130284192833d13da0162000c001011102a6000857a814700044b740a18002212a04fc00112510276000893c813300044a64097800225ca049c00112f102460008878811f0004485408b8002202a042c001106d004e0098c1881070b74084834104d202540f040818c2e338a03fc00d19fd01e60d28cac80e30c942318a6480df000447e406d800225f2035c22f004101866b280150022017e6df8016802731c400940598002223a02bc00111a901561f3857e80970fac0258c03076e2fe2025c3bb178501160008966802b00546da8022802b3594000891f008a36b400a40458002005400d8d5b007f000449e89370c2e07ba00acd65002a008c01bc001123d008e0008160802b359400a801d8bae005a00ac01d197a000400a88fc803f09a419f8691133500566b28001002a0cfc447899b18461afc0f5401d9aca005a00dc00112ad005611280010029005e00080ca802b35944ab4001802a00dc02f872d0036008c01b814d008a000400e801f02de00fc00a8269009607e443980170e0e1b24398404b800202043d08c230d7e012a022c01b0116008e01e8014803b00dc048872d002a00dc00d814d007a21ac0008081122d0056396803700aa00540678056802b00dc0a6801d067e015400080230106005422b84ed008a307c04b4045806e015400e80230002020c00a845709da234c03584fb0e0e1b241b78872804700dc0a6801d00aa000402280850f42020461186bf0096307c011404b80020dbc498404589de000400f8015033a1f5a00ec03700360074067890c803b00dc02a801b003a012c022887c809701c43fb4045806e0534000824c806f02a4025805905c601843868107006e1364115403780c20614022801b00960184384835300b20b8c14d806f0022115c310803706ee0a3419c806d08222d0c18989b1092501be000804b0186)) (q (ReplayFast.packedGroup 6 0x4ac09680d080072964027800306fe0094022800101ee040a027c04f01fe2e1a027ca59000602745bf402581f2041c6c7400393ca000c07a8013820e02d41e080f9059634e4007400393ca000c1ff8b69022a004c06f813718e6015c31c401398c20092001c01300062fdc03a804f17fa333458a80f7000204cc31b806c8027000c02789e50026014c06f8c7b18e6301c062808b0195014e4f2811701d2042426884551815004e6308013004b15b407480248027131c001804f0746004c23081191a6e032c6398af5025e2c7a009c9e5181631cc02980128007013c4f28a93154e14f406a838f072604240018c6d18ca04641ff811c81ab14f44f280f300ee00d4634845501e9013e0278a9301aa2a8a08ac1f307fe116202bc10707fe15a406f8c7b00ad035608a8489027a34dc06a80ca827b045424089e500ed04562b789e5022a15b46308024809f2da4022804e82570ffc268404f8ade04ac027856d0395013e040812b180a279402781d7176104ae09d80ca822b0b2c007c0f300ee00d463485170a26003c22540cb8002045406540e581fe14ac1ff810709a2000408a8c96806f00dc072412794aa2e1400b8b6481332d4c5ab8099169d00ae5208a3d01322912003cd070dee001c01540d181a2123c09340e3805a019a060c0f700cd029652a809716e101fe084811c807700c407182910a26157409e810302120e3c071839d0062030420d8061028603ac035807f12ee00ec4c58333025500c6071855d0a26147c09482ef0182018401d8031027a106c09f85d100fe0512018c0e302520bbc01d855d0a26147c17781510562053c060813d083604fc2e88031014905164bb80a5814a026c6d340e38bce0412031c15f0445010e08880f4805b010c0168144808704440218047092a1314081402d80d604445aa811100d6018c01680e318a207242b080f1004e15e2071c02d164e038c69381bb166d038e035811101c50526088810908820efc1e38062828b044408240278a76009c31e40b9929e00dc4b840a9817202a205ac0b5015102f605e80a8805700ac054405d80ba02a2060c0c10151050e65380a881bf037c054407780ee02a205dc0bb015104f609e80a8827f1edc054413b8eea02a209ccaa9015104de4da80a88253365c05441218b7a02a208fc72f0151047628280a8823312740544115895602a2089c4a90151044625280a8821f128c054410989c202a2083c4330151041628580a88207141c05440ff8a0202a207dc4e5015103e627180a881ef12bc05440f58ece02a2079c5ab015103c621b80a881df124401e40ed8a1202a2064c1c5015100a601480c881d729545b8809116c903a663680031a15039621f81c681730bac05c40dd949a18dc52a40db94de2c8c51581bb14f218dc53d402985ce00a206ccbc914f2025c5e640a18142028c4b840d796c6294c0488b6e818b020403a8c73181502de527809914ad029e5718ae7010228da04fc0a7013e027404c8a86814f2f54541801717c5027e53f808117b1022e5be80d3012a12245b94089813a2d9a043cb1b013a2c4a041c637016d01f600183a680db01b45f2407b94b22da40488b7480eb02745fd406d951202745ed4023813e294a00ec38f0a8e04b402286710afe152c06e80ff145e32dc03a8830803717e431d40098106022a002c00901460012004c02304f2252a002c005003a0024011831d0001002600e800500460004022801b001201b425482f1055a01ec00882590ad629a46288cfb0c5a036a03dc4a9055a184c2708259018a1104473807b01ca014c1558737010e10dc074406d811200140118001008a007412c806d01d201f40538037149d029e13e89708113002421b80d6803700140118001008a006c00e8a4c80db10dc004402380360074002877500b6008c044403396a22d4c04a8a4c8037001413c801a805303243f6806c803b0014033401b8fee0b7c495400581de0964002801b1b5200740148033086e03a402c806f0186079c69383c913ea09441278977014d00ce0028032816700dc547406f880e0362019c01d016500a612c8433086e00a407480590a86079c1e88309073a3394129402984b216ac21b8c61043a03a2002c01b00c2007407580ed194200d40778437080e00142e880c2800b01bc07580ef00c203b45ad8259000a10242038ca1006a00cc014871f195e023a077c01b003a142a076c01b003a1d9a014c02913ed03ae00d806101d600a4031800d008e066a075c01d04b228ca06ccc51080a094200dcda90013006c13f8008803b36a400e4015802a004204fcb7d002e2d8a047c0d9149e295c0478a50803b12bc25384ad0022008c030806f04f2007404f406f81d6362c03740eb9b52061402c40b394aa02cc55a406f84b235ac0378269003501be0c2806e81d309e413e82711175038e061803906c9038651d847514a1036606c8b6701222dca06cc097002e2d8206bc27904fa253a065c4a7022d029619682e9014902fe6a980a880d701ac05481490ece3544338406b817e017c0a1814918be18b403540bf80be052406180bf1709030e0618b84818f35a405440c396e2023c5b240c1898e141a05fc56d131a06fa054c0d7001101ae0358010802f0ee400b405b80b6005a051c423002d02862178016813b0edc00b4099876a005a04bc3b3002d) (q (ReplayFast.packedGroup 6 0x40058008800702fc00285cb000e03d4000800300160062002c5cb00be001c07a800100061954002800b8016001c013400b801e15e2004c0070c7d00160038126800700040038c7303e61902000c005000e000c00080128007002c0008003000e019c0934003800e000400180090016019c2b6810718c22472005c00300d600540048001000e041c005800d074e144c37c812680170024001806b05da00040038127020e1aac2028017080e03c42b6800b00de0a4401a809b079a0e7403e400b802e0a3c02c8a2a801304ec0008003000a001c005804a800b01ac03340038012001c07a80010006318400280bf03e50016628839901c6001c31c86f500ad000e003839901c6049a000c001000e03d4001812118e5000e000800700d603ac000800701ea003c2e8801100d602840308561119215e429f805f18da01340068c51002e003c002805b01b623b4148828f07fe101404d81e714f90006033800701ea00040228a6100ce0024007800701ea174400880030002011405f8c73016603ac20289750b8a296a00cc00701850046004801b0032017c008894b108a24c41928797110a00fc4cb401b86da006c44284091a25006e498805f00220ad430b8017000213c41a2823b0b7e245c054896a8033001c09c4017800e04a400b80f50035005e6b5801900d6005c62f80270062348200dc019002e01ac00d80c30caa18fa00dc019017e19c200cc0f500320bbc31f80bd02a2053c11385690079006600c800f05de35ac013803b0af100662b0801715a602c200bc00f0222005c17780271a5e005c06384c5001e04441d08492802f005c021814900d602f41cb802d07320444061401785de04440a781510086005c31f8c7b01dd005e088814f02360424220806300c9004e0528b84801f03c4004400b80fe045a004c105000f002c00480070c6e331400f400b800e18dc662800b00d201d404a808116e5002e00b8113000e3314005813b18f5002e00480070c6e029c00480070c5e18dc08780f70226002c0088019003a045c007801b00250076010801d025e01b2005c11307da002a00fc023011202da00ec01f0051006e10881230159003e08b898f001d005e07b800101f2002e0768009800e18bc00484050c8d0026003863701ee0024060808f0422013a004c0f700ce002c003862f004218dc08780f70022038400480e7012e034a005c0070c6e043c07b81130182023c07f8acb024a31a41c8815b0015001e09d801d005603dc08980010066009400b800701fe00bc00d8487008e335404c813115be008416182e706a1006e04f8133016e294a003c025002e00cc07b80010056043c08980ed000e010401c801a800f0004008810d0216011c00384070302221c06783d7006e204200dc0ed004a005c01980f7000201cc00d804193ae04cc4c04025806603dc0128ccd0031005e01980f70002043c089801718be31b4017804102b20694057402f821e00cc6368c5f01ee0004015811301f603fc0d283f3005e155a020c01701da00e6019810f18be03dc000807307fe03c40204017806603dc000801d0182005c03989c7003703fc087811307fe04ac02e80cd0bf6006a019c0f7003a00cc033808e8067043c00880f7000200cc315802108ea2d44099806714a100ce019801d01ee2bec57e8091035d00ce00e80330182023c31580390802191a01cc03301e2044c07b810f0072012400e80c10082023a024c15b02b201e2020c39500b900e601c80f7003a000401980c1011e18c4015810f002201dc09a8a5d14a2293c04280f10c5600842fa829f19ba1ca43688385089e14dc07b800102260b9c2e887910172000c2c282d080730074060808f169e2d4404880dc806703dc033801d0056012407b8001005e007406b402f81460e92014c051147d007e03d8b1901022c5a00ec087021e03dc089801d009e007c0148107000219c4039402981fe0de463483910017145c1ef800a803f0074089805301ee00740178087009e044c02a811f032201a469d802b021e00a400f8acb030601cc04d80bb0001007e00e80ff01ee044c1c883df0eca1c3400f8aae805330a40c08ce7069e0c4404d8acb011a2264144802901b100be0178040803b032403481131a7600ac07b801d00e2332404180290065007607b8113011600bc01c813b0039022e089813b0721021e0898d3b01ee08441878319056600ac01489d680d3043c089813b022d00ae60d8069010e0cbc1458185005501de56f8ae1012228da015c10f005601da043c077021e03dc1b3834b024901de07b806701ee043c00480110d2a01140d38a3a804b048c0124051948a024c520401d80022e7c00e80a6806b0a440a3828e8033043c01a8019022603dc56583911b0e03ca01ac019022600d42bf8c690a2e325c08783e102b600aa00ccc990226006429581f7192e01dc00c8489065615b40288ad3004603dc05085f10bd2306c10f820f042624ec0ab81410c6a0bc2015c0f70249005e0158087002e0204588408980460204044407b812a025c58d407594ae024c528406d88ea2a52001c00314b201b403a404f81fe34dc01c845f07ce0f7c56c84d10a2e013c0668111089501d65ba8097171901b6036800300f501b65c38cc901ee18dc055800880a714f4083838e809f00e4066810101f9009607f805101ca) (ReplayFast.packedGroup 0 0x5cb0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20595 : (runProg 6 (evenMask 217) (s20595,get4 s20595 0) p20595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h62 h72 h80 h84 h91 h100 h103 h124 h126 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s20595 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5027 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1121,Z6407,Z1121,Z1121⟩,⟨(R u103 Z2006 103),(R Z7776 u44 44),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R Z2942 u125 125)⟩,⟨⟨Z291,(R (R (R Z5275 u62 62) u100 100) u126 126),Z291,Z291⟩,⟨Z1229,Z6830,Z1229,Z1229⟩,Z2217,Z3455⟩,⟨⟨Z509,(R Z5587 u91 91),Z509,Z509⟩,⟨(R u29 Z1475 29),(R (R Z7301 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,Z2472,Z3761⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z5970 u16 16) u80 80),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1723,(R (R Z7466 u16 16) u80 80),Z1723,Z1723⟩,(R Z2731 u125 125),(R (R Z4464 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5097,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,(R Z6542 u44 44),Z1146,Z1146⟩,Z2042,(R u127 (R u124 Z3031 124) 127)⟩,⟨⟨(R u103 Z345 103),Z5432,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1327,(R Z6863 u44 44),Z1327,Z1327⟩,Z2272,Z3536⟩,⟨⟨(R Z559 u91 91),(R (R Z5648 u62 62) u126 126),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1501 29),(R (R Z7398 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2513 113),Z3830⟩,⟨⟨(R Z930 u84 84),Z6062,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1791 u39 39),Z7495,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2783,(R Z4576 u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5155 u62 62) u100 100) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1180,Z6771,Z1180,Z1180⟩,(R u109 Z2110 109),(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5469 u100 100),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1368,(R Z6975 u44 44),Z1368,Z1368⟩,(R u45 Z2307 45),Z3615⟩,⟨⟨Z595,(R Z5708 u100 100),Z595,Z595⟩,⟨(R u29 Z1556 29),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2553 113),Z4107⟩,⟨⟨(R u20 Z994 20),Z6198,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7582,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u127 (R u103 Z2833 103) 127),(R (R Z4702 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z5223 u91 91),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1205,(R (R (R Z6792 u16 16) u80 80) u128 128),Z1205,Z1205⟩,Z2179,Z3392⟩,⟨⟨Z483,(R Z5528 u91 91),Z483,Z483⟩,⟨(R u20 Z1424 20),(R (R Z7193 u16 16) u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u109 Z2356 109),Z3677⟩,⟨⟨(R Z692 u16 16),(R Z5770 u100 100),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1637,(R (R Z7444 u16 16) u80 80),Z1637,Z1637⟩,(R u113 Z2604 113),(R (R Z4246 u62 62) u126 126)⟩,⟨⟨(R u20 Z1015 20),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1957,(R Z7705 u44 44),Z1957,Z1957⟩,Z2878,Z4975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5047,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,Z6430,Z1127,Z1127⟩,⟨(R u103 Z2013 103),(R Z7811 u128 128),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R Z296 u72 72),Z5298,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6834,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,Z2224,Z3463⟩,⟨⟨Z518,(R (R (R Z5596 u62 62) u91 91) u126 126),Z518,Z518⟩,⟨(R u93 Z1484 93),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3771⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5986,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,(R (R (R Z7472 u16 16) u44 44) u80 80),Z1755,Z1755⟩,Z2757,(R (R (R Z4506 u62 62) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5113 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1155,Z6606,Z1155,Z1155⟩,(R u8 Z2046 8),(R u124 Z3082 124)⟩,⟨⟨(R u8 Z356 8),(R (R Z5441 u62 62) u126 126),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1344,(R (R Z6886 u16 16) u80 80),Z1344,Z1344⟩,(R u124 Z2280 124),Z3542⟩,⟨⟨(R Z563 u91 91),(R Z5658 u91 91),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1506 29),(R (R Z7403 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2517 113),Z3848⟩,⟨⟨(R u20 Z941 20),Z6082,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1819,Z7506,Z1819,Z1819⟩,Z2787,Z4596⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5181 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1190,(R (R Z6780 u16 16) u80 80),Z1190,Z1190⟩,(R u109 Z2122 109),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z434 65),Z5477,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R (R Z7071 u16 16) u80 80),Z1382,Z1382⟩,(R u109 Z2317 109),Z3619⟩,⟨⟨Z611,Z5721,Z611,Z611⟩,⟨(R u93 Z1581 93),(R (R Z7428 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2557 113),Z4130⟩,⟨⟨(R u20 Z998 20),Z6262,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7634,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2845,(R (R Z4716 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R (R Z5233 u62 62) u126 126),(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨(R u8 Z1209 8),(R Z6799 u44 44),(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2184,Z3397⟩,⟨⟨Z495,Z5538,Z495,Z495⟩,⟨Z1451,(R (R Z7197 u16 16) u80 80),Z1451,Z1451⟩,(R u109 Z2362 109),Z3716⟩,⟨⟨Z716,(R (R (R Z5784 u62 62) u100 100) u126 126),Z716,Z716⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z7448 u16 16) u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u113 Z2615 113),Z4316⟩,⟨⟨(R u93 Z1076 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1965,(R Z7715 u44 44),Z1965,Z1965⟩,(R Z2887 u128 128),(R Z4981 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5061 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1135,(R Z6466 u44 44),Z1135,Z1135⟩,(R u103 Z2022 103),(R u124 Z2987 124)⟩,⟨⟨(R u8 Z303 8),(R (R Z5308 u62 62) u126 126),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R (R Z1253 u72 72) u84 84),Z6842,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,Z2235,Z3496⟩,⟨⟨Z536,(R Z5613 u100 100),Z536,Z536⟩,⟨(R u93 Z1489 93),Z7354,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2505 49),Z3810⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6002 u44 44),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u100 100),(R (R (R Z7478 u16 16) u80 80) u128 128),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2764,Z4525⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5125 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1169,Z6723,Z1169,Z1169⟩,(R u8 Z2050 8),(R u124 Z3092 124)⟩,⟨⟨(R u8 Z363 8),(R (R (R Z5452 u62 62) u91 91) u126 126),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1353,(R (R Z6935 u16 16) u80 80),Z1353,Z1353⟩,(R Z2290 u100 100),Z3577⟩,⟨⟨Z568,(R (R (R Z5678 u62 62) u91 91) u126 126),Z568,Z568⟩,⟨(R u93 Z1529 93),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2522,Z3866⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z6118,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1825,(R Z7547 u44 44),Z1825,Z1825⟩,(R u127 Z2818 127),(R (R Z4616 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5209,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1197,(R (R Z6784 u16 16) u80 80),Z1197,Z1197⟩,(R Z2158 u44 44),Z3284⟩,⟨⟨(R u65 Z447 65),(R (R Z5497 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1386,(R (R (R Z7081 u16 16) u80 80) u128 128),Z1386,Z1386⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3639⟩,⟨⟨(R Z617 u80 80),(R (R Z5736 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7435 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2576 49),Z4156⟩,⟨⟨(R u20 Z1002 20),(R (R Z6301 u16 16) u80 80),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1940,(R Z7670 u44 44),Z1940,Z1940⟩,Z2856,Z4932⟩⟩,⟨⟨⟨Z247,(R Z5253 u91 91),Z247,Z247⟩,⟨(R u20 (R u8 Z1213 8) 20),Z6807,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,Z2188,Z3427⟩,⟨⟨Z499,(R Z5547 u100 100),Z499,Z499⟩,⟨(R (R Z1460 u84 84) u91 91),(R Z7241 u44 44),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,(R u45 Z2395 45),Z3722⟩,⟨⟨(R Z721 u80 80),(R (R Z5812 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u20 Z2647 20),Z4356⟩,⟨⟨Z1095,Z6358,Z1095,Z1095⟩,⟨Z1969,Z7735,Z1969,Z1969⟩,(R Z2891 u128 128),(R (R (R Z5000 u62 62) u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5071 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1142,Z6478,Z1142,Z1142⟩,(R (R u103 Z2028 103) u111 111),(R (R Z3021 u60 60) u63 63)⟩,⟨⟨(R u103 Z341 103),Z5426,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1304 u91 91),Z6850,(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R Z2240 u111 111),Z3530⟩,⟨⟨Z545,(R (R Z5636 u62 62) u126 126),Z545,Z545⟩,⟨(R u93 Z1494 93),Z7364,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2509 113),Z3817⟩,⟨⟨Z901,Z6046,Z901,Z901⟩,⟨Z1765,(R (R (R Z7488 u16 16) u80 80) u128 128),Z1765,Z1765⟩,Z2776,(R (R Z4547 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5144,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1173,Z6756,Z1173,Z1173⟩,Z2070,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u8 Z372 8),Z5459,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1357,(R (R Z6941 u16 16) u80 80),Z1357,Z1357⟩,(R u45 Z2300 45),Z3591⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R (R Z5696 u62 62) u91 91) u126 126),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1552 u126 126),(R (R Z7415 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2549 113),Z4068⟩,⟨⟨(R u20 Z990 20),Z6154,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1834,(R Z7571 u44 44),Z1834,Z1834⟩,(R u103 Z2823 103),Z4679⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5213,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1201,(R (R Z6788 u16 16) u80 80),Z1201,Z1201⟩,Z2170,Z3335⟩,⟨⟨Z471,Z5517,Z471,Z471⟩,⟨Z1416,Z7180,Z1416,Z1416⟩,(R u45 Z2333 45),Z3656⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5748 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1629 u16 16),(R (R Z7439 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u49 Z2589 49),(R (R Z4184 u62 62) u126 126)⟩,⟨⟨(R u20 Z1006 20),(R (R Z6307 u16 16) u80 80),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1947,Z7691,Z1947,Z1947⟩,Z2869,Z4955⟩⟩,⟨⟨⟨Z267,Z5263,Z267,Z267⟩,⟨(R u20 (R u8 Z1218 8) 20),Z6818,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,(R Z2211 u44 44),Z3437⟩,⟨⟨Z503,(R (R Z5570 u62 62) u126 126),Z503,Z503⟩,⟨(R u29 Z1471 29),(R (R Z7296 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R (R Z2458 u16 16) u44 44),Z3756⟩,⟨⟨(R Z746 u16 16),(R (R Z5855 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2677 u84 84) u100 100),Z4400⟩,⟨⟨Z1114,Z6378,Z1114,Z1114⟩,⟨Z1974,(R Z7748 u44 44),Z1974,Z1974⟩,(R u113 Z2927 113),(R Z5014 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5040 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1122,Z6410,Z1122,Z1122⟩,⟨(R u103 Z2007 103),(R Z7797 u44 44),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2946⟩,⟨⟨Z293,Z5279,Z293,Z293⟩,⟨Z1231,Z6831,Z1231,Z1231⟩,Z2218,Z3456⟩,⟨⟨Z510,(R Z5589 u91 91),Z510,Z510⟩,⟨(R u29 Z1476 29),(R (R Z7302 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R (R Z2482 u111 111) u128 128),Z3762⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5974,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1735,(R (R (R Z7467 u16 16) u80 80) u128 128),Z1735,Z1735⟩,Z2734,(R Z4471 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5100 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1147,Z6546,Z1147,Z1147⟩,(R u8 Z2043 8),(R u124 Z3033 124)⟩,⟨⟨(R u103 Z346 103),Z5434,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1328,(R Z6864 u44 44),Z1328,Z1328⟩,(R u124 Z2274 124),Z3538⟩,⟨⟨Z560,(R (R Z5653 u91 91) u100 100),Z560,Z560⟩,⟨(R u29 Z1502 29),(R (R Z7399 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2514 113),Z3842⟩,⟨⟨(R Z931 u84 84),Z6070,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1808 103),Z7496,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2784 u126 126),(R (R (R Z4583 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5158,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1181,(R Z6772 u44 44),Z1181,Z1181⟩,(R u109 Z2115 109),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R (R Z5471 u62 62) u100 100) u126 126),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1370,(R Z7015 u128 128),Z1370,Z1370⟩,(R u45 Z2312 45),Z3616⟩,⟨⟨Z599,(R Z5713 u100 100),Z599,Z599⟩,⟨(R u29 Z1564 29),(R (R Z7423 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2554 113),Z4108⟩,⟨⟨(R u20 Z995 20),Z6202,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u109 Z1905 109),(R Z7612 u44 44),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2840,(R (R Z4703 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z5224,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u20 Z1206 20),Z6793,(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2180,Z3393⟩,⟨⟨Z488,(R (R (R Z5530 u62 62) u91 91) u126 126),Z488,Z488⟩,⟨Z1425,(R (R Z7194 u16 16) u80 80),Z1425,Z1425⟩,(R u109 Z2357 109),Z3679⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5772 u62 62) u100 100) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1653 u80 80),(R (R Z7445 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2605 113),(R (R Z4247 u62 62) u126 126)⟩,⟨⟨Z1042,(R (R Z6326 u16 16) u80 80),Z1042,Z1042⟩,⟨Z1961,Z7706,Z1961,Z1961⟩,Z2879,(R (R Z4977 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5049 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1132,Z6434,Z1132,Z1132⟩,⟨(R u103 Z2015 103),(R Z7818 u44 44),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z297 u72 72),(R (R Z5301 u62 62) u126 126),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1250 u72 72) u84 84),Z6839,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,Z2225,Z3464⟩,⟨⟨Z519,Z5603,Z519,Z519⟩,⟨(R u93 Z1485 93),Z7345,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3773⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5990,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R (R (R (R Z7473 u16 16) u44 44) u80 80) u128 128),Z1756,Z1756⟩,(R Z2758 u62 62),(R (R (R Z4507 u62 62) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5115 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1158,Z6610,Z1158,Z1158⟩,Z2047,(R u124 Z3086 124)⟩,⟨⟨(R u8 Z357 8),(R Z5443 u91 91),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1345,(R (R Z6932 u16 16) u80 80),Z1345,Z1345⟩,Z2281,Z3566⟩,⟨⟨(R Z564 u91 91),(R (R (R Z5661 u62 62) u91 91) u126 126),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1508 29),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2518 113),Z3850⟩,⟨⟨Z954,Z6090,Z954,Z954⟩,⟨Z1821,(R Z7515 u44 44),Z1821,Z1821⟩,(R Z2810 u39 39),Z4607⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5185 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,(R (R Z6781 u16 16) u80 80),Z1193,Z1193⟩,Z2133,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z5479 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R (R Z7074 u16 16) u80 80),Z1383,Z1383⟩,(R u109 Z2322 109),Z3620⟩,⟨⟨(R Z613 u80 80),(R (R Z5723 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z7432 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2558 113),(R Z4152 u100 100)⟩,⟨⟨(R u20 Z999 20),(R Z6291 u128 128),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1924,(R Z7636 u44 44),Z1924,Z1924⟩,Z2848,(R Z4911 u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5245 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1210,Z6800,Z1210,Z1210⟩,Z2185,Z3399⟩,⟨⟨Z496,(R (R Z5540 u62 62) u126 126),Z496,Z496⟩,⟨(R u124 Z1452 124),(R (R Z7200 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 Z2364 109),Z3718⟩,⟨⟨(R Z718 u80 80),(R (R Z5800 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z7451 u16 16) u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u113 Z2616 113),Z4334⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1966,(R (R Z7717 u44 44) u128 128),Z1966,Z1966⟩,(R Z2888 u128 128),(R (R Z4989 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5062,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1136,Z6470,Z1136,Z1136⟩,(R (R u103 Z2024 103) u111 111),(R u124 Z2988 124)⟩,⟨⟨(R u8 Z306 8),Z5420,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u29 Z1255 29),Z6843,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2236 u111 111),Z3500⟩,⟨⟨Z539,(R (R (R Z5615 u62 62) u100 100) u126 126),Z539,Z539⟩,⟨(R u93 Z1490 93),Z7356,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2506 113),Z3811⟩,⟨⟨Z883,Z6006,Z883,Z883⟩,⟨(R Z1761 u100 100),(R (R Z7481 u16 16) u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2770,Z4528⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5127 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1170,(R (R Z6733 u16 16) u80 80),Z1170,Z1170⟩,(R u103 Z2058 103),(R u124 Z3093 124)⟩,⟨⟨(R u8 Z365 8),Z5455,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1354,(R (R Z6938 u16 16) u80 80),Z1354,Z1354⟩,(R u45 Z2297 45),Z3578⟩,⟨⟨Z573,(R Z5689 u91 91),Z573,Z573⟩,⟨(R u93 Z1531 93),(R (R Z7411 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2525 49),Z3868⟩,⟨⟨(R Z985 u84 84),Z6122,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1828,(R (R Z7551 u44 44) u128 128),Z1828,Z1828⟩,(R u103 Z2819 103),Z4660⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5210 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1198,(R (R Z6785 u16 16) u80 80),Z1198,Z1198⟩,(R Z2159 u44 44),Z3325⟩,⟨⟨Z455,Z5499,Z455,Z455⟩,⟨Z1413,Z7107,Z1413,Z1413⟩,Z2329,Z3642⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5741 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7436 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2578 49),Z4164⟩,⟨⟨(R u20 Z1003 20),(R (R Z6302 u16 16) u80 80),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1943,Z7688,Z1943,Z1943⟩,Z2857,(R (R Z4935 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R (R Z5256 u62 62) u91 91) u126 126),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u8 Z1215 8),(R Z6811 u44 44),(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2189,Z3432⟩,⟨⟨Z500,(R (R (R Z5549 u62 62) u100 100) u126 126),Z500,Z500⟩,⟨(R u29 Z1468 29),(R (R Z7277 u44 44) u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2435,Z3724⟩,⟨⟨Z722,(R (R Z5845 u62 62) u126 126),Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7455 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2649 u60 60),(R (R Z4363 u62 62) u126 126)⟩,⟨⟨Z1107,Z6362,Z1107,Z1107⟩,⟨Z1971,(R Z7741 u44 44),Z1971,Z1971⟩,(R Z2892 u128 128),Z5003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5089,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1143,Z6494,Z1143,Z1143⟩,(R (R u103 Z2029 103) u111 111),(R u127 (R u124 Z3026 124) 127)⟩,⟨⟨(R u103 Z342 103),Z5427,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1307,(R Z6856 u44 44),Z1307,Z1307⟩,(R Z2241 u111 111),Z3531⟩,⟨⟨Z547,(R (R Z5641 u62 62) u126 126),Z547,Z547⟩,⟨(R u93 Z1496 93),Z7371,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2510 113),Z3818⟩,⟨⟨Z908,Z6050,Z908,Z908⟩,⟨Z1773,Z7489,Z1773,Z1773⟩,Z2779,(R (R Z4548 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5146 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1175,(R (R Z6764 u16 16) u80 80),Z1175,Z1175⟩,(R (R Z2082 u72 72) u100 100),(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5460,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1358,(R (R Z6944 u16 16) u80 80),Z1358,Z1358⟩,(R u45 Z2303 45),Z3594⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z5698 u91 91),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1553,(R (R (R Z7416 u16 16) u44 44) u80 80),Z1553,Z1553⟩,(R u113 Z2550 113),Z4080⟩,⟨⟨(R u20 Z991 20),Z6178,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1837,Z7572,Z1837,Z1837⟩,(R u127 (R u103 Z2827 103) 127),(R (R Z4686 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z5215,(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨(R u20 Z1202 20),(R (R Z6789 u16 16) u80 80),(R u20 Z1202 20),(R u20 Z1202 20)⟩,Z2171,Z3337⟩,⟨⟨Z472,(R (R Z5519 u62 62) u126 126),Z472,Z472⟩,⟨(R u20 Z1418 20),(R (R Z7190 u16 16) u80 80),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u45 Z2334 45),Z3660⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5754 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1630 u16 16),(R (R Z7440 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u49 Z2591 49),Z4200⟩,⟨⟨(R u20 Z1007 20),(R (R Z6310 u16 16) u80 80),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1948,Z7692,Z1948,Z1948⟩,Z2870,Z4962⟩⟩,⟨⟨⟨Z281,Z5264,Z281,Z281⟩,⟨(R u20 Z1219 20),(R Z6822 u44 44),(R u20 Z1219 20),(R u20 Z1219 20)⟩,(R Z2212 u44 44),Z3451⟩,⟨⟨Z504,(R (R Z5575 u62 62) u126 126),Z504,Z504⟩,⟨(R u29 Z1472 29),(R (R Z7297 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R Z2459 u16 16),Z3758⟩,⟨⟨(R Z747 u16 16),(R (R Z5858 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2682 49),(R (R Z4414 u62 62) u126 126)⟩,⟨⟨Z1116,Z6382,Z1116,Z1116⟩,⟨Z1975,(R Z7749 u44 44),Z1975,Z1975⟩,(R u113 Z2933 113),(R Z5016 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5042,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,Z6418,Z1124,Z1124⟩,⟨(R u103 Z2009 103),(R Z7798 u44 44),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R Z294 u72 72),(R (R Z5283 u62 62) u126 126),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1236,(R Z6832 u44 44),Z1236,Z1236⟩,Z2219,Z3460⟩,⟨⟨Z511,(R Z5593 u91 91),Z511,Z511⟩,⟨(R u29 Z1477 29),(R (R Z7304 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2483 u80 80) u111 111),Z3763⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5978,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1736,(R (R (R Z7468 u16 16) u44 44) u80 80),Z1736,Z1736⟩,Z2737,(R Z4472 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5108,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,Z6550,Z1148,Z1148⟩,Z2044,(R u124 Z3080 124)⟩,⟨⟨(R Z347 u72 72),Z5436,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1335,(R Z6867 u44 44),Z1335,Z1335⟩,Z2275,Z3539⟩,⟨⟨(R Z561 u91 91),(R Z5654 u91 91),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1503 29),(R (R Z7400 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2515 113),Z3845⟩,⟨⟨(R Z932 u84 84),(R Z6074 u44 44),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 Z1809 103),Z7501,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2785 u126 126),(R (R (R Z4584 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5163 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1182,Z6773,Z1182,Z1182⟩,(R u109 Z2116 109),(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u1 Z408 1),Z5474,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1374,(R (R Z7053 u16 16) u80 80),Z1374,Z1374⟩,(R u109 Z2314 109),Z3617⟩,⟨⟨Z600,(R (R (R Z5715 u62 62) u100 100) u126 126),Z600,Z600⟩,⟨(R u29 Z1565 29),(R (R Z7426 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2555 113),(R (R Z4115 u62 62) u126 126)⟩,⟨⟨(R u20 Z996 20),Z6210,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u109 Z1906 109),(R Z7613 u44 44),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2842,(R (R Z4704 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z5230,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u20 (R u8 Z1207 8) 20),Z6794,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,Z2182,Z3394⟩,⟨⟨Z489,(R Z5532 u100 100),Z489,Z489⟩,⟨(R u20 Z1427 20),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u109 Z2359 109),Z3708⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5777 u62 62) u100 100) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1654 u128 128),(R (R (R Z7446 u16 16) u44 44) u80 80),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u113 Z2613 113),(R (R Z4248 u62 62) u126 126)⟩,⟨⟨(R u29 Z1044 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1962,Z7707,Z1962,Z1962⟩,Z2882,(R Z4979 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5052 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1133,Z6450,Z1133,Z1133⟩,⟨(R u103 Z2016 103),(R (R Z7831 u44 44) u128 128),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z299 u72 72),Z5303,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1251 u72 72),Z6840,(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2229,Z3465⟩,⟨⟨Z522,(R (R Z5606 u62 62) u126 126),Z522,Z522⟩,⟨(R u93 Z1486 93),(R Z7346 u44 44),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2491 49),Z3793⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5994,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1758,(R (R Z7474 u16 16) u80 80),Z1758,Z1758⟩,(R Z2760 u62 62),(R (R (R Z4508 u62 62) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5117 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1161,Z6654,Z1161,Z1161⟩,(R u8 Z2048 8),(R u124 Z3087 124)⟩,⟨⟨(R u8 Z359 8),(R Z5447 u91 91),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1347,(R (R Z6933 u16 16) u80 80),Z1347,Z1347⟩,(R u124 Z2284 124),Z3572⟩,⟨⟨Z565,(R (R (R (R Z5670 u62 62) u91 91) u100 100) u126 126),Z565,Z565⟩,⟨(R u93 Z1527 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2519 113),Z3854⟩,⟨⟨Z962,(R (R Z6110 u16 16) u80 80),Z962,Z962⟩,⟨Z1822,Z7516,Z1822,Z1822⟩,(R u127 Z2815 127),Z4608⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5188 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1195,(R (R Z6782 u16 16) u80 80),Z1195,Z1195⟩,Z2136,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z441 65),Z5489,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1384,(R (R (R Z7075 u16 16) u44 44) u80 80),Z1384,Z1384⟩,(R u109 Z2324 109),Z3633⟩,⟨⟨(R Z614 u80 80),Z5733,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,Z2574,Z4154⟩,⟨⟨(R u20 Z1000 20),(R (R Z6294 u16 16) u80 80),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1936,Z7637,Z1936,Z1936⟩,Z2851,(R (R Z4919 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5247 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u8 Z1211 8),Z6801,(R u8 Z1211 8),(R u8 Z1211 8)⟩,Z2186,Z3401⟩,⟨⟨Z497,(R Z5542 u100 100),Z497,Z497⟩,⟨(R u124 Z1455 124),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u45 Z2383 45),Z3719⟩,⟨⟨(R Z719 u80 80),(R (R Z5805 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R (R Z7452 u16 16) u80 80) u128 128),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u113 Z2617 113),Z4336⟩,⟨⟨(R u93 Z1083 93),Z6350,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,Z7733,Z1967,Z1967⟩,Z2889,(R Z4991 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5064,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,Z6471,Z1137,Z1137⟩,(R (R u103 Z2025 103) u111 111),(R Z2997 u126 126)⟩,⟨⟨(R u8 Z308 8),Z5422,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1286 93),Z6848,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2237 u111 111),Z3510⟩,⟨⟨Z542,Z5618,Z542,Z542⟩,⟨(R u93 Z1491 93),Z7357,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2507 113),Z3813⟩,⟨⟨(R u20 Z894 20),Z6034,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1762 u100 100),(R (R Z7484 u16 16) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2772,Z4531⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5136 u62 62) u91 91) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1171,Z6748,Z1171,Z1171⟩,(R u103 Z2059 103),(R u124 Z3094 124)⟩,⟨⟨(R u8 Z366 8),Z5457,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1355,(R (R (R Z6939 u16 16) u44 44) u80 80),Z1355,Z1355⟩,(R u45 Z2298 45),Z3579⟩,⟨⟨Z579,(R (R (R Z5691 u62 62) u91 91) u126 126),Z579,Z579⟩,⟨(R u93 Z1532 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2528 49),Z3875⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z6142 u44 44),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1830,Z7552,Z1830,Z1830⟩,(R u127 (R u103 Z2821 103) 127),(R (R Z4667 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,Z5211,Z141,Z141⟩,⟨Z1199,(R (R (R Z6786 u16 16) u44 44) u80 80),Z1199,Z1199⟩,Z2164,Z3328⟩,⟨⟨Z459,(R (R Z5501 u62 62) u126 126),Z459,Z459⟩,⟨Z1414,(R Z7130 u44 44),Z1414,Z1414⟩,(R u45 Z2330 45),Z3647⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5743,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1606,(R (R (R Z7437 u16 16) u44 44) u80 80),Z1606,Z1606⟩,(R u49 Z2579 49),Z4176⟩,⟨⟨(R u20 Z1004 20),(R (R Z6303 u16 16) u80 80),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1945,Z7689,Z1945,Z1945⟩,Z2864,Z4952⟩⟩,⟨⟨⟨(R u8 Z262 8),(R Z5258 u100 100),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1216,Z6812,Z1216,Z1216⟩,Z2209,Z3433⟩,⟨⟨Z501,(R (R Z5557 u62 62) u126 126),Z501,Z501⟩,⟨(R u29 Z1469 29),Z7278,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R Z2456 u44 44),Z3733⟩,⟨⟨Z724,(R (R Z5848 u62 62) u126 126),Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7456 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u124 Z2659 124),(R (R Z4364 u62 62) u126 126)⟩,⟨⟨Z1108,Z6366,Z1108,Z1108⟩,⟨Z1972,Z7742,Z1972,Z1972⟩,(R u49 Z2895 49),Z5008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5092 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1144,Z6510,Z1144,Z1144⟩,Z2030,(R u124 Z3028 124)⟩,⟨⟨Z343,(R (R Z5429 u62 62) u126 126),Z343,Z343⟩,⟨Z1322,Z6857,Z1322,Z1322⟩,Z2269,Z3533⟩,⟨⟨Z551,Z5643,Z551,Z551⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7382 u44 44) u128 128),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2511 113),Z3823⟩,⟨⟨Z926,Z6054,Z926,Z926⟩,⟨(R Z1786 u39 39),Z7490,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R Z2781 u126 126),(R Z4555 u100 100)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5148 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1177,Z6769,Z1177,Z1177⟩,Z2083,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5462 u62 62) u126 126),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1359,(R (R (R Z6945 u16 16) u80 80) u128 128),Z1359,Z1359⟩,(R u45 Z2304 45),Z3595⟩,⟨⟨Z593,(R (R (R Z5700 u62 62) u91 91) u126 126),Z593,Z593⟩,⟨(R u29 Z1554 29),(R (R Z7417 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2551 113),Z4087⟩,⟨⟨(R u20 Z992 20),Z6182,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1839 u44 44),Z7580,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u103 Z2829 103),(R (R Z4687 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5218,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1203,(R (R Z6790 u16 16) u80 80),Z1203,Z1203⟩,Z2175,Z3339⟩,⟨⟨Z475,(R (R Z5522 u91 91) u100 100),Z475,Z475⟩,⟨Z1419,(R (R Z7191 u16 16) u80 80),Z1419,Z1419⟩,(R u45 Z2336 45),Z3672⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5757 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1631 u16 16),(R (R Z7442 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u113 Z2602 113),Z4211⟩,⟨⟨(R u20 Z1008 20),(R (R Z6314 u16 16) u80 80),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1950,Z7697,Z1950,Z1950⟩,Z2872,(R (R Z4964 u62 62) u126 126)⟩⟩,⟨⟨⟨Z282,(R (R Z5266 u62 62) u126 126),Z282,Z282⟩,⟨(R u20 (R u8 Z1220 8) 20),Z6823,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,(R Z2214 u44 44),Z3452⟩,⟨⟨Z507,(R (R Z5579 u62 62) u126 126),Z507,Z507⟩,⟨(R u29 Z1473 29),(R (R Z7298 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2460 u16 16) u44 44),Z3759⟩,⟨⟨(R Z748 u16 16),(R (R Z5864 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7462 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2708 113),(R (R Z4415 u62 62) u126 126)⟩,⟨⟨Z1118,Z6402,Z1118,Z1118⟩,⟨Z1976,Z7754,Z1976,Z1976⟩,(R u113 Z2934 113),(R Z5017 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5045 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,Z6426,Z1125,Z1125⟩,⟨(R u103 Z2010 103),Z7803,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z295 u72 72),(R (R Z5296 u62 62) u126 126),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1242,Z6833,Z1242,Z1242⟩,Z2223,Z3462⟩,⟨⟨Z512,(R Z5594 u91 91),Z512,Z512⟩,⟨(R u29 Z1483 29),(R (R Z7305 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3764⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5982,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,(R (R (R Z7469 u16 16) u44 44) u80 80),Z1737,Z1737⟩,Z2750,(R Z4499 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5111,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1154,Z6558,Z1154,Z1154⟩,(R u8 Z2045 8),(R u124 Z3081 124)⟩,⟨⟨(R u8 Z354 8),Z5439,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1336,Z6869,Z1336,Z1336⟩,(R u124 Z2278 124),Z3540⟩,⟨⟨(R Z562 u91 91),(R Z5656 u91 91),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1505 29),(R (R Z7402 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2516 113),Z3847⟩,⟨⟨(R Z933 u84 84),Z6078,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1815 u100 100),(R Z7505 u44 44),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2786 u126 126),Z4595⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5176 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1184,(R (R Z6779 u16 16) u80 80),Z1184,Z1184⟩,(R u109 Z2121 109),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨Z429,Z5475,Z429,Z429⟩,⟨Z1381,(R (R Z7070 u16 16) u80 80),Z1381,Z1381⟩,(R u109 Z2315 109),Z3618⟩,⟨⟨Z606,Z5718,Z606,Z606⟩,⟨(R u29 Z1567 29),(R (R (R Z7427 u16 16) u44 44) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2556 113),(R (R Z4116 u62 62) u126 126)⟩,⟨⟨(R u20 Z997 20),(R (R Z6234 u16 16) u80 80),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7618,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2844,(R (R Z4715 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z5231,(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨(R u20 Z1208 20),Z6795,(R u20 Z1208 20),(R u20 Z1208 20)⟩,Z2183,Z3395⟩,⟨⟨Z492,Z5537,Z492,Z492⟩,⟨(R u20 Z1430 20),(R (R Z7196 u16 16) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u109 Z2360 109),Z3710⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5781 u62 62) u100 100) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z7447 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u113 Z2614 113),Z4314⟩,⟨⟨(R u93 Z1070 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1963,(R Z7713 u44 44),Z1963,Z1963⟩,Z2885,Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5058,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,Z6454,Z1134,Z1134⟩,(R u103 Z2019 103),(R u124 Z2986 124)⟩,⟨⟨Z300,(R (R Z5305 u62 62) u126 126),Z300,Z300⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z6841 u44 44),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,Z2230,Z3467⟩,⟨⟨Z531,(R Z5610 u100 100),Z531,Z531⟩,⟨(R u93 Z1487 93),(R Z7352 u128 128),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2492 49),Z3794⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5998,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1759 u100 100),(R (R Z7477 u16 16) u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2763,(R Z4516 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5118,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,(R (R Z6716 u16 16) u80 80),Z1167,Z1167⟩,(R u8 Z2049 8),(R u124 Z3088 124)⟩,⟨⟨(R u8 Z360 8),(R Z5450 u91 91),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1348,(R (R Z6934 u16 16) u80 80),Z1348,Z1348⟩,(R u124 Z2287 124),Z3575⟩,⟨⟨Z567,(R Z5674 u91 91),Z567,Z567⟩,⟨(R u93 Z1528 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2521 113),Z3861⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z6114,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1824,(R Z7546 u44 44),Z1824,Z1824⟩,(R u103 Z2816 103),(R (R Z4615 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5208,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1196,(R (R Z6783 u16 16) u80 80),Z1196,Z1196⟩,Z2156,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5492 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1385,(R (R Z7080 u16 16) u80 80),Z1385,Z1385⟩,(R u109 Z2326 109),Z3637⟩,⟨⟨(R Z616 u80 80),Z5734,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z7434 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2575,Z4155⟩,⟨⟨(R u20 Z1001 20),(R (R Z6298 u16 16) u80 80),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1937,(R Z7668 u44 44),Z1937,Z1937⟩,Z2854,Z4926⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5249 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1212 20),Z6806,(R u20 Z1212 20),(R u20 Z1212 20)⟩,Z2187,Z3417⟩,⟨⟨Z498,(R Z5544 u100 100),Z498,Z498⟩,⟨(R u124 Z1458 124),Z7240,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u45 Z2386 45),Z3721⟩,⟨⟨(R Z720 u80 80),(R (R Z5809 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7453 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2628,Z4354⟩,⟨⟨Z1091,Z6354,Z1091,Z1091⟩,⟨Z1968,(R Z7734 u44 44),Z1968,Z1968⟩,(R Z2890 u128 128),(R Z4997 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5069,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,Z6474,Z1140,Z1140⟩,(R (R u103 Z2027 103) u111 111),Z2999⟩,⟨⟨Z340,Z5424,Z340,Z340⟩,⟨(R u93 Z1287 93),(R Z6849 u44 44),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2238 u111 111),Z3528⟩,⟨⟨Z543,(R (R Z5623 u62 62) u126 126),Z543,Z543⟩,⟨(R u93 Z1493 93),Z7362,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2508 113),Z3816⟩,⟨⟨Z900,(R (R Z6042 u16 16) u80 80),Z900,Z900⟩,⟨Z1763,(R (R Z7486 u16 16) u80 80),Z1763,Z1763⟩,Z2773,Z4532⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5143,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1172,(R (R Z6749 u16 16) u80 80),Z1172,Z1172⟩,(R u103 Z2064 103),(R u124 Z3098 124)⟩,⟨⟨(R u8 Z369 8),Z5458,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1356,(R (R Z6940 u16 16) u80 80),Z1356,Z1356⟩,(R u45 Z2299 45),Z3589⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5693 u91 91),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1534 93),(R (R Z7414 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2530 49),Z3881⟩,⟨⟨(R Z988 u91 91),Z6146,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1831,Z7567,Z1831,Z1831⟩,(R u127 Z2822 127),(R (R Z4668 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),(R Z5212 u100 100),(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1200,(R (R Z6787 u16 16) u80 80),Z1200,Z1200⟩,Z2166,Z3333⟩,⟨⟨Z465,(R (R Z5504 u62 62) u126 126),Z465,Z465⟩,⟨(R u20 Z1415 20),(R (R Z7173 u16 16) u80 80),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u45 Z2331 45),Z3654⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5745 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1627 u16 16),(R (R Z7438 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2587 49),(R (R Z4183 u62 62) u126 126)⟩,⟨⟨(R u20 Z1005 20),(R (R Z6306 u16 16) u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1946,(R Z7690 u44 44),Z1946,Z1946⟩,Z2867,Z4953⟩⟩,⟨⟨⟨(R u8 Z263 8),Z5262,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u8 Z1217 8),Z6813,(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R Z2210 u44 44),Z3434⟩,⟨⟨Z502,Z5568,Z502,Z502⟩,⟨(R u29 Z1470 29),(R (R Z7295 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R Z2457 u16 16) u44 44),Z3735⟩,⟨⟨(R Z745 u16 16),Z5853,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7459 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u124 Z2665 124),(R Z4376 u91 91)⟩,⟨⟨Z1111,(R Z6374 u44 44),Z1111,Z1111⟩,⟨Z1973,Z7743,Z1973,Z1973⟩,(R u113 Z2921 113),(R (R Z5010 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5093,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1145,Z6538,Z1145,Z1145⟩,Z2041,(R u127 (R u124 Z3030 124) 127)⟩,⟨⟨(R u103 Z344 103),(R Z5431 u91 91),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1323,Z6858,Z1323,Z1323⟩,(R u124 Z2271 124),Z3534⟩,⟨⟨Z556,(R (R Z5645 u62 62) u126 126),Z556,Z556⟩,⟨Z1500,Z7383,Z1500,Z1500⟩,(R u113 Z2512 113),Z3829⟩,⟨⟨Z927,Z6058,Z927,Z927⟩,⟨(R Z1787 u39 39),(R Z7494 u44 44),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R Z2782 u126 126),(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5150 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1179,Z6770,Z1179,Z1179⟩,(R u45 Z2084 45),(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5464 u100 100),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1362,Z6971,Z1362,Z1362⟩,(R u45 Z2306 45),Z3614⟩,⟨⟨Z594,(R (R (R Z5703 u62 62) u91 91) u126 126),Z594,Z594⟩,⟨(R u29 Z1555 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2552 113),Z4088⟩,⟨⟨(R u20 Z993 20),Z6194,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1840 u44 44),(R Z7581 u44 44),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u127 (R u103 Z2830 103) 127),(R (R Z4688 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5220 u62 62) u126 126),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u8 Z1204 8),(R (R Z6791 u16 16) u80 80),(R u8 Z1204 8),(R u8 Z1204 8)⟩,Z2177,Z3341⟩,⟨⟨Z478,(R Z5527 u91 91),Z478,Z478⟩,⟨(R u20 Z1421 20),(R (R Z7192 u16 16) u80 80),(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u45 Z2338 45),Z3675⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5759 u62 62) u100 100) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1632 u16 16),(R (R (R Z7443 u16 16) u80 80) u128 128),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u113 Z2603 113),Z4239⟩,⟨⟨(R u20 Z1009 20),(R (R Z6318 u16 16) u80 80),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1951,(R Z7698 u44 44),Z1951,Z1951⟩,Z2873,Z4968⟩⟩,⟨⟨⟨Z290,(R Z5273 u100 100),Z290,Z290⟩,⟨(R u8 Z1221 8),Z6829,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2215,Z3454⟩,⟨⟨Z508,(R (R Z5582 u62 62) u126 126),Z508,Z508⟩,⟨(R u29 Z1474 29),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2461 u16 16) u44 44),Z3760⟩,⟨⟨(R Z771 u80 80),Z5954,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1712,(R (R Z7463 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2720 113),(R (R Z4463 u62 62) u126 126)⟩,⟨⟨Z1119,Z6406,Z1119,Z1119⟩,⟨(R u103 Z2004 103),Z7770,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u113 Z2939 113),(R (R (R Z5019 u62 62) u100 100) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20595 ok20595)
