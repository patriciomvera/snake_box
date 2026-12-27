import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s40251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 140748494503968) (lf 57349)) (node (lf 8412490009117514285188) (lf 1135007172595253302) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738221944865) (lf 783720904437121068) (lf 35738221944865) (lf 35738221944865)) (node (lf 1990819) (lf 1130533261190987832) (lf 1990819) (lf 1990819))) (node (node (lf 1188963496369373188) (lf 3227975) (lf 936838887815643172) (lf 1188963496369373188)) (node (lf 846771849111306380) (lf 138549069316126) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7047028745) (lf 7896026214343152943150) (lf 7047028745) (lf 7047028745)) (node (lf 15906726059) (lf 738665110377365512) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 3359103) (lf 107756837699632) (lf 1220629)) (node (lf 134702591025317) (lf 112163608428616) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396716473473078771784) (lf 1008923970718318676) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507192107217) (lf 78068547059726) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3825410069) (lf 774708756708950046) (lf 9003056050843736145988) (lf 3825410069)) (node (lf 106115288703145) (lf 8855220865286147522584) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810635) (lf 1130494776001740822) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 9076861015148939018260) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335431) (lf 3211559) (lf 1071957873766367264) (lf 1335431)) (node (lf 6715398561535624495238) (lf 963880284506996808) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 581699) (lf 1008905283852566580) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 138004547862598) (lf 15638241445) (lf 15638241445))) (node (node (lf 900812294652502150) (lf 3424599) (lf 7674728330355460833316) (lf 900812294652502150)) (node (lf 96218744414351) (lf 100067101294636) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772246155) (lf 7379517383576880857140) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873069) (lf 828737102924939272) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 30238650343447) (lf 13087637548) (lf 140753058463792) (lf 30238650343447)) (node (lf 65424767508519) (lf 16107044942) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309182611) (lf 1130531058946473992) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 8781388847497343172622) (lf 16577880243) (lf 16577880243))) (node (node (lf 221203) (lf 109962438402120) (lf 1108013059601662022) (lf 221203)) (node (lf 11584834534455200006170) (lf 864774696976515096) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101305037) (lf 16844898336) (lf 15101305037) (lf 15101305037)) (node (lf 210014640652350) (lf 9002749780780306956310) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 17180442656) (lf 2483200005)) (node (lf 1044936279962468516) (lf 1008923977362178134) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1026932878649893058) (lf 1135017068535447624) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986798663) (lf 1071986461069115419) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887797121270128132100) (lf 3178857) (lf 8707908128071660404772) (lf 9887797121270128132100)) (node (lf 11216124835161333678124) (lf 11677630510) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130306155323589) (lf 8265042165009354391606) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 8560226073697495678984) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834823) (lf 13691543628) (lf 936849882932101176) (lf 100615582834823)) (node (lf 101717107859607) (lf 7379409281792660979736) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 1130533258238197772) (lf 135804116164759) (lf 135804116164759)) (node (lf 138554908754100) (lf 8560172033800502018062) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 122056462221454) (lf 918828892922937388) (lf 1153056758496673872) (lf 122056462221454)) (node (lf 8389107765) (lf 1080947480969510936) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 1130531060825522212) (lf 15101321375) (lf 15101321375)) (node (lf 3227907) (lf 1153022669743390742) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 1108019656671526944) (lf 2617319431)) (node (lf 26941055131685) (lf 123155503644696) (lf 26941055131685) (lf 26941055131685)) (node (lf 40136939708425) (lf 7379508371979579588652) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404841) (lf 666607514862911496) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 96217938911371) (lf 3457393) (lf 1153029267886997542) (lf 96217938911371)) (node (lf 31339638464533) (lf 109963377180726) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028197523471) (lf 963880277192065096) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974385) (lf 7674584201973245181964) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 16107044931) (lf 9003083065844430651448) (lf 1253401)) (node (lf 31339772813337) (lf 1008898685709058072) (lf 31339772813337) (lf 31339772813337)) (node (lf 794709) (lf 1130534357884059662) (lf 794709) (lf 794709)) (node (lf 135805928259766) (lf 1153052356020912142) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1368227) (lf 1080959579020197934) (lf 1153056760509939822) (lf 1368227)) (node (lf 532543) (lf 7379472335485979164702) (lf 532543) (lf 532543)) (node (lf 876647) (lf 140754334040102) (lf 876647) (lf 876647)) (node (lf 3490059) (lf 9076870023447705403414) (lf 3490059) (lf 3490059))))) (node (node (node (node (lf 548869) (lf 3490079) (lf 1098969576328445984) (lf 548869)) (node (lf 10846928735012479320070) (lf 105564055699520) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11806208975238779502624) (lf 94569274916908) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7852597349) (lf 1130538758749208632) (lf 7852597349) (lf 7852597349))) (node (node (lf 1188989885655097350) (lf 3375437) (lf 1098968476816900132) (lf 1188989885655097350)) (node (lf 8707709974640019669132) (lf 12215189558) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 7527172397661583638574) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 747672309632122888) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981059645284720658) (lf 3473791) (lf 1098986069003108400) (lf 10182981059645284720658)) (node (lf 134702859460757) (lf 123158724870216) (lf 134702859460757) (lf 134702859460757)) (node (lf 132506252353741) (lf 16844718107) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347177) (lf 1071934784021987342) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825410057) (lf 864780749256523806) (lf 9076861041537218084932) (lf 3825410057)) (node (lf 7084382990303170461848) (lf 810731501447970840) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 2056415) (lf 137998776188950) (lf 2056415) (lf 2056415)) (node (lf 1711436585663037532) (lf 1071939182068498454) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1597579) (lf 3326247) (lf 107756837699616) (lf 1597579)) (node (lf 8486322024707295297670) (lf 112155421147203) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 963870387090407478) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 17181925446) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885804043) (lf 3391835) (lf 1044925280483328036) (lf 2885804043)) (node (lf 131403384938639) (lf 11543363628) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 9298023803242437673012) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823917) (lf 7674728314962298044424) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 30238650327047) (lf 12080930868) (lf 1099009158747635760) (lf 30238650327047)) (node (lf 65424633258007) (lf 16107044948) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241820693) (lf 1130538755527983112) (lf 6241820693) (lf 6241820693)) (node (lf 8389566579) (lf 828740400520232974) (lf 8389566579) (lf 8389566579))) (node (node (lf 14765162636) (lf 11275624526) (lf 1108015258624950342) (lf 14765162636)) (node (lf 2056381) (lf 900803493995544600) (lf 2056381) (lf 2056381)) (node (lf 1810637) (lf 138004682096672) (lf 1810637) (lf 1810637)) (node (lf 141304224686305) (lf 747680006213517334) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 10000343173) (lf 3391797) (lf 1107999865461932064) (lf 10000343173)) (node (lf 1044936279962452104) (lf 86871619387416) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1026932878448541828) (lf 1008918477992099916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577798375) (lf 1130538762238869612) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988677) (lf 3342697) (lf 9076897052742051069988) (lf 11610988677)) (node (lf 1466419) (lf 138550143057966) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 900825484228100160) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856700463) (lf 8707908112678497615880) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118208171532435) (lf 639043) (lf 1098979471933358136) (lf 118208171532435)) (node (lf 135801968418983) (lf 7895918115857467949080) (lf 135801968418983) (lf 135801968418983)) (node (lf 135254360342678) (lf 140754333827084) (lf 135254360342678) (lf 135254360342678)) (node (lf 2023543) (lf 1071934784022298638) (lf 2023543) (lf 2023543))) (node (node (lf 35736342749209) (lf 1008913530458210348) (lf 1153051262549065832) (lf 35736342749209)) (node (lf 1581245) (lf 9298122867041077215256) (lf 1581245) (lf 1581245)) (node (lf 12986944728738600452128) (lf 1130538757407031332) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3449251) (lf 1044917583901933590) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 6789149506826970382372) (lf 4764852231)) (node (lf 59926672416805) (lf 94568603549726) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028807) (lf 7527172396562072010796) (lf 7047028807) (lf 7047028807)) (node (lf 128108474212521) (lf 6124994647185017716744) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95667109314694) (lf 3375481) (lf 8781587019075087368230) (lf 95667109314694)) (node (lf 93091568025198314593337380) (lf 117659958689846) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644899552838074382) (lf 1008916274136907848) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856913489) (lf 1044912086343794700) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1677910037) (lf 16913031292) (lf 936856480001867844) (lf 1677910037)) (node (lf 3825655833) (lf 7379472332187444281368) (lf 3825655833) (lf 3825655833)) (node (lf 696345) (lf 137998641790996) (lf 696345) (lf 696345)) (node (lf 1112522164304265398) (lf 1153003977911222292) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10773132750418740527108) (lf 864790095440904244) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4228243487) (lf 810734799982854174) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 138002668585008) (lf 1925349) (lf 1925349)) (node (lf 3260685) (lf 1153056754604359702) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 4698013728) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 1008913531800387648) (lf 100617059377319) (lf 100617059377319)) (node (lf 141300197728441) (lf 95668786544686) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 1130531062973005892) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261111943) (lf 3408207) (lf 828752496087728164) (lf 110512261111943)) (node (lf 26941189316623) (lf 1376334) (lf 26941189316623) (lf 26941189316623)) (node (lf 127556839309448) (lf 8855337970971087274030) (lf 127556839309448) (lf 127556839309448)) (node (lf 68727060930637) (lf 74771488702472) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516071190675) (lf 10939990040) (lf 129749620408368) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 13690896460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131956429430988) (lf 137997836353544) (lf 131956429430988) (lf 131956429430988)) (node (lf 1085498367919587536) (lf 6125057700878335901710) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 101715094446217) (lf 89620801552414) (lf 1062963868517138502) (lf 101715094446217)) (node (lf 864792845495894168) (lf 7527091320773662916632) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1126021967398977738) (lf 1130537656955863062) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 14020088509751603462204) (lf 738672805482364950) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1089541) (lf 3457325) (lf 1098986069003108384) (lf 1089541)) (node (lf 101716168335497) (lf 1135019267223158860) (lf 101716168335497) (lf 101716168335497)) (node (lf 55531042086981) (lf 1008911880922333248) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1130537660848177232) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3318163) (lf 1107975676206039076) (lf 13624254603)) (node (lf 1071961176664260750) (lf 131952938975276) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928551661581) (lf 8855337974269622157364) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 9002893888271801679880) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84023517546404981246148614) (lf 12214362166) (lf 140753863868464) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 138552827412566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 1130493675819008012) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 140747018207246) (lf 8389566549) (lf 8389566549))) (node (node (lf 1302559) (lf 131954482937968) (lf 140753461166150) (lf 1302559)) (node (lf 1466539) (lf 7896125281440327368728) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 17181925408) (lf 6510338079) (lf 6510338079)) (node (lf 141304157569248) (lf 82468070096918) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 140753058463776) (lf 11074117765)) (node (lf 11745468587) (lf 98966247473176) (lf 11745468587) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 117659019165780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 140754334629998) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3244397) (lf 91264163119142) (lf 1171471)) (node (lf 16308936883) (lf 112162266251316) (lf 16308936883) (lf 16308936883)) (node (lf 44535523139655) (lf 1008911876090347584) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192090799) (lf 9002650696090946486284) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782210711) (lf 1597524) (lf 8781587028970692018232) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 783718704340123672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 712789) (lf 1130494775464869902) (lf 712789) (lf 712789)) (node (lf 974935) (lf 9002947934765865107470) (lf 974935) (lf 974935))) (node (node (lf 1297071879269629976) (lf 810743601377476654) (lf 1153056760107286632) (lf 1297071879269629976)) (node (lf 16980091061) (lf 783718704742776862) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095056) (lf 1130511269750145062) (lf 123709958095056) (lf 123709958095056)) (node (lf 3383707) (lf 8560226081394077073430) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 8560036937906308562980) (lf 9597689991)) (node (lf 90673421238059478307651620) (lf 105563719991326) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874309) (lf 8265042159511796252716) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855486620552901755048) (lf 9076473698983914684424) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1204243) (lf 3219847) (lf 1153052357631524902) (lf 1204243)) (node (lf 101716973740181) (lf 109964048269376) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843434573) (lf 9298167929425630068808) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695729) (lf 1153055654421626892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 31337759301641) (lf 92369916723224) (lf 1098986069003124804) (lf 31337759301641)) (node (lf 4362543129) (lf 8855211858086892765208) (lf 4362543129) (lf 4362543129)) (node (lf 12691792315561036808216) (lf 1130517865612050452) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 974953) (lf 738671705970737172) (lf 974953) (lf 974953))) (node (node (lf 88255274414894044026257412) (lf 1135006073083625524) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 8265006123018195828766) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 138005084799024) (lf 1925351) (lf 1925351)) (node (lf 3260687) (lf 882795691481792544) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 135247849455648) (lf 1335429)) (node (lf 127004935774343) (lf 109962102161480) (lf 127004935774343) (lf 127004935774343)) (node (lf 140750441922748) (lf 864790095776448564) (lf 140750441922748) (lf 140750441922748)) (node (lf 6778560549) (lf 1130538759554515012) (lf 6778560549) (lf 6778560549))) (node (node (lf 756688309476966532) (lf 3211601) (lf 8781478931584518651940) (lf 756688309476966532)) (node (lf 61026049777679) (lf 16107503728) (lf 61026049777679) (lf 61026049777679)) (node (lf 7181279307) (lf 1135002771931168814) (lf 7181279307) (lf 7181279307)) (node (lf 110016382146554406048989228) (lf 1098953083654111240) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516071190661) (lf 13087522846) (lf 17180442672) (lf 99516071190661)) (node (lf 1499191) (lf 138552156323916) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 1130504670667014152) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 738668408912248846) (lf 16577896691) (lf 16577896691))) (node (node (lf 828746454143238280) (lf 95668787241006) (lf 140751447654470) (lf 828746454143238280)) (node (lf 499755) (lf 9297978751853001097240) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 137999849668640) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345000124) (lf 7674584207470803320854) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 127550328717344) (lf 4630585349)) (node (lf 128105521160357) (lf 138549404860494) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681115941660810297348) (lf 109962437754952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 1130534363923857512) (lf 7047274535) (lf 7047274535))) (node (node (lf 909820592747806859) (lf 3162467) (lf 8781587017975575740452) (lf 909820592747806859)) (node (lf 62125695688749) (lf 105564793733166) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724082829) (lf 864791189650931766) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855504637150434525356) (lf 1062924286098456584) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118207768879251) (lf 13087801408) (lf 8560172056890246201400) (lf 118207768879251)) (node (lf 135802102669491) (lf 756691609017630744) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839052823) (lf 1130511268005314572) (lf 5839052823) (lf 5839052823)) (node (lf 139104664576181) (lf 9002839848374808018958) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86441664369572064459407374) (lf 810742501865848876) (lf 9003056057440805912656) (lf 86441664369572064459407374)) (node (lf 4362575925) (lf 1008889885857792024) (lf 4362575925) (lf 4362575925)) (node (lf 778319) (lf 1130504672546062372) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 828744799506333718) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 140753326932000) (lf 13221798021)) (node (lf 15772016811) (lf 112160387203096) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 1135030262674980960) (lf 1646665) (lf 1646665)) (node (lf 7584161893) (lf 140754334695542) (lf 7584161893) (lf 7584161893))) (node (node (lf 43433863667727) (lf 3285391) (lf 1153022670817132582) (lf 43433863667727)) (node (lf 8929043885775664726162) (lf 123157382692916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197556295) (lf 918844280381472840) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080995317913796782) (lf 936825693675978764) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7896026205551489900690) (lf 15033720928) (lf 9076843020541638803512) (lf 7896026205551489900690)) (node (lf 9076653869361651826838) (lf 900812294651969560) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 712777) (lf 137998239318030) (lf 712777) (lf 712777)) (node (lf 7986667575) (lf 8781713106670514438158) (lf 7986667575) (lf 7986667575))) (node (node (lf 303139) (lf 900815593925050414) (lf 1153055660864077932) (lf 303139)) (node (lf 1564735) (lf 1080956280149770270) (lf 1564735) (lf 1564735)) (node (lf 140752589652176) (lf 1130533259983028262) (lf 140752589652176) (lf 140752589652176)) (node (lf 3260681) (lf 9076843001849941131286) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 9076545771971115532324) (lf 11208351879)) (node (lf 130303739125925) (lf 10603888670) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 810743595673223214) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 1071931485487104008) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 3441021) (lf 936849882931986480) (lf 12013707411)) (node (lf 134702322573461) (lf 117660629778496) (lf 134702322573461) (lf 134702322573461)) (node (lf 101553901350691461298487368) (lf 1135019264605585484) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 13577312605488510795824) (lf 9076473702282449567758) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 31338296188949) (lf 864780748853870616) (lf 8707800059272789360708) (lf 31338296188949)) (node (lf 101717107974297) (lf 7379481339386699038744) (lf 101717107974297) (lf 101717107974297)) (node (lf 680011) (lf 1130537656821645332) (lf 680011) (lf 680011)) (node (lf 7852597305) (lf 828743699994705940) (lf 7852597305) (lf 7852597305))) (node (node (lf 99517413499013) (lf 100066497560630) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 8265042151815214858270) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 1130511270958104632) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 1062939679260966944) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 91262686642208) (lf 90117)) (node (lf 8412526037914533249156) (lf 900825489529700416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35737953509409) (lf 810742502201393196) (lf 35737953509409) (lf 35737953509409)) (node (lf 8929278100447367282850) (lf 1130534360702631992) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205143286557491204) (lf 3260743) (lf 1044925280483147812) (lf 9740205143286557491204)) (node (lf 1062952877763674276) (lf 11544100908) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035269) (lf 8855256906177794457646) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 7674584199774221926408) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801155093) (lf 3383707) (lf 936856480001851440) (lf 46732801155093)) (node (lf 134702591025301) (lf 13422411848) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396716473473078755400) (lf 1135024762163740756) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363561) (lf 828740400520101902) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 31338296188937) (lf 783715955963707422) (lf 1153049061109858372) (lf 31338296188937)) (node (lf 106115288703129) (lf 6715425574329711493144) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056413) (lf 137998776008726) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 738672804677025814) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597575) (lf 3227943) (lf 1098979471933243424) (lf 1597575)) (node (lf 8486322024707362447522) (lf 1080973872671359048) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614467) (lf 1135006073419169844) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 138004682096710) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812294652502148) (lf 3211609) (lf 9002893903664964468772) (lf 900812294652502148)) (node (lf 131403384971431) (lf 105564659515436) (lf 131403384971431) (lf 131403384971431)) (node (lf 1053954476615417994) (lf 8264961099116549947444) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 9002839845076273135624) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830836387863) (lf 11678277678) (lf 1099008059235991600) (lf 47830836387863)) (node (lf 65424767508503) (lf 16912449614) (lf 65424767508503) (lf 65424767508503)) (node (lf 1089988771729391762) (lf 1130533257969762312) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 9002749776382260445198) (lf 16309182643) (lf 16309182643))) (node (node (lf 12684796045) (lf 109964250382408) (lf 140753058463814) (lf 12684796045)) (node (lf 1564861) (lf 7896071238244798824472) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 138002668584992) (lf 16980386013) (lf 16980386013)) (node (lf 210014640521278) (lf 9076536757075279380502) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 4630683653) (lf 3260721) (lf 1044949469739221024) (lf 4630683653)) (node (lf 1044928033423917192) (lf 1080981571400237142) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 918844288368394372) (lf 112161460961356) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986798631) (lf 1130534364192292972) (lf 7986798631) (lf 7986798631))) (node (node (lf 1207006484530044932) (lf 3211625) (lf 9076843009546522525732) (lf 1207006484530044932)) (node (lf 1369155862660497452) (lf 117659421818926) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 114912724033677) (lf 8855337975369133785142) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211051) (lf 8707800026287440527368) (lf 7584211051) (lf 7584211051))) (node (node (lf 118207768879239) (lf 13690830915) (lf 1044936275599605816) (lf 118207768879239)) (node (lf 135802102669479) (lf 7526983234382605828120) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254830145746) (lf 1130534357749841932) (lf 135254830145746) (lf 135254830145746)) (node (lf 134706416615604) (lf 9002893891570336563214) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 122058542669974) (lf 918841537910636588) (lf 8781713156148537688168) (lf 122058542669974)) (node (lf 8389107757) (lf 1134990677303263256) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 1130533259848810532) (lf 14967038111) (lf 14967038111)) (node (lf 3260675) (lf 882787995034877974) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 140753863868448) (lf 4764803079)) (node (lf 26941055131661) (lf 131951596797976) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436416071) (lf 8264952087519248678956) (lf 5436416071) (lf 5436416071)) (node (lf 128108608430249) (lf 6789068426640514777096) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96217938911367) (lf 3482023) (lf 936839987327451174) (lf 96217938911367)) (node (lf 64325255864357) (lf 112162400469046) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465414) (lf 1008916274136858696) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856946281) (lf 76970511958028) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18143619768341) (lf 16107724912) (lf 1153052358839484472) (lf 18143619768341)) (node (lf 3825655861) (lf 1080956279747117080) (lf 3825655861) (lf 3825655861)) (node (lf 6510256153) (lf 1130538755930636302) (lf 6510256153) (lf 6510256153)) (node (lf 135805928128694) (lf 9076897040647423164430) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1400995) (lf 1080971124630487086) (lf 1153056760912593012) (lf 1400995)) (node (lf 4228309039) (lf 774706002963824670) (lf 4228309039) (lf 4228309039)) (node (lf 843811) (lf 138001057775664) (lf 843811) (lf 843811)) (node (lf 3178765) (lf 1153052356557783062) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 90119) (lf 3178785) (lf 1107976775717404704) (lf 90119)) (node (lf 10847144907794593103878) (lf 105558753960000) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11806208975238511067168) (lf 963864889532268588) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7047258181) (lf 140754334187576) (lf 7047258181) (lf 7047258181))) (node (node (lf 1188989885655097348) (lf 3391821) (lf 1107975676205858852) (lf 1188989885655097348)) (node (lf 1062952877763625100) (lf 12886278208) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 127557309112516) (lf 900815588220796974) (lf 127557309112516) (lf 127557309112516)) (node (lf 1941613) (lf 7674593206973476683784) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 3506559) (lf 140750642249776) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 131954818023496) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353737) (lf 1130480481410842632) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 1098956382188863502) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84122774184073) (lf 900827138461597726) (lf 1153051260133146692) (lf 84122774184073)) (node (lf 864792845495992488) (lf 8855247886883911794712) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728715) (lf 1130517865746268182) (lf 1728715) (lf 1728715)) (node (lf 1711436585663037500) (lf 1107967979624333334) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1335443) (lf 3309867) (lf 936856480001851424) (lf 1335443)) (node (lf 101716168335525) (lf 112163272900684) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728707) (lf 1008906383364194358) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1130531063778312272) (lf 16443547813) (lf 16443547813))) (node (node (lf 80396297311661228071944203) (lf 3473755) (lf 1062939679261245476) (lf 80396297311661228071944203)) (node (lf 855780147877691534) (lf 11543412780) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535388872717) (lf 900818887158333492) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091597) (lf 8560172030501967134728) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447049751) (lf 12080144436) (lf 1108016358136594480) (lf 47832447049751)) (node (lf 34638307581975) (lf 16912449620) (lf 34638307581975) (lf 34638307581975)) (node (lf 7852433477) (lf 140754333794312) (lf 7852433477) (lf 7852433477)) (node (lf 7852679253) (lf 1071934784022118414) (lf 7852679253) (lf 7852679253))) (node (node (lf 14765490324) (lf 13087604814) (lf 140753326932038) (lf 14765490324)) (node (lf 1564851) (lf 7896107267041817853976) (lf 1564851) (lf 1564851)) (node (lf 2072797) (lf 138005084799008) (lf 2072797) (lf 2072797)) (node (lf 141304224686273) (lf 9076545764274534137878) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 140751447654432) (lf 11074084997)) (node (lf 1400875) (lf 11275534360) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 1080976072030158924) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 140754334613612) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758472325) (lf 3391851) (lf 1153055656032239652) (lf 13758472325)) (node (lf 3691421747) (lf 100067638165556) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 7896107289032050409536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960527) (lf 9003056017858387312648) (lf 7449960527) (lf 7449960527))) (node (node (lf 118209782145171) (lf 1597518) (lf 1107986671322316856) (lf 118209782145171)) (node (lf 105015642742935) (lf 8264852997332330070040) (lf 105015642742935) (lf 105015642742935)) (node (lf 135254830145686) (lf 1130485979371716622) (lf 135254830145686) (lf 135254830145686)) (node (lf 974963) (lf 1098956382189174798) (lf 974963) (lf 974963))) (node (node (lf 53328528793625) (lf 1080958479508570156) (lf 9003083092232709718120) (lf 53328528793625)) (node (lf 16980123837) (lf 8855446045267516456984) (lf 16980123837) (lf 16980123837)) (node (lf 141302345490641) (lf 140754334023716) (lf 141302345490641) (lf 141302345490641)) (node (lf 3482023) (lf 1098960780235685910) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 7231871364596804927524) (lf 2617434119)) (node (lf 33538393350157) (lf 95668115193886) (lf 33538393350157) (lf 33538393350157)) (node (lf 4899528713) (lf 900814488709169196) (lf 4899528713) (lf 4899528713)) (node (lf 132506789159081) (lf 6789077433839769534472) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 95668115988618) (lf 3424633) (lf 9076861025044543668262) (lf 95668115988618)) (node (lf 93091568025198314593337364) (lf 123157516910646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 1080973869248577608) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 1062926485121712140) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143619768329) (lf 734173610880778264) (lf 1044942872669372484) (lf 18143619768329)) (node (lf 35737953542169) (lf 7527046284777389129752) (lf 35737953542169) (lf 35737953542169)) (node (lf 794697) (lf 1130504671472320532) (lf 794697) (lf 794697)) (node (lf 7986913385) (lf 738671705165398036) (lf 7986913385) (lf 7986913385))) (node (node (lf 10773348927599370608674) (lf 918833290969448500) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 516143) (lf 9297969747952281223198) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 138004279394352) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 747687700647411744) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 114354578391072) (lf 1106053)) (node (lf 96218610196615) (lf 1080969471201927232) (lf 96218610196615) (lf 96218610196615)) (node (lf 106115624304824) (lf 963865989043896366) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693605) (lf 1130533261996294212) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001325701) (lf 3457359) (lf 7674674287159932289060) (lf 92919001325701)) (node (lf 61026184060967) (lf 1376340) (lf 61026184060967) (lf 61026184060967)) (node (lf 127557309112456) (lf 9298059828740921819182) (lf 127557309112456) (lf 127557309112456)) (node (lf 68727060930605) (lf 936823494652854280) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12147925139) (lf 13087473688) (lf 130849266253872) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 117661435084876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131956429430984) (lf 1130493675550572552) (lf 131956429430984) (lf 131956429430984)) (node (lf 1990771) (lf 738668407435853838) (lf 1990771) (lf 1990771))) (node (node (lf 828746454143238280) (lf 1008895937332641822) (lf 1071971067906097222) (lf 828746454143238280)) (node (lf 864792845361676440) (lf 819738700300075032) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810525) (lf 1130538756467507222) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 6789140491931134230550) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 872488965) (lf 3359023) (lf 1107993268392067104) (lf 872488965)) (node (lf 128105521160359) (lf 13086916686) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115943860034904130) (lf 1135012670488936512) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449944167) (lf 1130538760359821392) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3375457) (lf 140748494782500) (lf 11476787339)) (node (lf 1071961176664227982) (lf 138550008840236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114947140) (lf 9298059832039456702516) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 1153029265873731592) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84023517546408279848181766) (lf 13087719478) (lf 140753998102576) (lf 84023517546408279848181766)) (node (lf 93696104703966975552176150) (lf 131956428636256) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726246480931749908) (lf 1130494775330652172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566517) (lf 828740401459822606) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022421519) (lf 138549740724348) (lf 1108019656671526982) (lf 18144022421519)) (node (lf 2056371) (lf 8265060162915189489688) (lf 2056371) (lf 2056371)) (node (lf 6376054863) (lf 1130494776941264932) (lf 6376054863) (lf 6376054863)) (node (lf 141304157569216) (lf 936831191234248726) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 1071986461069115424) (lf 13221601413)) (node (lf 11611234443) (lf 100065759117336) (lf 11611234443) (lf 11611234443)) (node (lf 98531217785703672605851654) (lf 131952670539860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365787996326) (lf 1108019656671526939) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 43432789794827) (lf 3309933) (lf 1107976775717486630) (lf 43432789794827)) (node (lf 12282388627) (lf 12080234548) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806791) (lf 963875879145603136) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192058031) (lf 6051207673089068548108) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145159) (lf 14362001443) (lf 9002947957855609290808) (lf 118209782145159)) (node (lf 9076653869361651925158) (lf 810740302104395800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167513) (lf 137998239137806) (lf 5839167513) (lf 5839167513)) (node (lf 974903) (lf 8781695092272004923406) (lf 974903) (lf 974903))) (node (node (lf 1297089471455674392) (lf 819750800632234030) (lf 9076870070726705397868) (lf 1297089471455674392)) (node (lf 1548461) (lf 819747501761806366) (lf 1548461) (lf 1548461)) (node (lf 140752589668572) (lf 137999849930790) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178761) (lf 8781587010278994346006) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 8707610890496253411364) (lf 10134560903)) (node (lf 90673421238059478307651596) (lf 109961766567966) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120437257) (lf 8855337969871575646252) (lf 44535120437257) (lf 44535120437257)) (node (lf 1049465172316979368) (lf 1153003977105915912) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1543675923) (lf 3375485) (lf 9076897053841562697766) (lf 1543675923)) (node (lf 134702591025331) (lf 112163071557696) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843434569) (lf 9298239987019668127816) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722499121) (lf 6051198666989325418510) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1677910025) (lf 92369177829400) (lf 1107993268392083524) (lf 1677910025)) (node (lf 11511056563710617616408) (lf 9297933715856727310360) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 778333) (lf 1130531059751780372) (lf 778333) (lf 778333)) (node (lf 7986815033) (lf 738671707447132180) (lf 7986815033) (lf 7986815033))) (node (node (lf 99517413531813) (lf 864791194952532022) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575583) (lf 7527172388865490616350) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 135247849455643) (lf 1990887) (lf 1990887)) (node (lf 3293455) (lf 90164651393056) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 17180262432) (lf 1597573)) (node (lf 100617059360903) (lf 109964249645128) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441922744) (lf 900818892795478068) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906709733) (lf 140754334285892) (lf 15906709733) (lf 15906709733))) (node (node (lf 900803497552822404) (lf 3244369) (lf 9076626836764408348708) (lf 900803497552822404)) (node (lf 91277957943850287122169894) (lf 16912810108) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7181295691) (lf 8265105211006091182126) (lf 7181295691) (lf 7181295691)) (node (lf 110016824868412175078228012) (lf 1107960283043069960) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12147925125) (lf 1376419) (lf 140751447654448) (lf 12147925125)) (node (lf 31339772796967) (lf 688206) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704933395) (lf 1130511267736879112) (lf 5704933395) (lf 5704933395)) (node (lf 16443662547) (lf 7674584203072756809742) (lf 16443662547) (lf 16443662547))) (node (node (lf 101165338640520) (lf 98967322124340) (lf 1062977062656868422) (lf 101165338640520)) (node (lf 516147) (lf 7379562404179991855128) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 16844718112) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513899808129212) (lf 8560027923010472411158) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409392645) (lf 3522863) (lf 129749620408352) (lf 1409392645)) (node (lf 128104447385737) (lf 123158389325908) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681115943859833552900) (lf 963880282695057480) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986864231) (lf 1130537662458789992) (lf 7986864231) (lf 7986864231))) (node (node (lf 1155085) (lf 3195235) (lf 9002947946860493013028) (lf 1155085)) (node (lf 62126769446959) (lf 109962840309806) (lf 62126769446959) (lf 62126769446959)) (node (lf 112713566560397) (lf 8265006136212335362102) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368015970476) (lf 1071931485487415304) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 87421443301511) (lf 13423108168) (lf 8707746009480191049784) (lf 87421443301511)) (node (lf 105015777091751) (lf 6346391613663047041048) (lf 105015777091751) (lf 105015777091751)) (node (lf 7986667543) (lf 137998105100300) (lf 7986667543) (lf 7986667543)) (node (lf 139104664461493) (lf 9076626824669780443150) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 105014031999119) (lf 819749701120606252) (lf 8781713142954398154832) (lf 105014031999119)) (node (lf 4362575917) (lf 1080947480969461784) (lf 4362575917) (lf 4362575917)) (node (lf 6375989279) (lf 1130511269615927332) (lf 6375989279) (lf 6375989279)) (node (lf 3187075) (lf 8560117995003019984918) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3391803) (lf 1099009158747635744) (lf 1105927)) (node (lf 15771984011) (lf 10201186328) (lf 15771984011) (lf 15771984011)) (node (lf 44535120453701) (lf 7084333445201925619756) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161865) (lf 630578717843881992) (lf 7584161865) (lf 7584161865))) (node (node (lf 9961448981879698046982) (lf 3309935) (lf 882796791127900198) (lf 9961448981879698046982)) (node (lf 1482805) (lf 131953475846196) (lf 1482805) (lf 1482805)) (node (lf 43435743043599) (lf 918844280784126024) (lf 43435743043599) (lf 43435743043599)) (node (lf 131957436268718) (lf 1107962482066194444) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 7896026202252887867526) (lf 15033172035) (lf 8781713129760258621496) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 92369177919512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839069209) (lf 1130517865209397262) (lf 5839069209) (lf 5839069209)) (node (lf 135805995245751) (lf 9076861011850404134926) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 319523) (lf 900827139535339566) (lf 1153056760375722092) (lf 319523)) (node (lf 4362592311) (lf 1134999475678314526) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 1130534359494672422) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 1153049058022850582) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 828752495148138532) (lf 11208417415)) (node (lf 130303739125901) (lf 117658348077086) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047094345) (lf 7084369475098456277038) (lf 7047094345) (lf 7047094345)) (node (lf 13355938164705535279146) (lf 1107960283042938888) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14161191059) (lf 3473789) (lf 1044936275599491120) (lf 14161191059)) (node (lf 103916265447589) (lf 123158187999296) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396644407632502292552) (lf 8265105227498765598796) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 13577312605488242360368) (lf 1153003977508569102) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214797333) (lf 900827138058944536) (lf 8781587035567761784900) (lf 2214797333)) (node (lf 106115288719529) (lf 7527055291976643887128) (lf 106115288719529) (lf 106115288719529)) (node (lf 12765570287955020955674) (lf 1130538756333289492) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 958521) (lf 9002839851673342902292) (lf 958521) (lf 958521))) (node (node (lf 125906229502117) (lf 963877534855512118) (lf 125906229502117) (lf 125906229502117)) (node (lf 864796144030826654) (lf 9298077834343338311710) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925315) (lf 138001057890360) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 1071946878649925664) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 828753594659684384) (lf 155653)) (node (lf 8412526040113556504708) (lf 900827140743299136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 900814494748966956) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 1130537659237564472) (lf 1876069) (lf 1876069))) (node (node (lf 1188989884648439812) (lf 3293511) (lf 1062939679261065252) (lf 1188989884648439812)) (node (lf 1062944631225090188) (lf 11678318638) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912455598217) (lf 7379562416274619760686) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 747672308155727880) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182836929063844724740) (lf 3408255) (lf 1044942872669356080) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 13422461000) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556937) (lf 1135030259721961556) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 78070023454734) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214797321) (lf 810737553727979550) (lf 8781713136357328388164) (lf 2214797321)) (node (lf 101716973658265) (lf 7084360455804573614104) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827027) (lf 1130504671606538262) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 828744798566613014) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1204363) (lf 3260711) (lf 1107986671322202144) (lf 1204363)) (node (lf 8486285992611741450374) (lf 1080973874818842696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 864791195288076342) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 138005084799046) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3277145) (lf 1153029267752779812) (lf 1138699)) (node (lf 105015105872015) (lf 109962706092076) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 864790090139303988) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 1153022668803866632) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 47832447000599) (lf 11677491246) (lf 1108015258624950320) (lf 47832447000599)) (node (lf 30239992635415) (lf 14362001492) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933445) (lf 1130534357481406472) (lf 5704933445) (lf 5704933445)) (node (lf 9224480056519836713138) (lf 9076536752677232869390) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14832279693) (lf 112161460944931) (lf 1071986461069115462) (lf 14832279693)) (node (lf 1548467) (lf 8855301930079440338968) (lf 1548467) (lf 1548467)) (node (lf 1843421) (lf 138004279394336) (lf 1843421) (lf 1843421)) (node (lf 210014103650366) (lf 1153011674626949142) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 4630814725) (lf 3326257) (lf 1062963868517138464) (lf 4630814725)) (node (lf 8560118005452542083208) (lf 1135024764781297750) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412634141899923931268) (lf 112161461010508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 1130537662727225452) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988683) (lf 3228009) (lf 9076861023945032040484) (lf 11610988683)) (node (lf 1369155863667154990) (lf 123156980039726) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 130306155323533) (lf 9298059833138968330294) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211023) (lf 8781587002582412951560) (lf 7584211023) (lf 7584211023))) (node (node (lf 118209782161559) (lf 13691805772) (lf 1062950674377523256) (lf 118209782161559)) (node (lf 135802102669463) (lf 711652309242986520) (lf 135802102669463) (lf 135802102669463)) (node (lf 122060220809366) (lf 1130537656284774412) (lf 122060220809366) (lf 122060220809366)) (node (lf 1135041812513980596) (lf 936826793187917838) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 122058542669966) (lf 94568939421740) (lf 9003074085033454960744) (lf 122058542669966)) (node (lf 12953559221) (lf 8265105198911463276568) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 1130534359360454692) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1153029266813255702) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 140753998102560) (lf 1543626759)) (node (lf 33538393350181) (lf 138548666662936) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874311) (lf 7379517379178834346028) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388489) (lf 1153002877594271752) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 783713206178758790) (lf 3391859) (lf 1044926379994955814) (lf 783713206178758790)) (node (lf 64325255864341) (lf 12214452278) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644900102929465358) (lf 1080973869248528456) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946257) (lf 882782497476739084) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13745439023113) (lf 16912769148) (lf 9076897063737167347768) (lf 13745439023113)) (node (lf 35737953558553) (lf 6420241640352802766872) (lf 35737953558553) (lf 35737953558553)) (node (lf 696393) (lf 1130493676355878932) (lf 696393) (lf 696393)) (node (lf 1112522164304265398) (lf 675621310113693716) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1466531) (lf 1135002774548742190) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 783713201815928862) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 138001863180336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 9076897045045469675542) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155655) (lf 3211553) (lf 140748628738080) (lf 155655)) (node (lf 10847144912192639614982) (lf 107215269298240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11806208974138999439392) (lf 1135001675372658732) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7047258149) (lf 138001863196740) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325703) (lf 3457357) (lf 140748494602276) (lf 92919001325703)) (node (lf 1433647) (lf 13423149128) (lf 1433647) (lf 1433647)) (node (lf 114362699776136) (lf 900815588623450158) (lf 114362699776136) (lf 114362699776136)) (node (lf 68727060930667) (lf 828737101985349640) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10182981059645284720644) (lf 3539327) (lf 114354578571312) (lf 10182981059645284720644)) (node (lf 6936804533563976614036) (lf 138551887888456) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 1130481580922486792) (lf 123159329734856) (lf 123159329734856)) (node (lf 141303419347153) (lf 1107963581577822222) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101715094462613) (lf 918823944785068062) (lf 9003083072441500418116) (lf 101715094462613)) (node (lf 864792845495992472) (lf 7084369463003828371480) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056403) (lf 1130531059885998102) (lf 2056403) (lf 2056403)) (node (lf 1711436585662906428) (lf 140747554947094) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 1597587) (lf 3391789) (lf 1044942872669356064) (lf 1597587)) (node (lf 92919941079177) (lf 1080976071694614604) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 900825489865244736) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1130533262801600592) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3490139) (lf 1071946878650204196) (lf 9597722763)) (node (lf 1071961176664260774) (lf 117659287601196) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162573) (lf 7896107282434980642868) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091565) (lf 8707745983091911983112) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 84023517438318590189256710) (lf 13087703092) (lf 140753461166128) (lf 84023517438318590189256710)) (node (lf 65424633159703) (lf 123159664394326) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704818709) (lf 1130484879725854732) (lf 5704818709) (lf 5704818709)) (node (lf 68727329415253) (lf 1098956382188994574) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14765490316) (lf 11275624532) (lf 1099009158747635782) (lf 14765490316)) (node (lf 1564843) (lf 8265042148516679974936) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 135247849324571) (lf 1826911) (lf 1826911)) (node (lf 141304224555201) (lf 1153012774138593302) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 1099005860212703264) (lf 13221568645)) (node (lf 3154485291) (lf 94568200896536) (lf 3154485291) (lf 3154485291)) (node (lf 47834057990151) (lf 1135019267558703180) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577847527) (lf 1130537662861443182) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758734477) (lf 3178861) (lf 1153056755543883812) (lf 13758734477)) (node (lf 12282405043) (lf 105565196386356) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 8265042170506912530496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449731119) (lf 1153049057083326472) (lf 7449731119) (lf 7449731119))) (node (node (lf 100615985488007) (lf 1335380) (lf 140749836959800) (lf 100615985488007)) (node (lf 135802505322663) (lf 8855148807692109463576) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951382) (lf 137998239006734) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986896951) (lf 1107963581578133518) (lf 7986896951) (lf 7986896951))) (node (node (lf 53330676293663) (lf 1080971124496269356) (lf 1153052362060709992) (lf 53330676293663)) (node (lf 12685058221) (lf 9298167903037351002136) (lf 12685058221) (lf 12685058221)) (node (lf 141302345474257) (lf 137999849750566) (lf 141302345474257) (lf 141302345474257)) (node (lf 3514795) (lf 1107967979624644630) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 747687702794911780) (lf 4764917767)) (node (lf 59926672416781) (lf 98966650126366) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 900814489111822380) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 675614715594063880) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95668115988614) (lf 3449251) (lf 1153051258119880742) (lf 95668115988614)) (node (lf 93091568025198314593222676) (lf 131953610063926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535523156041) (lf 1135017065582329928) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856716849) (lf 140746884169740) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31338296188951) (lf 878288798956634136) (lf 1062957271447289924) (lf 31338296188951)) (node (lf 4362543157) (lf 774702704428941336) (lf 4362543157) (lf 4362543157)) (node (lf 794649) (lf 1130511268542185492) (lf 794649) (lf 794649)) (node (lf 974965) (lf 1107966880112705556) (lf 974965) (lf 974965))) (node (node (lf 10773348923200854310916) (lf 1008905283517022260) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 516127) (lf 8264961087021922041886) (lf 516127) (lf 516127)) (node (lf 1876163) (lf 138004547862576) (lf 1876163) (lf 1876163)) (node (lf 3162383) (lf 90163174998048) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 130849266073632) (lf 1138821)) (node (lf 127005338443943) (lf 1135012670153392192) (lf 127005338443943) (lf 127005338443943)) (node (lf 1153027620231151800) (lf 1080959579355742254) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 1130534361507938372) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370117) (lf 3539279) (lf 8560118002699601379364) (lf 110511187370117)) (node (lf 61026184060943) (lf 14362673238) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663051) (lf 963865983540903982) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 1062924286098276360) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10268876933) (lf 10940039198) (lf 134148203790384) (lf 10268876933)) (node (lf 9002857884217955877012) (lf 123158993305676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080987069898653896) (lf 1130494775062216712) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7986913395) (lf 6789140487533087719438) (lf 7986913395) (lf 7986913395))) (node (node (lf 84122707067016) (lf 1134996726899245086) (lf 1098992666072973382) (lf 84122707067016)) (node (lf 516157) (lf 7896026202248525037592) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 140754333909014) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719037) (lf 7231862349700968775702) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1409359877) (lf 3408175) (lf 140750642249760) (lf 1409359877)) (node (lf 128104447402121) (lf 117660831105102) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926090784102505085681668) (lf 918844286421270600) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986815079) (lf 140754334384208) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624270987) (lf 3490145) (lf 8560226089090658467876) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 98967723868206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 1008905279020630068) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368016167116) (lf 936823494653034504) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 87421443301523) (lf 12886237248) (lf 882806686732550200) (lf 87421443301523)) (node (lf 93696104730989123407757334) (lf 138553498501216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 137998104920076) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 8560117990604973473806) (lf 7852433461) (lf 7852433461))) (node (node (lf 86441664369572614550798358) (lf 138551552704636) (lf 140753998102598) (lf 86441664369572614550798358)) (node (lf 2056363) (lf 83568521494552) (lf 2056363) (lf 2056363)) (node (lf 778327) (lf 90163174998043) (lf 778327) (lf 778327)) (node (lf 141304157438144) (lf 1107967979624464406) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11074183301) (lf 3227961) (lf 1099008059235991584) (lf 11074183301)) (node (lf 15772000427) (lf 105563317338136) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 138549740404820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1130538762775740532) (lf 1908841) (lf 1908841))) (node (node (lf 43433863536651) (lf 3162479) (lf 140748628820006) (lf 43433863536651)) (node (lf 16308953267) (lf 12080283700) (lf 16308953267) (lf 16308953267)) (node (lf 44535523106831) (lf 1008911876090396736) (lf 44535523106831) (lf 44535523106831)) (node (lf 131957436268774) (lf 738667307118886924) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 6715326495144419672198) (lf 14362001475) (lf 1153035866164822072) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 819747501359153176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272585) (lf 1130504671069667342) (lf 6510272585) (lf 6510272585)) (node (lf 7986667575) (lf 9003056021156922195982) (lf 7986667575) (lf 7986667575))) (node (node (lf 10625756967207516225560) (lf 878301994572759086) (lf 1153052362329145452) (lf 10625756967207516225560)) (node (lf 16980091053) (lf 900812295054622750) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942032) (lf 1130517866820010022) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211529) (lf 9076734915458884042774) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 8781397866791225835556) (lf 11208302727)) (node (lf 90673421238057828838834188) (lf 112160789856286) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028805) (lf 9298059827641410191404) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110232232) (lf 74770012176392) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 82814444134824463330082835) (lf 3391869) (lf 1153055656166457382) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 12885540928) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843418185) (lf 1080976068271784012) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 6051207674188580175886) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825410071) (lf 783715955561054232) (lf 140750642266180) (lf 3825410071)) (node (lf 106115288719541) (lf 6715398552731947221016) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 1130533258775068692) (lf 761939) (lf 761939)) (node (lf 974905) (lf 7674584206371291693076) (lf 974905) (lf 974905))) (node (node (lf 95119098552453) (lf 900819991971561526) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292335) (lf 900806792127774750) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 138005219033136) (lf 1892547) (lf 1892547)) (node (lf 3326223) (lf 936838887815544864) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 101159767834656) (lf 1138823)) (node (lf 127005875364007) (lf 109964249694280) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441906360) (lf 918833291304992820) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443580645) (lf 138002668585030) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812293645844612) (lf 3342673) (lf 1153022670682914852) (lf 900812293645844612)) (node (lf 91277957943850287122169870) (lf 95669054717996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302214667) (lf 8855401021365870575662) (lf 5302214667) (lf 5302214667)) (node (lf 139104396091627) (lf 140746615554056) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 810731505810817156) (lf 11544059948) (lf 1099005860212703280) (lf 810731505810817156)) (node (lf 31339772796951) (lf 14362001486) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309215443) (lf 137997836664840) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 8560027918612425900046) (lf 16443662515) (lf 16443662515))) (node (node (lf 101165338624136) (lf 100066833752118) (lf 1071984262045827142) (lf 101165338624136)) (node (lf 516139) (lf 7527136356769936703512) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 138001057775648) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 8707601875600417259542) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 130849266253856) (lf 2483134469)) (node (lf 128105521160329) (lf 138549404860500) (lf 128105521160329) (lf 128105521160329)) (node (lf 125907840344261) (lf 1008916278968844360) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927751) (lf 1130538761970434152) (lf 7449927751) (lf 7449927751))) (node (node (lf 1206988890263601156) (lf 3309923) (lf 9076734923155465437220) (lf 1206988890263601156)) (node (lf 62126769446957) (lf 112161863598126) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886871693) (lf 900819986267308086) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 1098953083654291464) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615985504407) (lf 13422362691) (lf 9002893914660080746552) (lf 100615985504407)) (node (lf 105015777091735) (lf 6715326495137909162008) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 1130517865075179532) (lf 65426780905495) (lf 65426780905495)) (node (lf 138554908754148) (lf 1153022669206519822) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 122606218043535) (lf 900814494413422636) (lf 9076861048134287851600) (lf 122606218043535)) (node (lf 8389140541) (lf 1134990677303214104) (lf 8389140541) (lf 8389140541)) (node (lf 778271) (lf 137999715713060) (lf 778271) (lf 778271)) (node (lf 3195139) (lf 9002839852772854530070) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 1108016358136594464) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 10201235480) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4899528773) (lf 7379481350381815316524) (lf 4899528773) (lf 4899528773)) (node (lf 13282160193960349040712) (lf 5534689829625983565832) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9961593105863866925062) (lf 3375473) (lf 7674728331454972461094) (lf 9961593105863866925062)) (node (lf 29140480991253) (lf 138550545711156) (lf 29140480991253) (lf 29140480991253)) (node (lf 61029271330887) (lf 8855355999663247949896) (lf 61029271330887) (lf 61029271330887)) (node (lf 131957436235950) (lf 6789140486433576091660) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7896026205551489900678) (lf 15033983072) (lf 9003074058645175894072) (lf 7896026205551489900678)) (node (lf 1515577) (lf 92369177968664) (lf 1515577) (lf 1515577)) (node (lf 712729) (lf 1130531059349127182) (lf 712729) (lf 712729)) (node (lf 135805189939383) (lf 9003083042754686468110) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 352291) (lf 918829992434565166) (lf 9076897093423981297774) (lf 352291)) (node (lf 4362592303) (lf 6420241643651337650206) (lf 4362592303) (lf 4362592303)) (node (lf 827459) (lf 1130537658029604902) (lf 827459) (lf 827459)) (node (lf 3326217) (lf 9076861016248450646038) (lf 3326217) (lf 3326217)))) (node (node (node (lf 747680011046158471) (lf 3162439) (lf 882795691481890852) (lf 747680011046158471)) (node (lf 103915460010125) (lf 123155906297886) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416009) (lf 7379517380278345973806) (lf 5436416009) (lf 5436416009)) (node (lf 16040960235) (lf 140746615422984) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 3506557) (lf 1107986671322202160) (lf 14161207443)) (node (lf 103916265447573) (lf 131954281152576) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716465226540220488) (lf 138546787287118) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192107241) (lf 738668406630514702) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759285257) (lf 1134996726496591896) (lf 1153035866970128452) (lf 31337759285257)) (node (lf 106115288719513) (lf 783709903281045528) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827037) (lf 137998775877654) (lf 1827037) (lf 1827037)) (node (lf 860217) (lf 1153022669609173012) (lf 860217) (lf 860217))) (node (node (lf 6641602578041397330052) (lf 1008906383028650038) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 1080950779504345118) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1130517868027969592) (lf 1925283) (lf 1925283)) (node (lf 3162391) (lf 1098968476816801824) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 286725) (lf 3473695) (lf 1071947978161569824) (lf 286725)) (node (lf 1368103) (lf 918839888039215168) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568160) (lf 918828893258481708) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315726437) (lf 1107986671322202139) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205143286557491204) (lf 3342663) (lf 1071946878650023972) (lf 9740205143286557491204)) (node (lf 1062952877763674252) (lf 12080971828) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595131529) (lf 8265006131814288850990) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 7231871349203642138632) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182981044251920580612) (lf 3441023) (lf 1071964470836232240) (lf 10182981044251920580612)) (node (lf 134702859460773) (lf 117661166649416) (lf 134702859460773) (lf 134702859460773)) (node (lf 132505178579145) (lf 1135039055815114836) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363537) (lf 936826793187606542) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825475609) (lf 819744752982736926) (lf 9003074065242245660740) (lf 3825475609)) (node (lf 106115288604825) (lf 7379508360984463310872) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827019) (lf 1130511268676403222) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 82468069965846) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 3309863) (lf 140749836845088) (lf 1335435)) (node (lf 8486322021408760414342) (lf 1135017070347386952) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 900819992307105846) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 138005219033158) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3359067) (lf 936838887815823396) (lf 1006739467)) (node (lf 131404458746023) (lf 112161729380396) (lf 131404458746023) (lf 131404458746023)) (node (lf 42336231399437) (lf 8265006135112823734324) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823949) (lf 882780298453483528) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47832446984211) (lf 13087653934) (lf 140753326932016) (lf 47832446984211)) (node (lf 65424633258023) (lf 15033172052) (lf 65424633258023) (lf 65424633258023)) (node (lf 5704933397) (lf 1130537656016338952) (lf 5704933397) (lf 5704933397)) (node (lf 2007157) (lf 1153012773601722382) (lf 2007157) (lf 2007157))) (node (node (lf 12617678988) (lf 112163273637964) (lf 1099008059235991622) (lf 12617678988)) (node (lf 1548459) (lf 900803493592891416) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 138004547862560) (lf 16980353229) (lf 16980353229)) (node (lf 1720439936224313406) (lf 747680004737122326) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 9463472261) (lf 3375413) (lf 1071971067906097184) (lf 9463472261)) (node (lf 1044936279962468488) (lf 1135039058432458864) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1026930679425286276) (lf 963882481718313036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 1108015258624950299) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758472331) (lf 3309929) (lf 1153051257985663012) (lf 13758472331)) (node (lf 1369155863667154988) (lf 131953073193006) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 130305886822541) (lf 1135007169977679926) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 1153035862943596552) (lf 7584210991) (lf 7584210991))) (node (node (lf 100615985488019) (lf 1335374) (lf 1071957873766481976) (lf 100615985488019)) (node (lf 100617327796375) (lf 711652309645639704) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 1130538755796418572) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 138554908639412) (lf 1044913185855422478) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 999903581552427150) (lf 1008900885470511148) (lf 9076861061328427384936) (lf 999903581552427150)) (node (lf 12953559213) (lf 8855401009271242670104) (lf 12953559213) (lf 12953559213)) (node (lf 6510223393) (lf 1130537657895387172) (lf 6510223393) (lf 6510223393)) (node (lf 3416479) (lf 936831191234428950) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 747687701318516772) (lf 2617368583)) (node (lf 26941055082509) (lf 11275583518) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453641) (lf 864785692092792876) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388457) (lf 675614713043927048) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 86871016292486) (lf 3252619) (lf 140748629000230) (lf 86871016292486)) (node (lf 64324987297813) (lf 12214501430) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929432590) (lf 1135017065582280776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946225) (lf 8560172032700990390284) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 31337759301653) (lf 16912449603) (lf 1153055657374416952) (lf 31337759301653)) (node (lf 4362543159) (lf 7084324427007554584600) (lf 4362543159) (lf 4362543159)) (node (lf 5704851481) (lf 1130494775867523092) (lf 5704851481) (lf 5704851481)) (node (lf 135805122822326) (lf 6051207677487115059220) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1351717) (lf 819754099167117364) (lf 1351717) (lf 1351717)) (node (lf 516151) (lf 8264925058224903012382) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 16844898352) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 1153055655092715542) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3244321) (lf 101158828245024) (lf 155659)) (node (lf 88859811120685952352403462) (lf 963875879145463872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197744825) (lf 900815594260594734) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852630117) (lf 1130517868833275972) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370119) (lf 3490125) (lf 7231952429390097743908) (lf 110511187370119)) (node (lf 26941189349415) (lf 13691584588) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044949476249731208) (lf 8265042160611307880494) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792478797) (lf 882780298319101960) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10268876947) (lf 13087604771) (lf 127550328717360) (lf 10268876947)) (node (lf 9002857885867424759972) (lf 13690847308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131955422757064) (lf 1130484879457419272) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419314385) (lf 140747018076174) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101715094462601) (lf 89620801503262) (lf 1044949469739221062) (lf 101715094462601)) (node (lf 833265998702641304) (lf 7379517368183718068248) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2056395) (lf 1130534358420930582) (lf 2056395) (lf 2056395)) (node (lf 1711436585126035516) (lf 6125057705276382412822) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 7158066364012550996100) (lf 3440941) (lf 1071964470836232224) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 1080976073842098252) (lf 128104447402149) (lf 128104447402149)) (node (lf 46734412161093) (lf 918839888374759488) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041038983332) (lf 1130534362313244752) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476770955) (lf 3539291) (lf 1098968476817080356) (lf 11476770955)) (node (lf 1071952929991475342) (lf 123156845821996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51132458639373) (lf 8265042163909842763828) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057627309) (lf 8781532959386884407304) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84023517546408279848181778) (lf 12215148598) (lf 1108019656671526960) (lf 84023517546408279848181778)) (node (lf 93696104730989123407855654) (lf 131955757547606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852433429) (lf 137998104789004) (lf 7852433429) (lf 7852433429)) (node (lf 64329148440629) (lf 1107963581577953294) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 120958896734348) (lf 13087604820) (lf 1108016358136594502) (lf 120958896734348)) (node (lf 2056383) (lf 918817892102406168) (lf 2056383) (lf 2056383)) (node (lf 794719) (lf 138005219033120) (lf 794719) (lf 794719)) (node (lf 141303419248833) (lf 828744798566744086) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 1108013059601661984) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 95667712540696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821735768226848834) (lf 131952670539854) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911015) (lf 1130538762373087342) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891447050372) (lf 3195245) (lf 828753594659766310) (lf 918828891447050372)) (node (lf 12148170899) (lf 109963242962996) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 105558754050112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110620845065368920025317422) (lf 9076861008551869251592) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118208171532423) (lf 688195) (lf 8560226100085774745656) (lf 118208171532423)) (node (lf 135801968320663) (lf 9297870665461944008728) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272597) (lf 1130493675953225742) (lf 6510272597) (lf 6510272597)) (node (lf 974951) (lf 8560226076996030562318) (lf 974951) (lf 974951))) (node (node (lf 53330676293657) (lf 1135001675037114412) (lf 9076897090125446414440) (lf 53330676293657)) (node (lf 1548469) (lf 9298239960631389061144) (lf 1548469) (lf 1548469)) (node (lf 1153045214564942032) (lf 1130504672680280102) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3547567) (lf 140747555258390) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 7674593222366639472676) (lf 4765048839)) (node (lf 59926403915789) (lf 100066161770526) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416069) (lf 7896107278036934131756) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110461608) (lf 8781325793804024987656) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 783713206178758790) (lf 3187075) (lf 9003083055948826001446) (lf 783713206178758790)) (node (lf 101716973740197) (lf 138550679928886) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412365) (lf 8265105225299742343240) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695761) (lf 9076861010750892507148) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214797335) (lf 92369177567256) (lf 1071964470836248644) (lf 2214797335)) (node (lf 3825639449) (lf 7895981166252251250712) (lf 3825639449) (lf 3825639449)) (node (lf 598041) (lf 137998641971220) (lf 598041) (lf 598041)) (node (lf 7986913337) (lf 140747420729364) (lf 7986913337) (lf 7986913337))) (node (node (lf 10773348927598900822020) (lf 1080962877555081268) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575607) (lf 864777995511398430) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 138004682096688) (lf 1876131) (lf 1876131)) (node (lf 3244303) (lf 828752495148040224) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 134148203610144) (lf 1204357)) (node (lf 100616656707719) (lf 918844288233209928) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620231151800) (lf 1135002774884286510) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 1130537660042870852) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261243017) (lf 3178833) (lf 8707691955289546227748) (lf 110512261243017)) (node (lf 61026049810471) (lf 15033761888) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302231115) (lf 1080959575597367342) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 1071931485487235080) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12147957909) (lf 10603749406) (lf 135247849635888) (lf 12147957909)) (node (lf 9002857885867424645268) (lf 131955086458956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 137997836484616) (lf 1728595) (lf 1728595)) (node (lf 13651122103080490516530) (lf 7231862345302922264590) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 101165338640532) (lf 94569275613228) (lf 1107999865461932102) (lf 101165338640532)) (node (lf 499763) (lf 8855256894083166552088) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 137999715434528) (lf 6510321741) (lf 6510321741)) (node (lf 141304224653501) (lf 738672806958759958) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 114354578571296) (lf 2483101701)) (node (lf 101716168319113) (lf 131954482479182) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681079912863791333380) (lf 109962437705800) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 1130533264412213352) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3514795) (lf 8707800041680603316260) (lf 13624500363)) (node (lf 35737416622125) (lf 100067235512366) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947084) (lf 9298167918430513791028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167084) (lf 1044909887320539144) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 100615582834835) (lf 12885450816) (lf 7674728341350577111096) (lf 100615582834835)) (node (lf 101717107957927) (lf 138554572243056) (lf 101717107957927) (lf 101717107957927)) (node (lf 7986667591) (lf 1130504670935449612) (lf 7986667591) (lf 7986667591)) (node (lf 68727329169461) (lf 8781478919489890746382) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86441664369572614550798350) (lf 783720904101576748) (lf 8707908152260916215888) (lf 86441664369572614550798350)) (node (lf 1126004373065187498) (lf 963853888912998424) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6376054815) (lf 137999715532836) (lf 6376054815) (lf 6376054815)) (node (lf 141303352131776) (lf 140747555078166) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 1108015258624950304) (lf 13221666949)) (node (lf 11745452171) (lf 109961363914776) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821735768159698950) (lf 1080981569588297814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161895) (lf 140754334679156) (lf 7584161895) (lf 7584161895))) (node (node (lf 43432789794823) (lf 3244399) (lf 828753595599355942) (lf 43432789794823)) (node (lf 16308920467) (lf 117659824472116) (lf 16308920467) (lf 16308920467)) (node (lf 61028331806735) (lf 1135012667535818816) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796782) (lf 76969035431948) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7895918115861830975622) (lf 14362894422) (lf 9003056044246666379320) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 864783497632940056) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794711) (lf 1130511268139532302) (lf 794711) (lf 794711)) (node (lf 7986896951) (lf 9076842997451894620174) (lf 7986896951) (lf 7986896951))) (node (node (lf 1297089473536073752) (lf 864786796906020910) (lf 9076897092324469669996) (lf 1297089473536073752)) (node (lf 2072765) (lf 92369580621854) (lf 2072765) (lf 2072765)) (node (lf 140752589668560) (lf 1130531060959739942) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227913) (lf 1153035863883120662) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 9002758795676143108132) (lf 10134610055)) (node (lf 95119232770189) (lf 10603839518) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899512329) (lf 7379508373079091216430) (lf 4899512329) (lf 4899512329)) (node (lf 1080992018976014504) (lf 828737101985218568) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10134659219) (lf 3416479) (lf 882806686598234160) (lf 10134659219)) (node (lf 134702322573477) (lf 12885590080) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192781) (lf 1008918473160163404) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 675618014128947214) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 18143619751945) (lf 819744752580083736) (lf 8560226106682844512324) (lf 18143619751945)) (node (lf 101717107974313) (lf 7084333434206809341976) (lf 101717107974313) (lf 101717107974313)) (node (lf 778267) (lf 1130534358286712852) (lf 778267) (lf 778267)) (node (lf 958569) (lf 828743699055116308) (lf 958569) (lf 958569))) (node (node (lf 125905692598437) (lf 900827140072210486) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292319) (lf 900806792530427934) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 17181925424) (lf 1892515) (lf 1892515)) (node (lf 3522835) (lf 1044925280483049504) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1044936275599491104) (lf 1204359)) (node (lf 127005338427527) (lf 963880282359513160) (lf 127005338427527) (lf 127005338427527)) (node (lf 565315) (lf 98967321477172) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 138004279394374) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793297612932) (lf 3375445) (lf 882795691616272420) (lf 7379454317793297612932)) (node (lf 91277957943850287122137102) (lf 98967589650476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980235) (lf 7084369478396991160372) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 7231952413996934955016) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1237015) (lf 11543273516) (lf 1108013059601662000) (lf 1237015)) (node (lf 31339772698647) (lf 15033172046) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 1130517864806744072) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 8707601871202370748430) (lf 16577880275) (lf 16577880275))) (node (node (lf 253979) (lf 109962437656611) (lf 1099005860212703302) (lf 253979)) (node (lf 417835) (lf 864774696573861912) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 138001863180320) (lf 8389369933) (lf 8389369933)) (node (lf 210014640652382) (lf 8781388851895389683734) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 135247849635872) (lf 4630618117)) (node (lf 828755251310133384) (lf 1008923975214694486) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 112713432342661) (lf 1080973873006903368) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 140754334580840) (lf 7449927719) (lf 7449927719))) (node (node (lf 1207006482449645572) (lf 3342691) (lf 1153035864822644772) (lf 1207006482449645572)) (node (lf 1369129474381430828) (lf 11677581358) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 121510062301381) (lf 7896107283534492270646) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298240007367613317292) (lf 140746615734280) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118208171548823) (lf 13423370312) (lf 1153029269094957112) (lf 118208171548823)) (node (lf 135802505339063) (lf 7084261376612771282968) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038389123694614) (lf 1130531059214909452) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041812513980596) (lf 882783596988366862) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 104464276177038) (lf 900814488306475052) (lf 9076870055333542608976) (lf 104464276177038)) (node (lf 4094074925) (lf 1008889885857841176) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 1130517866685792292) (lf 15101321431) (lf 15101321431)) (node (lf 3219847) (lf 9076626829067826954262) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3473723) (lf 140753461166112) (lf 1543577607)) (node (lf 1417261) (lf 117657945423896) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 7084360466799689891884) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404873) (lf 666607513789169672) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593105864873598982) (lf 3408241) (lf 9002893904764476096550) (lf 9961593105864873598982)) (node (lf 64324987412517) (lf 105565330604086) (lf 64324987412517) (lf 64324987412517)) (node (lf 52232104501263) (lf 9298077857433082495048) (lf 52232104501263) (lf 52232104501263)) (node (lf 131407344877742) (lf 738667309400621068) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551422750854) (lf 16107462768) (lf 9076861034940148318264) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 963862689435271192) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510256201) (lf 1130533258372415502) (lf 6510256201) (lf 6510256201)) (node (lf 135805928259798) (lf 9076870019049658892302) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1351843) (lf 1008901984982138926) (lf 1153055660998295662) (lf 1351843)) (node (lf 4362592287) (lf 6641602572536254922782) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 1130538757541249062) (lf 827427) (lf 827427)) (node (lf 3457291) (lf 1153051257046138902) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1122313) (lf 3211591) (lf 90164651491364) (lf 1122313)) (node (lf 130303739076749) (lf 131951999451166) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 819750794927980590) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 738665108900970504) (lf 15906726091) (lf 15906726091))) (node (node (lf 945853788350218387) (lf 3539325) (lf 140749836845104) (lf 945853788350218387)) (node (lf 101716973625493) (lf 138551351017536) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716473473078771788) (lf 1080981565829988430) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 141303419363565) (lf 747675606019473422) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677893641) (lf 92369916772382) (lf 8707908145663846449220) (lf 1677893641)) (node (lf 101717107875993) (lf 8264925054926368129048) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810643) (lf 1130493676490096662) (lf 1810643) (lf 1810643)) (node (lf 1693418338862825528) (lf 1044916484390305812) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 8412526040113757855906) (lf 1080963977066709046) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738356228145) (lf 1134993975838146590) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990851) (lf 1130531062167699512) (lf 1990851) (lf 1990851)) (node (lf 3277079) (lf 1107975676205760544) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p40251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b2640992c791de21f2962c1d903d94b0e039809aa58306cc53352bb87821e2a904c6470cd90bce37f86230f261adc35a87b30f620f1c2d092bb0ba209ec2c480ed24de4824931873f05e60eda95fc41f0c1611c421b52bd8fce205a95dc7b3078e03b4937920924c6094439f83010501488e1fb9222a573067c1f2812103694ade0cf83e901b206da95ac3c30d2e1e3a3cdc5a70f3510763c087990f361c6431186028837077c025862b060208dc10140a3883a0e8c20d40a18146004c05052b380ae110a3dfc0110f7e1ef2958c68309454abe05884b9019d447e2e487a523f222ca87dd0fb0eea447a956c77d0ee243f2955c61f08814aa6310822f0ce14a9e0f083410466089a952c60d03d94a8e05982a101c94a8630e866ea53f0b541db529d80ae04727abc0f702b53cee94e8f570efa3cea94ec7750ee23cd242bc8d910ad0c1e21381df00b200ba17bc2f7060e0eda94dc25105014a6647887f891ab23bc46a52978c5a01642224879916221e294ac8f110294a4e38c8764a5230d7c5a9528f81f20eda946c0f7103b0154185811c8f8b1f1440e48a591b2229205ac0b501cd48c60f082270c961242400d2311001486e36082b0900f1f2c4034893a436224a945c67d0da94a263288226a50f0784114528581ee0552941c5050ba14a062d2840ca463240c459522184a20ac290cc3c9083147ae43a87e791ce1f9a480c3cb08311fee46c87fa91a3239c46848e58e321cf2466c7810f3522e647888729143234447388748f971f2c449483791ee20b23e8c7c911411f1e2d487bb879206b238bc8791162206a34dc3c724a9196643988f1114515e62d491ea893716ac24d449590e623c4461429f8a1214142e584eb092a488458585a1053e1eb42bc8abb07d61b1c5818b0d0b721e9448087d111ba1be434992188af32aec15c9218853f1ecc14f8af109cf0aec55d429f894a0a7c581449b87ae06b214fc29f01a248c455d429f853e0f841f58c84853f1b142dc87a512021f4446e86f90df6196432b89090f96224c41b89050f8e23943c384e709ca15e424d8abb08420a7c14e81db00de0e7c126869b119a1eec40f88b9041a17943a987770e2d49fe39983c10f1949ee1e48412a4431684282849524421eb493d527da4ce1be293dc3c908260d7454691f706f62c0c5868acf24f62b8238dc7830e36164293dc5b903561ccc1e083e70ea60b2c08092798f460bac93bc9011206211a93ac251055949ce324866ca03f179c3b046778eee1dec80f46758cea179c33b5271a0461df4826526f8be617e436a526d8bce17a436a526b8b72482a934c64d0ec1499e480890311b923863e588e0a4cb47e44795263878e104a930c3870825496e1c191f4a443125428485050b9616843d9926115e22c2c92d8781247e47ac1eb81ad0356496492b84b9018e164407d802f248a2c0c5528a730b721b141dd83e103921e9452b8901022e1f449108acea4c3142428285a115e22c2c92d91eb16062a941dd91f0a4bf0d6c92ec3b10569496e8f59236a4b3032c0d6525783c607941db5253a4a6101a92ac251050d494e8f687a4a3e31b148f85237a46e2c2a928c3a70559493e1ed9226a49b48cc203524ba4661012924c1f3079a0a02923c3bd077631d2922c0e30389490e07e81c2a483219c424c8f7109148fe214842b0b2148f63498272a4770b3491cc251079a0eda91bc2bd154948d61b68733080a1e2c919c8f510cd48c60e2922a970f0dc41b68b86a45f0f3c916c117035548ae58180d914e548a60d681a9079e0472913c2cb066148961bf819aa44704f40e152178c3a19b25b4c629088d202640987cd91de207a24ac5090a0a1684275849516062c2c1ec83a30d8a16e43d2890112161f443e688651012485c1f883f907ea2bc45398ae1033e06d41b38121072a101c15e8b68a42f2c0c58583d91576485c57883f314e603648ff521785761b142dc87a512021f4443288dd072a1df437d46dd8f461b6e8f6839481db1b6c2f886dc81d703ac00e80ec892b142428285cb0b4213ac24a9216a4430db4432840490db243420287cf8f9e21b241dc7cf1075487e36387530f4148763dd88b90bc9486e471890896d30ee45b4521787b22c2c5788b03242e29cc1fb83f915c22aec1b387530d920aec2dc87a712021f444328405077648668f58aa4a42f24ec49f83d90746072452b91eb035a06ac08b8aa5018e032c080810f160a2b3c1dd82bd005e0db439a840510ce1f1c42482eb05962a34570837f242b02340a0819a892b0f641d785a10f5a0fcc20783ef07e22c2c5868b0314e62b8455d85bb0d8a067c06c87a51212242c3e587cd1126202427281b9092a047c090812b0b22295c583819b0a9614743b08b050bce1934398873d1eba01c407652138f4a0a74484921191c620da907c6c7241b16f43d2520b8d8a1e925b4d1eb03562da408b8c60a4130fc43d94833920620ca903c0f7005d23d647b88f4a40b01c4073520390ca48064818800a3ff16ec0cf86c507da1e940db91fd921647ee45b8808a3f3240c48051f7870247d61e28412a3e7179446088ef117147c61f085b90f4a47be20491ed9202240c43251eb819a10361e981ac881717e42f483d70b5606ac3ce81170e850e562068395081547a60cf85b107be06d28f3c097033947961b283db0815) (ReplayFast.packedGroup 6 0x1f6c458882704160a3414990b9279b1bf49a745dd80c600e430a80850bba42ea114c1e1279a0784853806300fe08a29d2d0a7274a4f0e324938ea74b018c85b860f21764e943ee8863110e4e8c85e85dd8e3217729d2d38d011117762ee85db0fba1f6c43188b1110e209c22a93a50a6a14e49e1906ea7a305cc32093d0a7b3078411353d78c3e19ca9eac3030e854f4603184210a72115443e888311de23643e987ff27a14f4e057802ea7a3020c0028130a79f076c030930b8c864c2a045c77521790226044800101154f36849823327970d0c11353c9883e00e421c53c58a6a14e47cc93c1831a3d5a9d4c6fd1177191c36c454ba16a4ea445d4229831202243ee8863110e4f0411382290a964f1433653c1a74642f432584210c360d3c7cc853908aa18f485c86fd0cfa4b3410886d8a753429c03193ab21264f2483781db0c8a4f2c9d9820b06324e3c32490bf0e124ea49e053cb80c61084414881f10c623bc44387d308aa157404453c98c36192c11993c50cdd4e1e9c386b4a78f1c643c9873ca78b1c2485f53c38eca0d3c7cc53c1a1724efe1499080a77b187c22352ed84b20eda439d2ed10e54eee01c9384917722ec85a53b98a6a1d7a9dbc7190ebd4ed616286e10cdd4ece0ed864504194a9e32592a6a61f4e8422a52f983b605c418f92f9011122ee8538063216e4eac84988bb20de07843258233254e089c7cc834302e642f404492e1274522ee8538063084219149c7930f21024eac84983450c9219140ed8063271a02243ed88bb1162209c10593b185264ebe85c8703217d4eb6148820aa757018c21081890eea1dec04490bf217a42ec3ee87db0c92187438c88631162221c41393a520de4eac1a78f990a72115431e90b90e0619bc10880eca75710843b292690a6a42e431e8454a74b10840ed8645041a115418c85350ec94c3e7cc853902e64c3c22a48bb8c8a076c21087d50fba1f6c4788863116222ec443882708aa082c29a828d27494e3e8538063217a4e8c43e88ef0fa64e3a9d4c64503b6108493487630bf214d436b8455051a4e9e442939b04154e963b285f90e261b642f2867921714e8e21086410a6e11529d0c5350ec54e7e45c887ea73b0c0c08e539b9162209a9ccc64d24d217e436b539783b6191423584211e363fd40c280890fba1f6c43188b1110e209c22984550416138429b828d217242f49cac64d0ed24e4e2fc86de80134b1c460400780f641bc853864500ee3c6c0018001000e0024148936d041606c44148863110e115429a853702b20d1485e539188b24e3e044938d830a3fd29c5c29304154e2635b93878bf21cf29c2c41f0c2a14ac21c454b842a084422c90a71d06062403180890fba218c4438e8300c610849c284550c82152a9c2c5370a9742f43b087190ef642ea2a4c5490b0a152a9c1c7190c52180a9c0c52d08714de69b9937902612da62138b68a6ff05ac7fa537d865a4d82770c03700663b829bdc42108aa04b49bcc31711054dde0b993758a722eaa9b9c6410a7a11521acc8b10fb50d5e1ab83ab06b14dc60239330a6df1874339536183b64d829b6c1db0522082c06d936b90464da647387eea6cf005c0098154a6cb004c0ab536383b6082c97b8086a6c318e4035820ca6bf04c4412831791b21ffa189c317074a0c4a9aec5bf0ba11d1e09f85c30a8d0576241861f0cd905660ae801f02b11d063a385eb0e811afe01280c724511aee35f85e90d754d6e47d883191c620c266bc7330e6a335a9acc1a901ee48a29abc7b30bad4d563168204a6a70d3c1a28240a6a303fc017534f8cfa1b5a9a6c7190e7d4d2e38c86290e7d4d261d193478b82071219fc5a30f650ce619f8339076d4d162d29312a6870fdc1fc8228a67b0fd41a8533ba6764cf29a0c0f702ad4cfe2f385e90dad4cf679a87771e714cee3be877b1ea94cb636684e5111623dc44851b990c62322416d32d1059453e99d91b90ef6453a0f6c1d9007a09bc0f6533b8efa1ddc8a953398e3249a299bc0f702394cd605680e8a66702b40725331815a033a997c0f7015a00ba3b3c7810f691d8e3b185f30ecd4cb647b8904a487490c2c8532b83c21944114522187e24882994c5a50ba14c9e1d68282a64b0f4c14145d9884e168422445d78bb215f42eb5323921a21861d0886f10c14c86198890710a323b4428531f884e18a4224531d8bce1b5a98dc4270c5a112298cc7610ebe0d3c2a25317868a151298ac3f10dad4c4e2e085d0a55b02b407350fba55a43ea988c1e304a600ba987d2e101114b9603192e4a61b191c36a530b86420832984c29115714c1e1f88412a60b008430153038c8a114e2108452a6031ddc3be9164a5ff10840378454a5fb0b341db52fb83c2193c30152f9841a4bde3e687d2a59f119c96752f58462193c03a8224a5a3193c96852f3851a03b2978d2f115ba1cc456a52f18e661cd459552ef810a205640a92ed91e21f52420c8e710814bae32e820b25d31f3446052df91de20f2967d2cf25be0212973d2c7112d4b96210845325c70214970c87d25bf23bc3e952dd803e009407352db88fe119468e52d984a20aaa96bc4d516054b5670282e11af14b4e3988d78a5a31bfc36a52cf8842076c40f887d041a1d5422a52cd8c8e19ba475c3dd08091f263e488eaa59716643c44437883e10da227c421089d)) (q (ReplayFast.packedGroup 6 0x17760038e830902195485384930c6e018ca0d90b720de090c0ed8c3b0a7214dc7cc90bd068a4ddc7ba803502fe021c3ee87db10c622c4464882704160a4c85c864d0bb94dde0038481187614dc85e85391f320d1485b906f00c64f1403b9396a16f018c003863709024ddc7ba803502fe021c9d887dd2746218c85e88c9216d4dde0038481283a4ddc7cc807b06823d5aa0ec063000e18dc210848102c206349d893f11f31506e003877d21254e2e0ed938aa83318e443e540b8c1618cc375865ca81300d404253f78e3218a49ea53cb8ca24f2a85bc651068617762ee92930cba182485d45dd800e1b8437886eb0bba42da9eec71927af19443af53d1918e22c43ed8084a77f1e4c35a51b98fba46e432e53bda3721f729d8c00708da4e3a9d7c8ef0fa6022285ac6f10cb94286439808690b303cc0b481308117064442c40078116004c01190a7000e116485a845d277a4282467c4e10cf21b9c367454b91e2233a045d0a7000e116485a808b08d611742a58e83214241bc11e804d27ae076c0378645013e191c3248161031e064485c90bd1f323dd429b80f3065a04c43ff88d9104a4efc10747ed91de1fb246bc8e711ad4eb6136861109624f7a9bfd2df05854d7e01280ee9feb0cb429e935f2765022e8539093216a022c0038459216a1174850861f0cda152c837864500de424c8408ff508061b849d88b7983b64fda42cc049013d152e00390b508d6117474193e921410bf64818859074108a60ed829101124bdc10440078452429c003807520de01c478d9081052219140398f991fea0bc60b79408825b2d049d58b78821703cc0b4852d0086042a003d0b50452152c741812d20de429c32282f105fa001c8404dbf8d0a1b62003c0771e36016c43e881f11de1f4c003808490fb076c9d642fd9d063e649bf812d1f32429c83786450842016c29c845510fa23bc3e980891d050bc60b090a71d06152c02d82f1028605040c68f75006a020c3ee8863110e4e8ca0542f1825a41bc02d8f991d06429c32284210a72115443e88ef0fa60584044412d9d06152c010807b00f24ebc03d8f9900f23c6c2a582330c96429c02d80210a7205cc6df93dd025a000c7ba93d1071e0e4411182f105fa0fc414683b7054642e427093ff0f794f4618c834327a242f29eec4211b7e020c3ee8863110e4dcc3de90bd21720d0c1c7839104460f141f882a3076e0bc41688f750eca14d409653af8466192c85393dd1f323a0c78d81610466192c7fa94190632088c14693af281150667cc8f1b1fea06cc9e890bd0686088c53793ab87f206fa096c03501e604b4041454ba14e4eac03a906f0c8a424c0398f990842016c2a554078a72501a9d5d0a71d064eac84947fd8c3619f437e86b88f7b18f42708452825b1f4c47787fd0fba218c44387d511e21ef42108455025a11442f180d30021501e2109406a82b0fcc0df54138366100c0e854078c8a501ca08c31f2765501638c8760a7c3062c04f53798092026285fc06f27c11fe62be8542845308a474190b5217e08f43fc8161013201247ba817b1fe91fbe3f788808ff342d41148e83217e08f4a02848721421fe40c7809900923dd42968a5c8ff342d41148e83047a429c2108f9900da14e49bc864508aa21fc47887f9282202640188049282a3dd2a08c539084201b422a887f11e21fe40c88f7501e6010ca095379a14e3e6429c806d216a08a4741823d084241bca0881e10c96089c0c8831906863dd485e80f326f1505e30e87032599505607994138a5a041aa08d0a71f3214e485a82291d0608f483781e10c96089c1a1854916bd503e2e183f3038950363249292a8171d8c85e540980d2108429c81b308aa4dec440800f0fdf239c3f780daa80b08f404e804d009242847ba852d1609111e2138446a17f424ca0290bea80f4e6c22a5405830e3fd2a01d34102b60fdc9a3540188a64ffe06e93fda6d222029fdc61d27f3192433753f38792069a045c64901154fae337860304b21b4415850bfa17e429a9dcc047013942fe84993eb20de076c037864527e63e649dc8ff50eea1dec85e90bf2176192430e866f0dc21c0c84090b908060a4c9fbc20b058a4b7e96f881ea77341bc322806f03b6424c84093f70cc61dd43bd90bd21761c649dc93b304160c64149926921714ee638c864500de10844148863110e4ee29fbd09314ae1dd43bd90bd2176192438c8761028a1d7a9fac3a705554fce837864500de424c210854b863e152c9d953f18a7211529f7c6730bd61d7a9f6c3ef06a20e9420953eb83c208d4325822727d63e641a7808aa7d7192c11a81e1044a0a340368ff50a721dec85d861d0cde420420184210dc20b144228863110e11549d7c63d275d4fa6325823527af121c9eb53e7808614b40798439026221c447787fca74b109c02993a4a7cb0bf41c953e385fa0bc41db53e1a7464e6c985c1db26154f7e33c8698a7bb19bc33a861f09194ee69dc8454a7b70a3407453c388420cb49b993b327374e6c44253a5898e11129c8c64508420c641a293b31f32152e414853910c6221c22a4229a16a08a42a5538fa5c20222770c0632745177e38e83b686930d241a683b684534f0c114938e8bbb4a2c85c4229a14e4e94302822920de1774850842700c6181484085df010a00c477084c7272211122efc5df0bb6) (q (ReplayFast.packedGroup 6 0x423c06e861f014e111476e84a5098e425c7f786f328862de2a22c073000e210ca08944501355126a1c860b0086230c45c8438a59f42a478c906d20fe4b3c31c94190f9a230432e94390c0e427c91d90aaa88f42a478c906d20fe4b3c31c806705224a949b581cd16f151160c78f1525ae4242a21c1cd09fd4a969528f1d1e323c4437a9441a86a4ac2952d2a50a02225c3e692c7288242a49589070a88350648368f1b287f18dc229541980ce5062a1ec63904154a9696786f520e219149b592a5286550ee44d8500a873182c32e54378c6e1bd42299435a5ce14029b5c0670522082c9b580dea8674ac4a13d39b256d210e0038843284e3bf4a118ff309aa30dca17c235285d50c625592bea85f3bf47f98feb1fda01a4a16c645052250ae98c92b0a853189422253838eea4e0a860c6f50de64302a13c77d1fed50961fa8352a847118c7f9484380e6210c04e541f8e0619d2a0ec3f124f5506e9b68f1909ae42b29c1c77d2185210e0038843046a4e0c42182352823496400353c3a6aa19149b1c2912631482693692089087210c1ae8241000e2c0c58393632786135478985c70a6e100c5848f2515e2500ca03d26f27614f0e323835d20fe100c2e38af11612500c9e148439086001aa01c7af01454f9e07b9402a78749b433653ad8c8e4a2a421c35d048201cc04d816103164bac30f8445094a118c83f906d1e323dcc20182910b8e4eb476f923b21561bcc16288431022075a9d6c0a7007602fc0eb88110fd14e0e9c18b0309aa4e463be8f1ca7071df4854537b8b8e2c249b9c5a503514d8e9b1936d89aa134c79053639e3242b426b8b02a633221c414820aa61f193c11252eb88de118c84f52cfa0fe1bd485452a5836249c618c815880231fec008525988f6118c854524f82d24f9a922c643259d48f6037930ea16b194498c4ff580da4dea741c06726d9240e030936291ef18e497548f18c0e42d2477c63d1d05233e31e88ce91db01bc7fa48e780de501a471c05926350bce33e82f288171e1420548d9878648f233bc67724e1177621385dc91970174a0c48bf8dce4eb245ec06110f922de2139382916b01bc9e148b188424dca457c06f282122b60ec92a4836f067c0db48ab8b5249620f5c1d903d507c60ec81f083d307640f441ef83b207ba219c41f086510d620f84348877107c21d48a986be493a0dcc19f037106d60cf81b4841f076c107420983b6082222ac42108a9082e0ed820a914f0fe492244518842114222bc42108ad21be23a939081eb21bc07a482b916e20aa055c8b70155223e45b88b490c722dc447484590c621123fac8630fe91f7643187dc910b22c444247f391621fca3f5c8b10fd51f0e47187c2911b238c446484b91da212a33dc8f70cf51fde47b87f68fbf23dc3ef488b91ee222a42dc90310b52136481884c90232364408489b91ce226a407c8e7101d1f9647887e48f7323bc3dc467b919619ea2f2c8bf0bc9217e45e85e48af722bc2bd485d915615ea42dc8a70af520ae456857a8fef22a42bd43a190ba0e823f0c85f07411f7e42d83a0849f20ac12740f58fee03d2055c7e101551f0e3ef80aa80231f0c00847c18f8200423dcc7b900214e263c9862327114ece2fc86b6a6ab1914037930389aa114a3dec0690f794ade03793b29dc311ac77052b383be4d520f6c61303d94ac60379302a55710a4958479b8f021e6a954c5bb256d4a9e21392b2a4c70fc493152a3884e4aaa94bc64b25514a2603c92a28e4b1e0c392425d83c60972112c1e10449088e0f08222894710a425151e9839a47a2102c1df0409080e0ef820283ff077c0ff420183be0802110c1e10441110e21384428893109c22446898f0a1a223ccc7810f310b660f282d88a4710ac29141fd83be07f23cec7810f39111621384448883109c22050bd80f64a22853c07b254d41be21392969e3701a40378f108bbb130c222428b87620eb41a94007a14e001c037906f0bba0a2c039941b251242f4a0e80691e36026400a80e7283e05443a98a88a837429c003806f20de1774118941aa8430aa4076541fa83a429c003806f20de177414580730132005c0ad83412835507614585dd031e506a9f2c135005d4e9637086d4a73b0be41db47db81ee4e72145c7db28350a1614283a705153e6608081968fb717747cc93f10fb51ffe3ff88d90fe13e667cc906f00d6001a9c0c47527014e460219380a5eb19f435a523b8c4a4e9285dc3f52475089e118807503c24bd432782a3054e089a208c41127c9424e12f80bca1030b6c08e4007a14e177400384690efa1dc43bb9093217a42ec9f8871920de4e4484053f180ea08c49c653cb83662ce2414c86310514f1e18c853502b51fe62bf87f8844f089c85cc337076d4206003926921724204987c1db0c6e1084149820b1052218c443930ea78b19349c99268a76319343af52eb83b60a4c37592eaa75f4ba432e511f8b5e447a944c1e1069e4a229a1c1e1268606fa9d3c0090cb94e5e0f083430ca2088a35fc5a90d7d4e360f093caa703107c3059380a6ef10849f852938ca20d0c94950b78a6210e620f8438841b076c1064f7587a20eda741c1db0f7a0a649d345dd8bba4202464c623278d177674188c90bb91f6e3ed8006919314d485380070902108431b806308aa4e349d8481fa75e207a3edc7712179) (ReplayFast.packedGroup 6 0x3fcaa17c6470c361bf4337542da58251a454b53ef901650cc477818f025a4a969f7848a91df04b422c92a500ce1164003946109aa50b4477540d8366037a7d1c5a91da5210e4218f249ecf001ca1785010dc22c7429c94891ece1924a47866e99f73ffca068ffc867b001c84f8edf09564d049f393c1067a0d140e290b10afa161c265875119f53e867d08fa2a57f12a495f54458a7205bc5db5433800e50c626a8a90a85f155c58e54239fee1df47f753ef800e42a47f98f970efa1dc43bb81b3212242c485793f7171e42b4a3d53c3a5624b9c27d53758a5a10d25dcd3e717714dae0ba8a5ea6a7186c33752d7a4de1da283cc89b0a0541de0038ff31f2e06cca114fa19f3e2e3c7d0506987e2105a405c12d08b2001c405866b0cc608f496b8f1120d2419c836877b0eea135483b9079171e41d43768b20a5af001c9528f151e321dec3ba8f231e4a1c645c7876526da51c2952c00711de3b74848877b0eea42bca088ce291df41fc83d90bf0ef623bc671480b825a1164003880b1e3a41c48418edd215148f62b4855d16493b7603393c290170904096809708b2202c76e8f111e3222d47928f19000e1ddc29c848b1e464fdc5c78ef326da05a45db4edd800e04b4120880b012e11640328edd20ce41b437a84d50c6e114c440889b0a0214e42b68a5e9dbb04b404b8459000e1dc43bb848b19c623bca0c8827110a4d5485793f7171e3dcc856816914b5202e120812d08b2202c77a8f111e263c643b887771e4a3c8c1a28b8f247a3c82405c007025a025c22c94751016419c83684d5254a2e9e2b6855714bd202e04b8459000e18e43b88777174e05640d88ce311de4dac26a880a91df019c83f908911de2e3c8434ce380ce42c49e1908a974f0c649a990b109aa50ca5a0d4190dea3b72421cb8f1e45202e3b190b08feb0c640ad412d9086338c3fa812d10163bd40508f1904623c5477e816d26e9202e0968ce328aa04b403a87f519c6210c003880b1682027c018804d008e2e9c854909f288a3b7a5a0c0071086338c3fa812d101608c496b907f16824242967c03f28613e3e8578b8f8e324ec25a0cff3036605b42018b41282a2e6a405c0751016027c026804728dd202e118948a825b1fd46718843000e4b3c0968f1910164db45c78ef51dfa3e3c0b78baa9f1f191c29e93ef1e492e3e11e8f111dea3c5418f8f131dfa05b42018b8f27da2e6a405c12d10863bd43fa8ce3291a3bf2096c80b000e338c42187f5259e04b47c792d7800e2e9e26a9485174d202e671800710861fd4967812d10164b3c4218ce3000e1fd461b812d847a04b426a92d7290608f4834942f02da2e9aa41c069285a520c83d412d847a41b483f909105223e5c7f981b302da04b2a42cce1024a048c65e948517e94b3e9679492a92f08349cd8454a927210c77a87f519c63bf478c816f292552560928454a9274dd477a548d82de2e9a967c7f510864b3aa43c4fd0cba1294a4652cf800e51d458184d5215241b47f992cf20fe18e40d98edf014e3a0aa3acf9709aa521aa38c3192865515e11a809ea8ab08d405052eb809a496630f8444901742b4a0f90b289ff1bcc27f47f599c6001c40587f528e9202e975804d00ea027c11a92588feb338c405800724b208f405044ff81be13fc3fa889ca84751740b78bb928d22d12405c0071086515ca2a942328e2118c20181b302da0194a2e906d03aa0c7c148880b0f9a0822a48c1bf07ee0fe41104ed3879206aa671ced31e32210c77a853919c62c1aa47c61f0c3a3e547d0944380864e127c7c4d51f063e3c2e3944326a94b5e03492d71f1d52363028444a9173e4c3be8f9a9da7338c4218ed2a91314dc7d154879f1e019c7cb92d7a85a3e42769c0071da64b5a9c8d3911e294b5e96b8f96a90b0fdc0df5483863e50caa31d4631fe55206570812b160d51fe16780fea8fb14b4a244ce3800e338c975547b94ee06fc0e083a328f315f40d554778e0619b2a3ac4631e3151c6231907ea8db32540958c7ea8b708d403a809ca82319249db4ce399c6011ca084ce3a8b6338c00392eb28d9517e9cf845499c7001ca2d92eb1086338c769d4711fe606cca2f946914e5338e0038ed31f063e5c7ca85c709aa12ac6718cd90b42132ca39c5870ba151c626a853919c151be7698f831f363e5c7ca85c709aa12ac01f943109f6519644d8874a8b75194a2d946d90863bd478c94678a722c1aa32d46528b6001ca36823d28ce175ca0f90ad160551b6a2d8007009a2da496b90910ef642baa35c2bd23e15196a32819126e6519aa34c5c10381519e003945b28bd5196a2d800716061354a3054638a723e0aa30d0a90efa4242a2fcb0925ae51762e38ff2a15b135c26a90aca7074e0c84d87712129516e0269411a822516630f8446a8af118c848545588c63e5a24fc49f0171514e6de8590a4bf0fd492f54519f3606cc7fb544f9f2606cc7f7544d895610da9bdc4370bb6114a421d44d10860124023937b000d5136421804d28974bac003537b96064dec77e84d51fe5511605384ab286221d43f380bea5d31254a1c4edda5d250e2421c073000e210ca228edd013e063c78a90911fde171c23184d519c6175ca0f90990f7a510e33a888128771b84a1d4edd846a08f483d90691e2a4244322806705221354105942d26d6208c22d93691136)))) (q (q (ReplayFast.packedGroup 6 0x3c761ae8357063e30a278dc77923ad3c5e08b83cf0b5206aa78ac0450c1a197446188b9252a10dc96284a504be4dc2788c77d22bd3bf6022908103dd2d0631c8b409deb1ddc8eb42dd8faa1f4c94a87cd03de4b14105820d077e0b7412683e30fbe213c1984ef380c250223fac7cd16c24adc01287f499f7191403781db08421f349638b61256e115405281270f71338e322806f0526134ca154c9b80864dd25b0c64500de2d2e3e688cfa7b6082a44bc6af0e21216631b846508a62204963889b1182521a421c2a90c9e4a1a408c2a9261d1ffe97492ce841f148439080fe825b01b49bb40df81be083c0968459000e3c643ff88431dea01b44088539112e4fc479288b111060c5c42c936d176e05bc77e485980ea193c9ec831910b24de4779489781be3c644218ef50a72083c3ff88111e2a05d45af484381be04b4003820f1e321ffc42190bd1e4a3bf422c88971e3a429c3ba8f14912f42f479285370b8e190403a88970c9e4f641a08f15030e2d7a44bcf2126da1ba4a1a844e9087037c1078811846a08c49c847ff81be1ffc77a812d012e3c6429c8a9490170df420947ff81be04b404b820f031e42f478a87751e491a0613d868116c11fc601f84ab09fa226444b88b9258e4dea27fc0690f7a0a549ff44118a724daa12cc6f50dd2421a113c6510449075612c860281bf083c03a812d08b2001c5a584d500d2075411893f101be365c7ff864108a6220444188d7062e202c32590a7044a4f64a318f830eda0a3418c88591ffa40047b5861d0322104433782271fda1c247fd88cf1ff1037e10781d527e208c45a58069000e135403a812d08b213fc32590a7044a0a343f880df1102114429c948881bf01d4118864b044a0a3485393691136037c2e38ce30a0113fe003820f03aa4fc45a5806909aa04b422c85c71022430c29b8b1c83ab2d2c00384d5041e01d40f081d51fde13fc11a864b044a4f643bd877507ea3ff47ff861d0e3242f49f59463146913fe7f78ff70ee61de47ff93dd1ff907560038b4b041e01d40968459108607543258487044a4f6414683191e221d2485e8c9b0d8250bc03484d50b8e1ffc83d908f212e513c25484fe8fff01a43bd81871f4206cc29c88ef0ffe04ca64dc28d000e13542e38cfb1936186c440943b0cdd3c460968459041e2d2c42181d5090e192c00380691e2250bc2e38f17213641ec8479097274612a4379907911013c5e3bd87752192433430e87030cdd3c46096820f1696210c0ea80750c964f6411283f5000e01a426a82b1074e104c22c85c71e22426c83d909927461bb4a1a4f118eea422c2018af499f713542e38c9b11024da444d88ef0a023e7c3728f9c993701a43de84510a723e7a0eac8431696083c03a812d000e135422c93830b8e194485e8225051a326c84a90830806075264dc6370efa0bc47c94843825a025c1078b4b00d2001c26a8459174e326c408d43710851fc6034908b1f2223bc9fe88b083ab3e6ca28816d11de075440887f08f2b1e543a04c9b846a08c404b8ff7212a061c52d4bb98be21ad25b0c0af04b92d2e1078b4b215208d45b0877b0eea42bca0890b096c34244853942c9697083c32a94610ee24fc485848ef80ca5032405c80b1fed210e3be877120f64fc4845480ba8461dc49f88ffe867b0fcc20c420f800e04b422c880b041e3c447898f19067a191478d8efd0b8e51049b688431e3a121c78b942f1e3e12a430885031132225c45c92c70866154422a48438ee21ddc421433d8dea1bcc3768f1d1e3e50bc790420f867a01a400384d5101604b422c820f20ce3fac4779071090e41ac2e38b4b0a02226444b88b9258e114c3de84510bb641d42a8942f086612a48394b4b800e1bcc3769073285e41d2477cfeb00d2135422c86370dea114c440889b0b8e1402107c007067a01a426a88ef101604b422c864526aa2204443936910522d2c2438bb90522037c5b08c9b00d24d5444388290c8a0a44107831909aa22049b48b6101be0374001889b10fe22e49c28ce30a02171c67d8f8299c71bcc3768ce31ece50bc0d98ff899f70cb467d4f67a85e3e72671cffb03663e7a64dcff103663e525dcd355110e20a4440889b26d213547f6907d0b8e4f0c28084a90dc242145dc94451f212ee6322806916c20a3414c90870c8e4d3a5a5c12d08b20cf40038edd16952d867b380de9697420c7f6812d08b20cf400393551102226c26a85c709164f0c28084a50dc21bbc3749085210e4234312867d0d6a1e4c520c777211128fe30880a7007e09b406091eb086d0cf683688ef1016001c671945d1fe641fc148833d1f2e41dc0b781b3215a2d2ca1785d728d242ac38186f316990cf6096880b11de338c5b0907f05223fcc003945d090e01cc5dc855d02f63dcc024833d27ce4d0407b8a3f1482326c1fc8f8e9773427c003945d08b22ee4856942f215612a437986110a06226445c84330aa214b45e293e71ee52ee6003945d1772427c7b9852d17692d2e5a593ab16fd3e3e9e982aa96c341fc7f9800728ba42440c3840316c22d6c5ab85d70f5e42b493692cc99c704b4952800711de04b422c8ff32152511c3b88777215a3e3c6714f67836249c410748ef800e202ca18906d025a202c22c88ef031e06449f7942d000e4d54440889b10fe22e426a8f66a85b001c7cb945d285a) (q (ReplayFast.packedGroup 6 0x4ba630f9188a54b0214938d2f7041547ae3108672a19305dc82b50c38312457a85bd0b723ad42f63258672a16301ec7c950ad80223b3c0b8816522be0bfc7c050958c7a018c01984d3212a114a790c0111d9e116423384611e41425e02e9096a13305ac82b50978f7a4256970808284fb0bec13e508f8986110a840c6f508ca197283cd3a708a541de21b84950cb941d603880ad16c123be4779056a0e700f413392c4a0e320648ed506b80863fe617081ee96972d2c4094ff780d60c7c1064ff58c56080a7f8c57d0a8d3fbe09c80fe813f01cc0c7809e9fd708ec02580751f253e6631082009e4b0fc48fb4f11a52a230c32e4e8389aa50da467c5850ba11f6e02286191f3e0b8443d87c503dd1f06201818703ad09ae0bd9056802344948d487c1218a0044018804d0092011c8c48f811dde117429682671d05004600891a90f821f6c8e3826b08b21174a2c918884d700448d487c10fb6471c862826b0c0a18648c48487088d09ae3ed91c7218a01cc4678f251f32462407b80451f023e7c43d87c503de3c44170826b0131233e3ed91c7218a449416d88cf0316063c7c08313008218740f7881310361f3443c91db1f3e462424393e9103243ac8e98fa180de19149c54f9f8a5a10e2467c073224a026404d82350912121c87591bd231201bc3228edd008a3d6c0f788cf10253e660398f9f104221fc7929189008a3e6443d87c503de3c4404c823521d601bc32292b7278e1152788c18b031e3c42792c4871e4a2b3a7cfc07311724a547cc9189090e3c9404d81ef031601047c04f99808a10e42968f8103160472792c073090e3c7c04d823d03163c468af82e11f011f6e8628f250fb63c42792d12500620134024804723123e04777852d04ce15523edc18f0c1a11a431b8073224a3dcc04d823121d601bc3bb91d70fb6462424291bd0dea3b74792865c8fb73e5429687db1f013e56022860d0aaa10e443888b90f9a230c10582b90cb91f06008804b0f82471c3be915f046e3dca792cf5b1182233e96387f50a6a11523e0c04b002246a403991251c9208ec7c98621013a3dcc87584590912415c8af91bd0806338c2e391d3152e2a2c32385d70f5e19ba2aac4751d05004600891a884fb09f40fe413189de296a008cfdd02623d6c0088eef008e15543e090eb00ea516c04e88cf238d1f0629c8065008e449414886450f82471c9b1853908aa33ec22e8f21a37a462430f85dc8f831914234931908a915567ee85391eb6019489284590aaa471c31b8455110e20a43e0887d21d51f067ee8f5b0aaa471c03a88cf29221f02467c2311e2115567ee8f5b09123c848de413180223bbc0238fdd00e204c404e809908b205842aa90eb00d646a429c864508aa221c41488af22be06447c080f31fea06c4999828d041515568d48071026220448e980111dde011c04e8459015a3f74724806d0a7218f422a854910fe221445c88c70aaa471c2438f930c96462486282250c32011421b82a1094a4c940674555a3a601c489286550dd6315ca1c87111f1e4622098c0111dde3f74098855521d608c411a8f248aab11648d4806b015a01c429c864508aa221c41488ce82633f740088eef0262457c11e91c7235215242349466826301c4023809b02c202b47ee877d0ef6471c8eb91db046a1874875806b063e15544128827062e221440c91d30c7e04c4336870f237a46a467dc53908c61152098c5f50bee00bc8d480f10a7204c240cc64728ed15569ed820880233f740088f5b0aaa33ec40c823704763c9240cccfb00e202ec89290c5050a00f41338aa50fde4624026809b02c23e548af823d0322471c7c088ad0aca03cc40c87fb020d3e560268b690ef6475a741c619258a1c5c21c4cfb80e202ec892809d009a012c8c490c5050a099c55287ef88ba46a22aad1a91fba155429c8549152915560088f5b012e11640388fdd224a155487587ef22be08dc11e90c5238e00f413388ad102633ec8d447ef86ba05d418f835714a5155605d8f9f2249004605d8fdd224a029c00884590aaa06c47ca87ef1f32025c74190eb1f3f08c4116915f218a0a140ba8f9d84ce2932741d1251d063e6e32291a89f3301247cc80988fdf01948928075235243ac29c864505221fbc22a4f9981a24494047819120ae52440df915f080643ac1fc83f326113e5606880bb037e0e8c0d3455580223f742aa80970f813e4e325862112a74f641128203217608023e0d2c120ad15567ee91a90a9214e452f841182de415a18ec62d040500460088549063a2c1c2ae8a56863b02847ee91a908d210448e3826b847a457a131c2b71499004689280d101763f740088f810092064482b915f080606cc2aa8a7314e2098c1e38413075a0a1a131d1251fba415c0d9840314e2254c86280d11c8e1f041358263063a496c0fe92b30476462423a91c6863b0f641f883ef14d629bc14a831d26461e822aac1bf038251a41f985c315e22bec2aa8af892a7034405d81e704ce0a143e0caa3282a29a2008c161224a029c7ee8065017603cc01d8f990022431414281d904ce247c05e87e70f8100467ee80f30836475c29791a90a92041c210853912a600427c7c04d090a02727c1c62d04013dce039818f01313dae3bc915e9ecf4a541b181ee9e4b3c448e34f21823e135429c854916393c7e02684870139) (ReplayFast.packedGroup 6 0x1ec07b822527b20a9c1518347076e0c1486280370c1a4f7404287d5252a3bf40f7918905b64a72182c055060a0f4c0fe45e3a3a6036c0088ecf1eb601747ee93eb1ed6178c01880370072431418e91888bc700447678f5b00ba449412e80db23a63f7404287d50fae4a5440785e3218a22b482b816b03662d8c15e81d08bc7474c0088ecf1eb601747ee93eb1ed601542f14f6ba3ae182416d90ad0faa4a54a1d81ef1ed550ee8eb80111d9e00dc7b5d0c505fe3daa856c0111d9e02140448037215a43128e9c01123a63b3a9f5cfdd01b600447678f5b00ba4d0c86280370c1a4fac16d830303de457c40d817106b202029f5cf5b224a036c9a190c527ba178e2f1811ca7bb0044767804f00ae3bbc8c4943708f2206c1ac942ca6870154315830b0405178e00f8fdd01b6004476784d90c9e3d6c82b934302d64f2a06dc0db2351041e029844281b70044767846d0c6e3d6c02e93dd0fa64b1c0968fdd00f6115429a87ed0faa1364327877d22be08ac1a090c5250e4f0401b828d1f0205fc2a8810701e2003c06d81b102bd09760088ecf1eb60174370825d0bc646a498d93ea820f4a6408353dd80223b3c0428089006e06249ee90c4a86f183483953eba7d64312a1ac0b12555178e2f184d884bb3d6c26c825d0bc7471c13ec70323b509763be80111d9e1b8426c864f00ba39248af825d04464f6415382a32352007c009807b26363f74862827d076e0bbc16c85eb040509768af80111d9e1b8426c805d1c920d0419d83371fba097415183b7286a00c4a1b90c500a2016402a8eef23123e04053841f08f2182c07980850faa0d643df88c70bc61972a1bc0111d9e4c6c8d45435a2be46a413ec0111d9e017498d90c504fa50d4777531b8c6e11b498d425d86823f7419b833b09b2193c0088ecf00ba089400e8013235211b431b825d218a4c6e01b860d23710976724825d286a3bbc13e931aa86b18dc0088ecf08da50b4a19c7d3258e04b212ec1fd04020bec2f4825d076d4ff698191bca5d30044767845908c24ba433851d388da46a23f7c0ed09b113762fc85e90e8513668e987ef238e136477793fd09ba431489294318c1a18cc3758f1120e550b6019942380ba021226ed4230fa61f348e980111d9e1374875806111de449226ec4dd28460d6446393fd23a61fbc8e38633287219748c486050c121df402c91d722be0c041158202a8474ff4987c0111d9e4c3c0445415a132021a8dcd1b9010950363168059088d4ff60088ecf0fde12048e344d98fde471c0088ecf09b2116423f8479237a4624847c053211d4fbe00880851d9d4fae3be93dd8456457a26cc4d923514ed60c48088a63709dc1db44d9a3a61fbc8e3863309b2014c02791891f0251f426ec7ef238e4ff48e944d980223b3c8e987ef238e18cc26c8f5b09c24b948e98f5b09c21fbc8e393eb237a1ba43888b2089b3004476793dd237a136401b8039218a462426188e289b3474c0088ecf00c61fbc8e3863320ae4fbc22984dd09b211549ee91bd0176391ca068f8102ee021c3ea88b9252a4ed48c484c32662097c456931b2189503682b93ef015a50329dac60b276950360088ecf00c6474c3f791c70c66061409680871fba1f4c1ac807701ee231c5b090eb03c200bc89284270dd650e48c453fd8dd644929f7d3dd237a00447678063110e1f7404293eb80223b3c01b8039218a462431684c308914f760088ecf00c6474c3f791c70c661ba4269907908a6181430588812312226c27e84a5089141e631986e909a641e29bdc619086e4b14252825f26614d3e30f84830bb91fbe0088ecf235211ac8e991a90c7a00447678063224a4dec8c4861f0fde43ac1498ce3041646f4413848306b2177404280331ddd1fbe9bd918923a646a431e80111d9e018c3f78e4900f24f9c86293dd006e4d3c8de53e780b23e4a9eec61f09061774777912500223b3c8628037010a1f5494a828504ce41cc0f48c050c2e08cc8eb915f05c23e049e3c05716d1177602985dca6f7474c8d4863d00223b3c03187ef224a391c01c92e5010a136426e84d30faa1f4c3eb88b9252a1f34963884111de1154875937b218a186483993b5887210dc2cd8519271712dc446885ca6f74dec0968fdca6f7192c03c822f044a0a3431090a722be415c20193b4a6ef185c8395375802211f47674f93845e3e4a477c63f27151fbe89291d300223b3c7ad829526ee457c3f787cd0fda4dec87590a71fba4dd447747efa6ee457c9d580111d9e449402e87d30fc6021404087ef1dde029c9e393db84d63e029e3c7ef1dde11640088ecf278e4f4e23b9188a78f4eac30f80572722111486284a5274f099c06047ef88b20044767826b1f02013c3f7918908fa187c9d353ab80223b3c0188037006a43147c09391847218849c1c2ff04054dde0088ecf23a64ddc7779391006200dc01c90c5231218840c493830fa6022422c847d274f17748de5391a6ee3bbc0088ecf23a601749bc87d327074b1c8d48f210f794dee31f88bca6d70b8c9b5537780223b3c89291d3052a017401980a726f21f4c3f6937701b94de60088ecf031202029bbd1d326eb13848d4536d8c3210da9b5c61703dd4da630c944ca6c718f4019934f89a64b92992c2cd06a94c6622c8674a61f061482b4f2180223b3c790846100a64622984c18320ad))) (q (ReplayFast.packedGroup 6 0x240c1468f1b8cba1b8407642f7802a02cc17b820288234d0c78d430580223b3c86180111d9e0c1417f90c91f010c162088fdd27b620440ef80d300aa03dc182820303fa17b40179311015a0a1a408c0111d9e034c03b8fdd2132004476780d3235220448e3846d09b2036c875864500ee3f74a1980889b7f22e403081db0072182c3df8439086e12742cd84e510bb1f2c42e48cb89b2034c06d90eb0c8a3f740088ecf00c24be48af48118c4213643e0c27d2599036e03c881081a71f0485680111d9e3d6c02e8f9b231200e404287d30f9a036c06990eb1b7e431402a9391119536fe0088ecf1f36462401c90ad1eb6017404287d511721f0406d8dbf270a4c0c0c68fdd02c20d7494a810101a643ac72392c503de0efc892826104520c9419582fd23b7211c1754dbfa15a00447678f5b00ba3e6c8c48039010a1f4c3e680d321d636fc3e090ad00223b3c7ad805d1f36462401c80850faa4a5445c80db01a643ac2ed8639086e471c25282a7218a4b1412f912520e63bbc0278973004a033a3e0d30922be42b40088ecf1eb601747cd9189007202143eb880f20ae476c3e09124a63317e43a151db89b217142e391bd23b61c1c3db5309a2be42b40088ecf1eb601747cd9189007202143eb880f09b20ff482b818324f60fc40eb85c7237a476c38380eca60742b40088ecf1eb601747cd9189007202143e987cd01a643ac2ed8dbea15b004476793d31f373e6c7779303238e4d3c8de937521594c0e0088ecf090242b698780d321d600447678f5b0fa61f3485688cba38e232c89250ad8fa64b1c7cd8eef01a643ac7ad934f237a4dd49aa91a89f3742b48e380db00ae4c2406990eb0c7200447678f5b014e110c2528f9b10424c0a7cdc0111d9e00cc7cd530981a643ac0088ecf215a471c31c8f5b08b250b43e987cd260722f489250ad9eb60044767803301a643ac8d4864508d642b424191bd216f135497250ad81b63e7630f8057088d3e6e3f280be9ed700d423b8f9e9dfb0d5c18f8ae09b7f21f489241e985c207a206dc0db1f010a8e2338461237a4624135c70502b9097638291bc81b744941358f5b01a643ac0088ecf006a017404087d30f9a3e6c43e40d380223b3c7ad805d09b2097406991c70546457c9d590a704663dac7ee91d701b63e040b28b51216e43125a8c61705ce02041a5c81503dd036e06991c70546457c15380db21890a9e02a939081b7034c8e382a322be08cc9d5825d00223b3c7ad805d01b6206c1ac93190109036e26c825d01a6471c151915f1ed6475c30b90a71fba4eac0088ecf258a426406991c70546457c11980db04ba449426c8b6305722d4415380d3238e0a8c8af90a71fba08cc06d8f5b20ae06fc9e542a380223b3c7ad912500ba0a8c862803726f21f5c407834b1fba05c4856434b80223b3c984807b01a6471c0088ecf224a0a8c86280371eb601749bc87d5252a4dac8eb861d01b6097426c864f03c20d2c1708f8101ee36fc77782851f3936fe59c804f231225ce30c8efc8547034c8e3825d12e6136206dc0d3238e09740088ecf1eb6449426c864f00ba058406d8fdd054646246df915f2606431494b8459090602248d491bd0fa614e426a92c708a14c0e0088ecf0c3e017401b834b05c24de47c087d300ae4b1c2238459090646a48de853909aa11426dfc61f1b7e1362151c16100223b3c7ad805d00720a8c8eb91d381021f5445c8477270942de31092cc8547004476780391eb60174892816109b2193c12e80d3238e0a8c04180db1ed6457c3eb880f1fba42b6a0990569ed718746dfc23325990a8e30e84590cd9036e0b080d3238e09740088ecf1eb6449426c864f00ba392403d90a722be036c9ec9287045e0a3415382a3218a00dc04087d50fae4a54420936b23ae0d2c16d82e11f0203dc82b8403057e099c77781a3076e2d6e38e82d89673013c213802f018e11221a5c0111d9e00dc02e80810faa4a549b591d70c3a1f4c96381ef03d2176c30c826723123bbc9a791bd0cda0044767805d08b24c0c8d440db81a6471c0b0825d1eb6136432780db069643144b9c62116b50d2e0088ecf00ba00dc04087d50fa64a5496381ef0bb6181430c91890cda120c22c93fd2351036e1a3834b04ba13643278e4901b60edc1518dbe81b704dc0088ecf01a6471c0b0825d1eb6017406d8973231200e404087d511722ce25adc22f25992ce60088ecf0072136423b84390c0a1864966822f218925ce1d380d3238e429c8af807b03c239244b940db874e04dc06991c7214e457c03d825d00223b3c7ad912503c2017472480db231225ce213861f27ce43141708f8100ae068c017849f0891036e0088ecf214e457c0b0803901021f5494a80db045e431417086191f0241cc0d18eee81b7136439a92cd0c3a475a069cf5b01b6415c06984d90c9e089414691d309b2193c8d486370efa0bc48af8f6b1fb9034e8e980111d9e034c0b080890fa64b1c03d91a91fba18dc096496f9172004476780330bc61f9484981fe8bc71814316862b216e4622069c0db00223b3c26c864f0bc63e040698f6b22be05f452540d3a3a600447678f5b00ba178c7c08035010a1f5406d84d91fba0594079896f12e61efc5ad80d301aa2ce45a882a7037d3dae03d834127b1178e8e980db00223b3c8928f5b09b2193c02e8e490bc6) (q (ReplayFast.packedGroup 6 0x349c0b58d90a38f1eb43d28b0d120a167c34888f50f121cc458251bd96162c04581850f092e1b1427885d50f5a1e9458689050b3e1a4444584b6912b16f41f687af0baa106458184eb07e20fbc24b8abb15c248ac3668121112946a640384e49fa72c1c570875916062c04585850f0d8a13c47ea8fd30c9a4b5a8c4c5bf22bf1574583512594e6072452b50eb8b82488a78dc75905963c6a864c3ed0f4643168fe81b69127224c27150c38b72125c84c471b8e361d0a856c6cd0f49225644a84e4a143241447a927ea1331e9444984e4a1270ec41415071a64e104a82bc59d0e621e327eec75323c13ea6932878c9f371f244834f81a4ca39a2415c82b12153dd62d187ad07963d6e3cc88cd1e43188c98c86b89e374c8c3d34ef599ca1b346484eef87e21062767c5a51da53a263ac87a29cdb16e4734c3e71c931d4c3d148fd870e028a44ac807037120ee41d889490c7218c47e4e4787de48626dfc4a30b2125be311873f113f17e435a485787de0dd48fa484380aa07f23f0c11f0e920d523e1c21105551f061bd86748db318840ff45e98b4a1eea26cc5a5035912761f7837d082d0cae1fa90b905690c96192832b00de01b4734432b864a3a240358e6c864b017c03080631f510a8e030846b0c8a021c970845484fb1864839426583164d020e8ca5b149e036452441a580960802077c61d0c3e461a069c05d010102ae40a8088802306942c8400f801e02ac8d480110c8a43ac119827c80231b64151889f10ae034c8d481d10156003c06880111d9e391c0778fdd224a0c1413e823321d65054093c1d908421f543e992950f9a4b1c96292b708a61154132826106560c9409387e10f7e12743e1427d81a6004444f81e70156003c26c823f04fa5082077d12509b2034c3e091a912de1f4c3e688430faa4a542f48f8101ee01dc36c82a3113e079c42b81d10156003c0088ecf060a3bbc056804f01de36fc8c48973031a04f4078823e9b7f013ca2c496f85464c3a36cc96f0f82136405586470c0a19b22f4c4d9015609f40088ecf02fe13643e091a901560a8c42b81d10c8e004476780870fa61f3442186d90bd219b24b7c0ab04fa1362151c4d9235202ac323801105463b3a44fd0c509b21f04055862120e1215e06991a90156003c0088ecf006200dc01c803500664eac86291891f023bbc8af81df045e109c0568f2121d6239c7ee885380ee481a3e0c45903a21f049f780ab08b2004476793ab276a457a3e0d1a90fa61f343e0884383a2034c26c828d055243ac3f7c64504151f06055800f0cd61fba3dcc7430e7a0b347ba453390b6227c2994305a5de41ca0e8c01103a23b3a055c0111d9e02ac0e8c063235102ae05591a8820b03e416c40ab80223b3c0558031007200d401991891f023bbc3e090c50c5a074417f810483a31f04862862d238e457c3bc91d70616041647180cd040903c603c88428157004476791c708da4fbc3e992c70c6e04b482b80d3238e18dc0088ecf08da1f0486293ef0fa64b1c22a85351fba1f3442b90eb256e0c64a1e828d02be06c403b87d50fca4a643eb880f06b2231c4b78dbf22be4f047c0912503a23bbc05580ad060e0c148c440ab80223b3c3e6943d051e3f7431b846d258e115429a92b70632034c03b915f27823e041f181db08a610840688e4701e21ee424e80ab10a60cc4165810482bf01dc9af815e83a3004476791c708da18dc3e090c503a20aec15b94390186462425288e29b7f0044007835d048d215e06980770f8243140088ecf238e11b49f787d30f9a18dc963845512de1f6442b87d7101e1f543f2800f09b2210c154822b224a457c3e090c5238e1de48eb862b0632034c03b905708060dcc16d8dbf266a3bba6dfc40303a206c40778015014a424c102496f8a6a1f04862800f00223b3c4b78dbf1fba392411590c29c93004400790eb048e4adc18c93c127b536fe00780111d9e05c4092915f256e08ac875496f81a601e403b90eb1fba049495b47c1801e034c00881e70f8201e412147c1a38e46a43e08eef00223b3c031846d224a232e01b92ef286d1f0600881e7001e034c26c80ad04860e8615480e884bb013c067400fa3521f0426c80d301b643ac322825d00223b3c00790c5006e018472380850faa1f4c94a87cd258e4b140f792b7041604b41df82cb07c609341d0885106c60cc23e0c00f218a18348e384d90c0a1f0212ec0111d9e46a423691c709b2191c0088ecf08ce0974974400f89b20044767800f08b246a42368467238e46f4408c6470c42178e3828670882300e40c490a12709003e00791a8860b00d4a0488732701003e26c800f238e18843e042f78a6a0c64a4b400f801e3e049a18ef4801f0bdc18284d901a6036c8758645084200447678061006a021c3ea87d306b21f3496388c704164ac422a828d001e0c048eb86091e35003e2d980111d9e00d445c85e309b2034c06d90eb01a21b04723820300b201448c48eef0c1610e4967896f0a32003c6df42f7860a136406980db21d6191440880111d9e0184724915f119610447c08035010e1f543e988b925321f3496385e3256e115418c85350ef2475c7ad860b2312016410182db1f36009417b81bb02bd3e6e0088ecf006a0c1c07881049eb7136406980db21d619148af80111d9e0c1403084111f0200d40438359118e) (ReplayFast.packedGroup 6 0x31dc6558cc28f930fb464783c9107216c41df819f0f923244126880b2646330a3e4c839070e517440583ed0b620efc0cf8c7d1c924c8c4828907049a212442887c928c6324a63eccc518fa166493f88f323f232f49064f5b821e147c07f4c8f833e0fb42de83c9077e20e44058c8f198232ae126932286530ca47e9483987e24982194d1d729220ca22c9c3cb0f5a1272194cae1065222545398aa50d26164c1e18a730b7a475c734890511ea415c3c58733079206ac08b8caa8b270f0c2de85931f021e3a194c5a5112a29cc8eb8aa510720ca444a91d70ea61eb4a4b83cb0f32188c37085e90356045c3a18f5b0be61c64262866d23821ba48e848398b7a0fb41e481ab19da040408b8cb3077e0b2c3a983630e6a49e2194d1d7065220e2a4bc3cb119950761e58cad8f5a106241ccabb283a2a3241ac38724f50ca653985bd07da22548eb8aa5033e0ae412694972456521414e8835107248448fd890903721e9c1e485a503560ca408b87df077e32b2a4bc2b90b7a0fb42df94930f5a483458689050d260f0c47a91890f1e13ac2c985d0a92716942e954858b7a0fb43ac9484a45b0f14916541d870e5072a48c3c91015523603c8220a41b0fb49064c7198e21584636520f87d2483aa40c117034d20ee313820089cb036414e883b09c951d61f8925a9eb71eb47ad531981b23caa8ebca73112a4c6452b81cb23ae51d4a40548b8f5a2332a3ac5a507922a9434994750f5a2c32a40c89514e64c6452b81cb23ae17a41e485a5154a5234a488b0d0786522ca4054918f5a2334a47c4c50bad523655286e11602523458687ad260552361e1859f0f1e522e47991f924162c0aa44c59f0f1d4f569ea80a2a6471d4c16593230f45521e1a0807b2509521609594838f4e51de8fe81b8a6332254539947707922c2c55287af1dde2c0c55d85bb07d24c6458683c30d9a1e9448288f52903415c582531987921ebc7778abb0b4a2c0c06c80eb119a175c3809318a8f71d4c7f454779612072c52b521b81a2486aa38d471053951d63458693119a2c32a38d1fb107151be1f7927aa8cf0844156546385960f9c39983630ea60ba43bf832f03ce19541038240a8bb1eac05154558c56189c3ce54518706028a724c5af1c91513e12682b904e5511e2759446a88b1a5c2cf8790a56b0f5c466482f8b3e4ad21cec3bb288a219c202839d073609cc175884b105d511641b8849288951361cf826105d112de24b84b6a88f16fc2ea544584e60e7c175544187c21b142dc9188a877086c99e4895912a29ca350c6a90d42180aa19c3e1261316d49844bf787c21e8a5cdcb9b17ed4c663668f6090170fbc40552d78e664e02665c37b08252e6e2b08bf894070b2c1b191ac93eb47e449dc5af1cd1225644a89f5263224ec5cd8a0319934b5c6664a0399920f4c5028a0327961544665814303360234616542d87da4c225d6c3d51759482e2dd83ed241550560f9830ca7fb1b1c3d253dd8b0e13329d5c625088d24ee98c83d327221694892893b127e06ac9ee93ab02022c141dc8735282a2b84165835f27fa0bac08f8143108e2c1c42687551151505698c9391224a0f4c2d2893b127e4eac0a093fca827492c3c653fd833602345465391839a2c2298cd391039a4c64584532785961cdc8d65319a722449498c932705964f729f7c8f323f24fae2de8e68a7bb0f4c2d281ab022e2b3a993d327079a48b62d2922ca7b71a4420293d3a4661e3a993d31927220f941ae8acf07a616940d583b9160a040439a932705d54f2e2d293aba50206ac02780c5021e00ba9c8c9f515e14e0616591aca6f3081c19751ad878246b29bac85110092eb62d18baca6bf16940d55327908e47e42de8e489f371d4c3d18f9b0efd4c664fa8af1224a2b841bf8a8ca61f16fc28785d0975b1ea45d653098ea21e8a96bc56119914b2e479927ea52f0a048e3c627040546b6175884b11f21e328b0c387011a066a877c3c71ddd27d64fa8fd299e333c42b08cec997b1b3465e4fd3960a15845844efb8ea21d4c65f4ef58e6a33b2679c49709c93236a3984cc93eb16f41f692cb078e15e42f485a50356045408780c5022e3bec3d687af1dea498c1be8387191a2c3497489f5120a23d496b83c1183527d61f882510f4a39a436089f713ea48841568ceb80f200ba646ccc31f0233aa63bcc9318ee323463e8f81240d33ae6758cdd196233cc2cd927e9deb0f1c9658efb0b4a06ac08b87ad0e821ebc2bc8fd31dea43bc35a85f10cda4c22877c61b26113bd677d8579078e4b2c7e98413075a0a0c2d281ab022e1ebc3d6874101da104c1f7850f0b7a0fb477a85d10b7e1d8c984929722c243bc97491c719bd458636386c5191543be8b091dd235a42fc8774ef581da33ac6588cc319e63bd439b836322c14c26287914f16022c2c2788b029fa73bec3d785790a1e4b2c2d283c703560df40c685d10b7e52047e9489f8bd6227a77dd2cb0b4a0f1c0d5841901460fc41f7818d0ba616fc0758abb290248ac77d53038a1e175a974c7310e6632aa96bc78b0f1a1a442ce8cdaa597225452b4bad8d5a23325d4cbad0ac22ea293ece690e62241447a92caa40f167493f51f591ea1cc43c451d78ad233a28dec3030e81462693e87a4912b072c584928107a6169405d857916020724578918907da16f444a91bc82d7))))) (q (q (q (ReplayFast.packedGroup 6 0xa0caaec2ef076d556e1088097048d55663e78406aaaf16dc0db555587a60334143555387a6033492a54898d225222aa8c117079e06baaa7c3cf035555361e681fb2a4f094414154ff8da21b4c3014f9b87ce3e6a5a8c04116a12ce63148b38866b117c19a54d788ca549aa63c63929fd531603094c4a98311aca63544d88d6535a9fec3bf289949f62d7927c8aab01142aa507988ca41e2840c637210142c611790b0968311c45a0422980c208a297cc06125f11afe00a86bea24b18a4892536987d64ff2159c08d0565432601a94c0a12b16f48644ef389023bca0f4c04103d13e7e233909499f701b467d487d807a4da2127c0431f3d0686033887c81eb068407a41dd83ba093aaa2c5bd2a893a261f38e88a6db01149b655178c9a545a3f7c06f0fdd07fe31581fe81df186c07753bb88ee4eeaa43c18d290d09960398264916301b4458553187e64d1a91ac3bd24694aee92592ba8d9f1384373863d052a19e436753018ee24c021cdc62707350be617c9530aa5f18a4a974f8380b23e0a3e4c3cb0f9133262d58cc8a5d7121c97552b380b24acaaa5c3f3290155262cb84f70b91551e0d694a7019d55161f687a2aa87084499e4e898b6a3a22655c5b507c21d44655953aaa8314242e75125888216a4892553f8b7a48048fc81b506461e8a9e5c3d3279554f610a86d324e954ee1b88394864f47e43d287a10aee0c9c17e55398b6e048c0da5537857623aa480c7ab12011f0e1fa87c2aa6b0f8436382bb231115ee24b859b0af554ce0e2832899d70ab415880ad19d5424e1e69093061d517e1de90568737014413f8204866b00e43058637066a021c3ea87d311724b1c21c8551299d0cd631b80390c1615a42ae945f08710cce19a839b066554c607c8b5aa87b0184a1e4973a52a25caa97c057089154b60228619087154ae03980f70316056a9c3c623270d54a616d8740aa4f01bc83c53afa75e082aa92c4c10d6951f623a947caa47182c23a88f697a306cc5e8522ba4562aeaa15c06f28555486022861925894c160119304aa3f084c15555158c7a5452a6ec4d329b950ae322942aa79b0a349e6506b8c3241aaa6cc64f29b15476252951b8c1610daa8cc6451179545e33e86ff0dad545627092e4aa27130483754d58c9e5352a36c05128d9539e30d94e6aa2305140cb550f83160262a36c62704fe08025f2c29909c251b45f2550d90e65022a85c8092589542630c804525df4bbc962550782e20222a82c63f0dd21ffe23887feaa0716f40db5501a8ca10daa7fc6070cb953f695494fba406101aa7cc83110d53a0e2328e82a9ef16f49f591fd257153d6a1b94f3a96e0b0a9b1c46726c54dfe149937f11dd53c60d9853914f553be38280ec91cf11ac47354ed82e614e415154eb8e1619ba38bc0450c321c5c13e54c98c4a013424294c8a9d3122433a47178e2e10da788d4370c1a3c423f8c4d309561fc2a73c7090cdd4ea633e93a8a9cb099c54e48998c8a4b923f8c45b007e13f43f8889900161f9406054e38c9619baa70c2810d75536e32594daa9bf537ca708aa305722bf2a70c2b705762ac2a6fca9d158e0af455c54dd8c7a4b92a6dc2330cdd4af695e80c0a9b31c0436a54a380aa528aa6bc06325c63b82a6ac70125154c6e031931aa9a701bc47b54d1814e13fe27084fea80301a4a0054cf80c61152a66c67d25f5532e1a18760a993130422254c780c653160c48086a98717c435e45e58f8a1792055c0ab03d9530602f8165010152fe05380c0a373018c378860708da18dc8dc54bd8c8e09aaa5dc873010928fe2588a3ea973234c43c8436a96f4a5441f54b5910a236aa59c295058552c63258224a95f4bdc04254ad87be101a353cf11115907fe18081fe8d3f1a7c353860290d3214443454ab83c6078415554a9875206b2a53c49b009e330aa52c149029e00baa51c30b2889528612b82b0a93f109c21484c88e771ce439d8602a93b0fdc2e181510385526e2f985e70e8552661fb813d037d522e2e1813f038152062e1813f038551de32f848aa24b18a49e384471963032c0d7432999620ca4892546384220aba9c8c21706ad33261eb8798912b0fb4a3b4329865229cc44a939119914ad62d592b4998716ac661527987760adc93c54458c560812662c5ab19895106109823e85670dfc10b823e855f0acc1d682aea85b0f3ca405279849a09ca8ebc5b728592256194889515e1474610883569deb166c9c5428b85160ab244acb050aa2225453983df0b7a3bd458283b923a21e8c482890d11ea415c8eb522d8286066a8ebcef507720db43e784050b4a2c1c2df85d3161a1ea491b51d18e921d4c5838ae1028a15228e0c2bd0d2a3e0627894409deb2b3c724c5a5245d331608b8cc387ae06aa65ec3d7093613143cd4cb186522bc2655d1ed0f4532862df8c938f66174a647c7330d2e511491a88f311f20bf4425944c98fb213442347c98b46522a194d1d7112a29cc19487c91519088e328822298ef166493f4c718e663bd23e4c3870f9231cca018c708f930e1c3e48c7718fa51741e4880b191e32bc6598ca10b620f0c2cc8e6925d23ea2647c117035616a45848b05161a2c0457085b10d2e49f263ecc7719620f1447e8117035616ac3d84c77870e500c9168cb08f93067c3e488fd0f5e1eb41f685bd077e0b6c1e488391016) (q (ReplayFast.packedGroup 6 0x580a9c9c5f3272557fe1f695ff2611566e00a80250239550e66194a702390b7e1fa821107da16f4aa1959b06a509c641b87df05be09c2b4cd26d25e90cf61e4833c90d30b2c1ed964d10d20cbaa55c027004252aab4bc3d5076d5a560fb8284ad2718a43a155cd8cce5732b48c2810cfa5a3e31386b4ad1b009c01080e4ad17009400f80e89a0b01fc0ca4cbb8e6a3412391c7230a3e0b62653d1ed27d5328e65d8ca3194d32ee1b68363197556b61f695acad1308441fa95b4ad0f0b2c174568584224c861fa9274a4a70f84929413387ce04cc3ac812526410b5e3c182d7076d486e90091f9243559de39b859d020646b2b0fc3b92cbd04ce2da961e825f0b2cb3b40b381660a1a006c133001a04bab41c3c129115a060ef81e1048149861f99260acff0494b2c567d85a60d52b3dc3f32cf30f1c20c56778ea60a5ab2ad65510c9597e1f0965eaceb0cb4aa2567390ca47e498453798ea64de2b37d20123f2540c90680d12cdd59c61d39638acdf1b0415a537987ce0d8c165819f0b7a551484a9323120e0344125885126f20aaa665c3f1199559b61f7837b082959ae29c81b499470d9c65155f181a20fdcaf856698e32526c3b056678422497a145c3f504220decb3391fb1216551490687490d820a2ab33c37b07da16f4a8181b501a2047cb30d6610f85599642888a8acc7081c06882aaacc30ec4aa1565f86da101ab2ec2d32a85596e15683a7082559661f3875926423a221a3c3470555595e3108202acab4804a815653a40247e43f083b12435594630e866f0be61cfab27c64b2ae959361ed8406a4370fb490d564b85962414483884910a20bac0b48330ac9342849f5431d80b20c72b23c07101d1591600b801f0131590e14382832c8301447fa563f87a257ac20b490187e22402b1ec3e124d558ee1dd827084e70eec13946dd87b61d4c2dc86dcac730ac41568079255958de00e8013019d58d62de83ed0369540e1f69502ac674a140d555ad880e480cad65307878a4c1a24fc257018e127ab18c4c50d7558be15682af04ae4812b16c6c101a20abab15c5f90be21d92b14c6510ec9589e0f181e10559431690683ed0b7a4312a55c0e72955589603892ac899f1adc26756238c4e1adab10c215055d587e3ac87a6a5db1e14976561d8be21adaaf7d5ef055d05360a68147005d55be3c1956eac370ac4155864f27b1586600980e8ac2f005404c55ebabd63322b0ad46509f134062b48d00a9f353e4b084cb18b520f3c65856138e32407c39e561187761022abdc3cf0b523c5c45586bf2af6553ab07c8f30f1d1f862de83ed0fc1583647990568fc348048fc87e0ac170c3431583108f230f0c139935b0f2158260808cc2ac0f0f0c82b560592161e9ab01c241049201d494356018b4e1aac3ce55ff921647eca9c55f3abe61e3a193c3eb10660c9aafec3e1081157ee48282ee852f0f8c8fc884d052e0bf2afcd233081157de254936cabeb0fac14ec6c7053957ce2b987a4abe3170c0a881c6abdf19443b055ed87e6496aaf5c303198550ee2d58cc306061e7284cc5b921314e660a0943aa43f09fc0d75015a0324e6480a42ef87c6487a13cc3cd05de09e2af4c44911c6014c14041f9879a07e4ad955e78bea17ec36a559b8e92047cacd55e58f561ab495a55bd8c9256f43b055e38b0e031405c55e184821c24051559987da16f4acc920cabbf160caa755b587da56d2aeec2cd06a109e613c83b6abb7070c03b81c4abb30f3408d80c9034d575e04c95d30092069aaeac8f323f23a22780d0031e020a6480a55d3808e0262ae8c73d061d573e0398154ab9b198430155cb8d9a4172ae4c0470135571e3248760a66b01c499a55c5a6ce01cc04c55c3a3f6242caa255c18b6e0fb4744812b2b3156fe1f59308ab7b17ac33755bb80e6056aadcc851066556d612882ab24ea034436095b52a05089e03a8226ab6f01d49ec532b8492090403a932aab6b47f4906523987f248e2aa6c6a92a9956ce0648280ab63048419855af8e92047c1ad55ad8b7a4ae2111c223044201ec2a455ab87b60d9420355a9877a1e32ad3c5770f4556963a495448f4303b480a4297852e1e82ad1c7490d821e9aad0c68b04e553e6a7c92788f371aac3cd559f8afe1512856c5b921595676038807703290436aac890c8213050c2a44005821a0014084559baa8a56668fe81b48fc355143f081b4aaff0794abf553f87c254fa90dd20d2436540a9eec57d27b9565e3c28255076d0c9e193829aaa7f23cc47f953f2ab14f9609d93e4a12701c404e439f83e61a2c3939092852f0e7c14b832eab0723d43c740e381c6560a658c11b196156560f3830c912f141c44b5593838a02b4ab355918e7a0c42450c8a10d31563e089811b005d556e335955aab1b480c0db558b8052039aac4c53128912f9e1ee83df17cd561e33e8282887b10f4245558587620e9c0ea558381c200baac0c1c32486056aabfc2cf005d51c695483e928e155f62d483cf115606ac45386bf2af7044c0175579855a55d41585577835609740d641d5a4ae07541db4bed87be0f6c5f6538d80f24e32abac07927b155ce0d681ab009e4cc29bad375066555c60f98242aadf0b441db556d884e122aab5c5eb0bce1d92aafc3cd2abd55a6a7d92b8aacf070c0e2956580ee03a2ab1c0530891558638f8602aabf) (ReplayFast.packedGroup 6 0x37d2bc5cdef0dd237a2bc1c8c1046e08b411d976f1bfe375c70f90bf047608b411b88c12ede375c70f864500de38f4bc1820b104e221497f85352f165e1e3269786af170ed41d782ad2f1337fc1d483af082636942018ab8af0f1e0c3af57858bce1d7abc1c23b1c7a08b46eb8785051a0a4c71c97818c9a1b7a307c7850f06077c213862d0c0510ce307852b095210cabbfc28d0dbd5df63b98e18aef7390ca058e12aeef1de4722576faede5ddc3be97790f0a1e046fd8df90c1650e484086e10de249b46fe8e0b1c021ec414f86b4aef318dc31c8dd2aeef1e143c181df084e18b4301864d2ee55dd66e787731bbd5dce3be87711c115dbebb797718efa37eabb7d76f0efa380abb7c6370dd6502c32e86072ede1df46fc576faede338c3be8e01299237f2bb7c77d1b9d50ae149942aaedb4b1c3e694191bb61ef46e9576b9c3e38442308d20aed3182c3048e16aecf503428288e2aa0312a430895010a055d9632281a110125482b0ad5f709525852b98c3cb2e615d8e03a823101392d2e5a59520aec301bc9d754b7a96e0b02bafc26925895d760338291275d5d6e03a804b045a0272bacd759166e1a5c58b57598d2a1a4c58c42f585ea04129d7c639275d58162de83eb25521b348fd9604868f0ec41a3575783860ca2b26c3672c995d562e083f303855d4e1c98354ae9700e4308843883e3010430b81f0adb75b6c54b481584d22052b20c3012c814f86039804927c15d26ba4974b1d7d5d46376937e90470684a5f87e7104506060c481811cc945f68be919908de45d2ba7c52f183d5d3688c845d22155d2e23b9174ae9311742358eb2a5bf01bc14988ef25be0b028bec46322f95d1e18c87cd256d5d16038809aae8700cc0425741806e0212b9fc06101094bfe32292feae7b08eca3654b9896200fca5c88bea96b52d4367573ba29a117489f5739a282117489b517da2fa11748cc5737a31611748d55735851a1fba873c63d243939ae0b78e6aa1c3439c22e90e0ae6716142e74c0d8d2a3032852d0b308ba429295dc3b9057a1a4c95d57318f5a1e62b97c5a5035d59fe165967eacab59541ca572d857a5842405c3c710155cae15e8404ae530f2c3d5879aae4f0d7c202572586da21b2b91c0d923515c7603c94b083730fb40dc521f8f9e0e5213cc2790b06487aaadc37f2ab50cd603183349d0701a474154c1806e5302b64c1c92e3959761f296c8abbf0dfcb2e50ad87d642b2a6dc61d29b5049e037812685bb010416e4c8f8786323a7cac6391f291fd603b87f4a6f701149bd4cebac4e33aa78dc3e71e354c8e1f393229e3b047c78e524f883e493a922c06f24890bee17f95df05f555fe1e7958f2afe0c52b90c30f278e0c32b8fd53f105d560e1de95829fdf04447f7571d87be54e2b8dc3fb076d558e263956284b7096c344521f879a0bfc90f57198b5e2fdab8bc3ab07460c3ab8ac025002e033ab85c1df2e155c4e2d5879ca23f0f8488f57118ad615b452b570f885617fc2fa87610a855c36ac781aaae070a4cb81570b83c60a0aafec3bd2bf95c2631386bc9fdf147c7f745958b2e165458857078b56126c0569546ae0b1874310830eae0718fc5bc56fdadfa110ab80c3d128755bfe1e8873b0f395bf61e7811b00a6069a2d3c5a709915bee2d484c8ade3077cb7856f992460adc48e56f78bde17f435e41a58c4e06927f7c2cf1fdd530e2f394c2adeb16642cb8b18ade7005400980e4ade3078411f44418c4a1102ab1c6252ac55bbe1ae8406a6a306440c79350ab1b0f7cac6555d8096424a17dc2fb2ab95bb65aa836716ad5bae314873cadbb5b745384cd38aae158466956e9827e1512b73cabd056e2a9a5fdc5990b2e2feab65d6cb1515401e14a8291200d5b962b0856b16095b8e2f985e70e7957460ef81e52ba15b862b68561168d57e61de95f92b51574630085ef2ba11e4612687310d2e1e42926d45f077a4932b6fc8f5105d5b7653482b714d520062d883df036f172440081b6adb72a2c0e68a66adb315b4b6c56d7adae072c0e78a70adb315845d056d79492073452a56d586ca2a22ac8c3110e32582cac856cbad962a12b69c36714a55b461dd83bd15655b3e3878242ad9b0da456f56cb856e2a0ab64c5b7025606e2436c3e110da4c22ad6c5ff0bda1d0a416d44f105a4da263ec1c92b590bae63e82eaad8f4da49329488ad8b49943c74cbb8e8232d48984cb78c561cfa65accb5197632da65ac73319692056043881525895b0e03b8156ab674acc1028627099107d60fa95b2ad83032408a81a6ac2f01c4b0b80e6ac330054b0c56bf831e070ab5ec0150026039ab5dc203003e17ac16c56b980960262b5bc025003e0392ab0d23f2ac21642b5ac241047e025c33656b38e420b62b04ccc3021e5824a4c56a18ea630aa965d6a125955ac65b08812835316a408a81a8acbb04dcb2e56af877a0d7c903923311d55ab69f79206acb304acb2c56ab828601c40cd565387ea594a65ac73119695a76349969ca1ab0a6486a56a987720baa91ac69324695a9e02a82808353032c0d44c6387720eec6315609a94e038aad3d60905d50a5e8fc95a7052d5a961de878ead47126ca53954726625282b50c3c1025f47e409785771cd15a7e1c3945c8fbf09341df87dead3b1ccc3c5569b8d5e5552ad8c2cb06c256c2b01c5e70c4e))) (q (ReplayFast.packedGroup 6 0x27ec41383592e7d27ee03089fb1c7a190c1068e1f2eea36164438cbf8fba5cfa4fdc7850f06193493486df06320a3410449f7920608a411c844d1a42375c0308deb1c7223bc413835908ae38444f1c0392e7d115e6eb80611bd638e4477882706b25d0c69f8051110a18fc0ef84271c3e4ac4270812d1aba363422b89db80ee00cc01a8d3f265e35ca4eacdd71bd6357476e8e1e920708a411c844d1a42240c23b8e1092071164a0644579bae01846f58e39295e23ba114c229089a091a114c44d0b120ebc1d9858d04521984324866306a6115c2a1979b120632fc4bdc7511cb1240e3a98e5888af5034bca422983be188422b89db13f611343c287830c1e180c4818e0d007208a422c84731c3a19b44b6c70f1c5108a66e98de7023e1e0c4bd87490ebe1d840a8814506320624114896d2a8a22562de889492f7374c0308e27295e4f3a481c3af0766275401c846112f60d4c48183b3075e0d4c85f89e30cd61d4c4fb49e3af363782481c3b5075e37d46ef8645120619acaf382ad1c9e0a4ca1586c513c5240e33689f706d2240c72c82930e06393a4bdc9d508c21e0c1d483af0f021d7c3b08535028a0c64641818912f619acbcc8de09907509c97f49d58f06374432289d51c321d7c3b0853506325e4495b939b299d27566e88645279e209c44280630ea2386c22a979b08ce1c3c7074457af3e276c22681df1a42188468e84570c1e275468d44579a2a19140378d17076a0ebc1d986610c92191c1a98d29055a349498583210526209c6419783110a14d4362845693ab10b468e8d150f0a1e0c30189d51a525e4417bc64500de1e0c3af82f70ec1275668b8d150f0a0ebc1d9874906420d4cbd989f713aa19ac6c257b39a3a116422d8d1f0cda5ec63878d2aaf5f00cc01a8d2caf5b18b4bd5c7830f021cf2bd4c7791a4d5e9e3268d24af4b1e043b596e31c09276e4ed8df90c1e5e7c6ff86612f475e6c70549db889a091c2268d191bf611846e783b5075e077c3108de313b619843318647055a380c149942b2f431b1464849db9bc6373c3c283b50f060ebc30197a1055a380c149942b13b61b1433589e2af43579c3818e0a93ab0ed41d786c105260ab43a989d4af3f113432a8246af3b12c421b4d858daa349223cc46d08f238324fdc3b3075e0d4422685890b1a091cae389fb0cc2191c2a68d852f3639626c2c7751b095e0e3a88c809b0b0ed41d782ad07660d446f18dcf1b0a37ec701832d0a7a5e0abcad79b1c525e4e70d84611a5527ee0ef83b3075e0d4422682470c42571c3c287830c1e180c12385890b1a15341d983af06a25e54bc9979d13f634a471384611c3127ee4fd8321065a3612bcecd151ba611846e8579587660ebc1a884590cd65e54bcd8de10b1216342a68e59064227ee3a889faaf370ea41d787812f33104c3d957959b9e36146fd88b51c115e4e2c4858d0a9a0ecc1d7835113ee28843ac8e091bbe0c7c6c95791af22346c2358e0caf23117423b8d1cab8f1e0cae3578d8b1216342a28762af1311a46fd57879bf61de47125783852632029cace0b0ee639625bcc4031b3d11365bc844d046e4e52bbfd40d2ed95dbebb7846508e23832bb7ce1d08be383abb6c46908ea38329cac4692ee131ee2ee828696f3113411b822d04760ed41d78dff1bae37ac70f8b79064238f49ca864d055a38e414997891bd52de66ff87830f022de463d92691c7a1dbc71d93a58c561cf263dcdeb1bae0ed41d782ad1c720a4c63d4b799bae387c322806f075e0ecc1a993950c9a38e46f58dff07520ebc2098da508062de29cac60f08ba38425bcc78105262de437087b31c7d31ee6f58dff07520ebc2098da5080631ea226c23b089a387c226823b2f061f3411b8dff045a375c6f593a51b1a4b1c03787ef256e4bfc477828d06325dbc29a93951c714e963c2806b1fee0c7c477863104125dfc71c444daf061f3411b822d0f0a0ebc1d9978d089a0d449d286392eda1e0c2c4858d1b0a5e1c6c98d890a8a01bc3b488ef0c9a363abc3d0bf1b115db60358ff726fa082c4778e031c120a34bc053a5845a0ecc1d78237089a0d44bc1978d258e0ed43c185891b025de46e9806d116211546ef85350ed21934156976d1aa2070c075444d845a5de411b97832f1a1f3422693a5041a5dbc96387cd11de083418c820b051a1d8c3c2853508aa5e52bb7c3192f064b1c11b976f1c1237ecbbac75925fd5dbebc187cd258e0ea42c1930b1c4e4bfc29a952b03554e96226822d046e5e0cbc692c71ba6115429a976f2f0e4e92bb7c3b5075216241d78583055a5db46a880eb2b2606b29d2c22d046e5dd2226d791000208b411b978d2ede230c45c8785089a01bc9d2979305265e56bc08e22af275e4c1d483af08265e5420181872f354e961da83af055a19343078e0d10de4e146b78e2503164a32226c22d046e5e4cbc8978d2ede2314420804b0f0a0ed41d7844d051a0ab4326979508064e94162444daf32374cbc983a9075e104cbca80691aa203ac201949d15f2113457a5799af260ea41d784132f2a100cbcc8a55012e2bc2bcdcc85012e2ddabccc07302c205e46b392850b120ebc2c1959326b15e5e3b98e26af2b36840378d98af2737ec0378dceaf2308dcbb9578f8ba21d9abc6c77d1bc55e0e11b823b0f025e0c6f58de30ef237c4315877311ca) (q (ReplayFast.packedGroup 6 0x18840fd8deb24b65b2a9e8c04b08b208a404e46718e1619c29e4ce1f1c22116c71553bd863e100c6124f578752160c0d54d679ace11bc22e8e1c9acf38342318e0e83fb08a41da83a903fa080c31382869a1b1dcc3b58df913f6385a478ce4f0ed63932226c76b1a4d0a3e0d98da4845323c41478229045e113468e84811c3d23c66b38229045e0a3c70f88f11c3a379c1158dfb1a1a4ef47118f5728154ef63c2864f0daa1c1c71453a5aeae36929cdc77d251b1ddc7024d679ace0a3c7064d67851e08a4115822f0c1e33763288dfb2f2e387a478c28f045208ac1178dfb1c3e23c4706860f0ca25e5a478c2291ace18ac14788f11c4208bc70f8d0d045637ec3c2878119ba129425586bd04fe34ea66ec60b007210dc43d87dd276923c6114822f051e359c3158e1f1bce1bd4275844d0f0a163c3c185830d1623c4264848f1c1a12a450b8cdd25f61c42478cd0d04520a3c6b38de7045e387c1158dfb0c1e18c447888c706b2541c0448d8902c205f49468d6ea71f37fc6fc8e051ad61bbcac44f57918e0d6404481831b41359e6b3828f045208acbc34d67851e08a41178e1e9ac337e470887791c2d3436147844d1a390a3e147844d045208bc690822b1a321e0c3c08d0d0ef21cf46934d0d845208bc226828f1a4208ac68c862b2f5132de327878509aa1b7c1548d0c8e574b84228428f845208bc115828f1bfe1cac31589f78ef638ea395c229045e08ac1478dff0f0616242c697ab1c761dbc85a8e3c851f08a4147860f0ca21cac3bc87732f5a3952374c6f50dd237ba395c229051e183c328822b2f4a3822147c46d0c6e018c114822b0e5637e44fb828f287127de01c93d08e570cd439548b18f061e049d2472b8e56385c458816102fa05c46b6928d1b0d22c62368637271e533c29a822908da22c46c3977d12071e0c328834f0ed122c629a878311624f5c70c472b845208ac39587791bf11cae114822b08da018c01c93d10e5522d63c193d68e5718dca1c8779051f1b84bd14229889a22d41478d150452374419a8dd284530a3c6e9860f00b211341478d150452373445a823900c61cac2498dd50dea21642698ddb0c9a1dc46ef472b851e22d42268d150e5600cc01a8d331ace130ca9787771bb91cae1478229116a37342268d150c1e08e43c1878123723764260877729863774ab88cb687371e143c086e10dea1bc468f95251a450a3e226828f116a0e6c3bb8d26873727ec114428f845227ec45a828f0f9a2304395846d045227dc45e8903104e0d6403097430c721e143c097690cba1b841cd876b1a8a3d5c722439b916a0a3c3e688c10e5611b431c865d0dc2018411489f7117a23dc481882706b25d0c44292ff0a6a35849be87630c9a0ddcbbd839b1a854df63c28781001e351c7abc27f2c4535863c286d505ee393a4fbc8b5045227ec6b08229116a0a3c41383590f9a2304395846d13f60184ba189030eee35149cd839b1c891cae45a872b0451278e3bb8e168e571e0c3c089f70cf71ddc71244999c3a11fc32e86f51bcd0a3e45a8481051d0c1e712876b1c4d0a3e11487830f0227dc11488b5060e22f414788c706b2278c0308229116a0c1c45e88c706b2230496388ef283218e41068319287a0a346ab849926fa361c03b8e0d25fe14d49e08085006a35b224cce150f0a5e0470c428faed201844778639041a0c64a1e828d12061974370867b0ed61cac01c841f287a0a3c03088ef0c7208340ed973f0faa0d6445c951b09324f22395c7831c3249a470a467b81da393224cc72b10be126433d95fa9ac31ddc6f849fb8f061e044fb4307916a08a418388bd8f061e043bb89f71be10c1e03088b50c7208a447788bd13f638bc37a830706020bfc7268d770c1200d44edc65d277a5cfa183c06111de50646b08639041a0c644ed8e4f1c46364cba180891a860e6c72194c711824b1c97f81251b1e01dc1834d938fa64b1c9d092fe93b7018447787830f021dac4ed430780c20e6c0568e43060e531c07b88c71aee0d64a0449fb917a22d4a0c860f287a0a3431c8061041a08a43c187810c9a27ec99797431b263d5c481876b273652bc1cd8cb71a8952be3c18781196e39129cdc62d0f0a1e0418081f31c8a351426386bc9eaf22d4114863900c20834a0c88bd0c1e19344fd943d051a4cbc6c988c1258e5dd26c9c0612e860c646b18e331a8e1bd40428089006a05846bd82ff0736003ca6388c1258e4bfc29a81251b2601dc7ab532f8c721e0c3c087d306b24b1c46392ff01da1b8432e87550c1227dc72a49fb8c1e19343c187811c4e1dac71289f7860232da45ec06111de22d4a0c860f287a0a3431c88bd1182231c1ac974313ee19344fd8d591c4e34ec9be80ad2aca36224fdc60f116a18e4a0c806111de22f446088c706b25d0c4fb864d258e083418c822925fe14d431c812d1de63b846c98d7b1ac601dc9e049f7a58e35846a180ad1c462d8409680771b1d22f603088ef0c1e18b445a8229047211343c287830f02240c45e864d1c86130435e87772ae2276e65b8e4c92071bc4a6348bd8c1e50f4146865301da1b843838701298e392a45ac229047211340ef8deb1a42375c48189f7265e109c02c860f0c62193470f8e3d116a36349cd8827117a35744ed89faa7372214770532f845208e42268d211c2200e44fb89031bae) (ReplayFast.packedGroup 6 0x22c631b8311056a042c5e887830f0237a4378899e84030c4430882b50086042c5e887830f021b8410086370cba5124461853111724afc45842018dc20c44308868b056a010c0858d5517a208a43c283b50f060ea471584a9186a269c21b848f10e221d402588d10402097c9ef8e3925f60a1c4ea90751bad0c4615a810b1aaa2f443c287830f020c4471686270d6a1b8460e8e2b0c6e267ea24853111631cf47184311856a042c6aa8bd1045222c4188899f0e5a14c461c89af13c6310c71b49e384521e143c1878103be51b43138d3f0c06197c35a499f845212ac62285311c8a278ca178e3a8623042c6aa88b1056a08a431b831109561ffc62286f50a6237c2188c2b502163554458863702022f4411483a90f020ecc39694430a621dac4388c55188a512496387330dc21bd42788c1f26fa4ac418894c71b991fee31b86ef28711cb61148e4528da351215ac229056a4d0c0858d5517a21e043fd8e311a061cb469e8c17091e267a60bc229268638c43c08c171a5a38b260bc6210f0a1e0460e86b48e5b08a49a1810b1c6218546aa8bd10f0a0ed43c183af0f02077ca368e2d1bd21cb431082a71ae235dc4da86030c96191c6ea82ad1c5e0a4c60b4d778f0a1e0c71a979b0cbe180c39889ae9ae31e044cfcc390e623102396c4210f0238ac24786370de230e44cf8c41186a1974396868f23e5340e3fd8d03056934b62588d0f989a1cc46224d0380aa08a49c1810b04524d0c718877b1bf930ce2018c33185e1a5c1634c51807e5e7260ec7091c691fee11482b52686042c6aa87850f021fec25484ab183a1884621946d0d6a1c246a44c438c422f4411487850f06077c7228ded1886180c32586471bb2311e6718e42988714ac4d74c1d895612a41149343183a310c114934328da3804bbb8e36988734dc6a287791a7d3076114934302162f443c08cbf05fe189c72293d727a2123a3fdc10b1aaa08a43fd8c4493c739342698c428ff708a40858d55134e2f4461a87850f0616242c681df0916188430186490a86154462342b5821635541148d710ff60ad462282290f0231344fd92d28ff708a425484ab1aea51b469642b5821635546b882b50f061e0439e810b1ae22f4411487850f060ea43c083b303be35e418893d70406006c02580510c06343c2478d2d26c6191c6bb42b584520ea43c083b30c4e18acb058d751af212a46228c4d0e6e3072085c8b10216278c08582b517a208a419a87fb18a230e4248804b2c461ddc31b8d7910de21c4963812d1ee63642628c52b0a5a349cb118d788ff74e6c085c2b517a208a42c4858d1c2222c471d852b187212440858d030ff615146c6853918a1340e6ff8e3b07520ecc6b9831105ca307a3fdc0730452062cb5c410b8a5618545e885890f021634b118d73049e21dc3fd97430a8a363429c810b0e66340aba1c04b04523dcab11c22927a157ee29b8ddeab130c6429a952aaae3018c01a817d010d559696387cd0f0a1e0c4d186030ca219346e88e1525621b343f75525aeae36c2a83d7571b35532e8dc800ea98f1e0ca57c65129954f5e6208c390e6e306a9e8c04b27070bfc0c89645023938166868e109b0f1e043d84cbf80aa4e0a521c29f0f6110d652186c514690ad665f876d056a32fc3a486212f561dd4770887f11722f4470b8e05086a0a9c2968d78886b00e4ba5843527ae12946c34cbf856a18845e8822903be5eaca63803927a252bc0078e550e164eeca71887b197e377aa57c7850f061924301866f0e1652bc72254c78f0616242c68e190c9242d4a61c2f71ba14f462c686212f562f443c287830b12077c9e88649216a180ca5782f71bb952be2958950a7a31a2c6c786212f560ad41148df51caa14aca57864729521b9c9e854af8cde1c3c72c54a98cbe314a9ebce450eda003a9e8cbd1045238547218e4f00721844770887f11724e141278e4d268635da96dc9690d2225126c7c22917a22a32672c6cd0d8e339229ec293181d0ad66c7862104521e141da87830b120ebc2c6804b0912595c2f1955d013a01cc96d975b056a4c1438786490a9a530c29e8df6a5b708a433a4d8f8c4208a4bd88d8f1a4e19bc324876d1a51363e31097aa9b0f1e143c0870b0d6936066c0846708c2383a6c0cd1f08b6346a5e8c459281a2f44bc84d638e1e1eca2f1c6470bc53556114858f0b06132ca3684c88fd311ac2318d1e818736940bb80c3000a1fec3f4447988f2347422f8d1a97cb4b6c68f846d1c392f46114804b17ca595c18e8bd12eda387a5e8c22917ca0c741d793d100e2162403981c700ea11745e88d869a97135455f4bd1875e0ed41558dd11aae37946cf829117a12f965f2822908b20282640c58329512f961d793d100e201cc03a80230f0a0ed43c183b303be2f946ac8dd31b12320470f86210c060aac6f3864905220d6c713832d156d2f962348be499031164bbf4be5a7a20ebc038858900e6071c03a8229076a0ecc2c682ab27ae52bc324864706b61534a61853d1bde354c6e68be51b0514f61d783b306b616240e3853d1b02363c6a5829109c2304229ec53d1aa23554a638d628a7b541c6e78ddf1bb614f419182951901541e5f28e031c9e531e29e8f1ca987160c153954ea95f0ebc2c481c71aba36349608da4a7af0ebc1da93d100e201d4155802304521e143c181df0c06)))) (q (q (ReplayFast.packedGroup 6 0x7ec1148dd91bb651b49b18d328db319540fd800b0c1e08a432686d90ff637646ef946d03fa51323fdc00b0c1e19340fd88430ff637d43b988bd1bc51fee5e887fb2e7d210e32a800b0c5a08a401a81fd28da003c6ba8773197e38023fdc00b0c1e19341148f8304be2f443e987d70f9a4b1c42092b70fde4bfc163828d06ce1d549978e0883fb002c316822900665ebc65f81fc8db3002c307864d04520c7469487731a320c04226467b890e50320fecd3f1a8e1dcc69b41fb8016238c1148f830b1e160c34584eb019a1332018c031086d069631c86f513b5042e149883a8017069403f800b09d635540858bd1045238340fd848f03fa3884a368d3b095630d20fec10b1c1a07ec00584eb034a01fc2478d5517a208a42548c3483f706940858e0d0072002c2758d5517a208a40ef86210ff6388430884a9086e21d446881fb04be07f4711896d0dc24b320fec6e527bd07ee0858e0d00161fec71084a9034a00e45e88611086e21c43e68621083e08a43c2878303be1b647cc801b0c061924325899f1c4e374c71293cf060237ea0d2c00b09d635540858bd104521e143c181df034a18847068d1d0096595c33d87fb1c4212a44b68e2303f607f4421496d8f0a1e0c3238603145e1c0c71447fb8216002c2758d5504021c24714467b8216379c00584eb1aaa1b8437982011c4106960858d1d0016042c7068e1f0ff63884254804b09d635545e882290752160c0ef8de712da34ec0d28dd31682269c6ac80710cf5210e26b8d58834b042c114800b1c1a387c3fd8e211bce12a42758d5507520ebc0d28dfb108636820d2c10b034925b6377860b297228fc4b68e2301b635623fdc10b1c1a002c2758d5517a208a4a3682010ff634ec6f386e104be00fc25592cf10ea22e43f388c3297e35644b680db2816388a4b6d7790ffd210e2098403185d19ee0568099005e043c0d5400b8cf6210c005810b17a208a47068e1f083e1844310896d054e27ec6b78e25288621c44cf8e290e1e19ba4cfc6310c8e19243258e231c4e374c33c871503b648724b6c10b1bf625b432487751c4d25b60858621001608a43c2878303be180c6f3896d13621b9c36a8e22921f01cca87467b82165dc44fd810b0cf522c63bb8e4c90e701849d7430788062a2a005c10b1c1a002c71041a5a7e2106c18340bd8ed63892005c22928da34ec01f88b11c3e379c0058e2317a2502c46188b92a361294100870d1c51002e114800b1a3a069412f946d1a7600fc4588e1f17a21e043808201094a546c43a87e7297e3564aae85050f6238a2005c22928da34ec01f88b11c3e379c5e887850016502c7118701040253642528dd32a3600c6439973e801708a4a368d3b007e2f4446188c711721f941ac8031010a097c00580bc9163379c3138bd10f0a1e0c0ef870b116234744878dd30c96180caf3894b12c61b14711490f8f0a0184b9f87d30f9a23bc9868e22916308a4a74483b80c24a92018cbd1045220ec3fd80312a39210e0858e1c8ff71e143c097088eaf392404c47298f0a1e0437e86b48d1b1e141da83af0daa03b432782aa856b193c36f41fd80e208a42c181fc84031e143c0968e83fb48bcb5c41fb99ea3364515865f0c05042e0858d5517a208a43c282011c1e07ec6b69343056a384431b976903fa34e4a368e130dde197446088c5258e21046f2868d197e0bfc2f3884304be0b0c146872909a61b7c70a4729a56250fc6e8805b04491a366cf8de507520ebc3c08df9082630ca188c06909aa50fa0fec0bb056a08a410081fb1ada4d0c02a81fd05fe358215ac201021635545e882290f0a1e040ef862106221a3470982b50d6907ee10082290752160c08081fb1c2651b40d741fb821608047078d5517a208a43c287830f02077c34583111c2218dc30386ef0cba230439489a3188230d461f8697180a1c440fd956525f638643ab8dd083f72f4411487810c5607ec9eb8e168e5308041888e110c6e2f440858e0f091e1ca42f3862b0ff63864a618e171c2204049f88779271d1fee10083111c091ca618882011c221ca46868e188eaf4b1c3e69775256d1ca610083111c22181c0858e0f0f0a1e0c0ef87290c0619443268dd129ae3852394c10b0622080470886070c6e2f4470786ef0cba23046aa842104521e0c3c089b5121e269c347921d0e521cf470b43118402042c6aa8bd104521e143c1878103be188434682b5062238643248603136a269c34889b08d1b383c3c287831346180c3238e1509a630da188c1df04522f4408582010c420ad4a7187530ea2320c6e842b59c1e1e143c1865f1c36180c3818e1509a626aa100c10b1aaa10845e882290f0a1e0c3c081df056a010c1888611040218843ab84a9186a31344d389a5086e180c43886310c8e192432f8c4b0dca1a34727874b24391d5e100862106220ad40858d5517a208a40ef97ab0f0a1e0c3c08e311ae214c46878c55135e1a44a54860284030c4415a8043021635545e882290f02080431587570c6e1254718853118aa31143489448892b4afc24a87fa8eaf38ac71d84a90a623112100c3110c220ad4021810b1aaa10845e882290f0a1e0c3c081df040222c471584a9189a269c4d2843718961a3430188710dca18c43e68e39243a4bec3268dd71c7a1d5c95b48b184020c440858d55045222c425486ef1895) (q (ReplayFast.packedGroup 6 0x2c6cf8db11b42365c6d184951b52134c519873d17a31cc46d54495808a1c0c37f8da5092a369a5a0c457127e17ec2fa85050a162d045178a2b0b4a2f4436a86c51b512d063c385050bf617b428586b51682109c34b8691139a28dc1e985a517a20ed4005828297a3142c2fd85f50daa008c214842b005230542c8904120be170427080e71e1d2d0682c8da71829115e5a084571b42117c22d8a3f1b49115e5e88b41182a11bc51f8456982b10a421585cb0b9a16425e8cb4108ba41025a0c9af084e118c8144a3f88b217d42f68a3f206e27ec8204a3f88ba28fa404c80926d528fe22c85f50bda109c81a902b13f71c3c33649f788b217d42f6866c93c7109c8b48475231e45f422c85ed1031205640a842713b63a9c2318ea893b711bc22e8eb4902b11dc40a49d591c21bda4dac3f9038526be4da89af084e172c2e68d9f247d26d6213902a936317d42ff875e935f109c81a4815884e11f423591688a6314c421d400582f2001234cc61310290cee19d90b88bc3179c2f886b8834306842f08698935701d404549a780ba11fc042496d80be25b24d2c7cd258e525410649a380c600dc977499f8c1a19724b6c03702e2021a478d23107ea52c2468c18f2b7523161e48eee917b17042e948b187861a4c2cc878e912f188c3c9934c908713148cd47fb89561c5a3b9c61118a1126624c84568e5b1cb47c3853b207d1cb629c85371f151b66309975e8c1f1dd48d044998932118c23d8fc903663d1a24cc49903663d3c2348f4489333f442348fc688af115c8218469206d115e23d846320710e6e3069080863b19f498e86b48453011421c41fb8b465cc2061c1fb0186002c3078229063a115c6fe83011c621ddc3b6839a88af1dd43be839b9c66192471540c38452002c3168f83076a0ea41cd800b018608a418e83012686183c5e8848509061cb40058483090a1b643078bd10f0212643ba877d0f621c1c71e8d210ca2115a36cc22917a2002c18e80c326860c0436c906f0a16120c242860f07520ebc3c0872d2f321262396cd6b1bfe34646fd97730ca2373c45e8ef28db316242c18653853e174a24cc77d1c7d030e114800b063a3e0c12f84990c5a32fcbb3940d090a120c47184a50986141c06187810eee1ec472b40c385b635cc71d8d211a7e14bc01a80c28933002c24c84830ca64a346ff465380161264241939b13ed1266114800b075218b47c183b50737544c63d41fd8efa38020fdc1fd0caa08a40058f830c1e18b421387850f0616242c6940d11c607ec97d86510dd2225c2a18c530aa2315a13cce230a6e393a100cde70a6e37d20fdc00b11c618b4a0681fd0caa183c1148f83076a0ebc0fd86e9055a194c44b8781189e305436688e5116107ee2c4800b0c5a1634307864d0a86238c0fe81fb04523e0c100839b04f24d0c65f939a8403002c31688e303fa07ec1148f830f061e0439e820087371624005862d0b1a150c47181fd03f608a47c187830f0214bc39e839a84f335bc6b48d7504f235ea1cdce251c8a37c472a82798d5e1bd429b8c5684031ddc7228df10d5e1bd462941fd83fa07ec0058229063a3e0c1d78d8f090e38dc13c81fd0016363c2438deb1c3e183c5e88dff0402375c32887751c79080685f8ce31c7a193471c41fd801618b411481fd040232fc1cd84990016183c3188bd11c3e35bc323864b006a379c711810b1ba512661cd8229001618b41008cbf063a0c040fe84eb0c1e18c47c1825f084e2f443c287831c4a35bc30480351bce1bd40d284991ba6231446392fb10820d6471182c3296643241468d591b120d04a46439b83fa3472100c1fd1a3a07f4005860f0402192c66e420183fa08a40058f8304be183c1008e1f1bce374c32380612ea2388a100c1fd03f6002c307863117a208a4710946d1a76379c6fd8dd3006620ec3b982931c4e193471141fd8402002c30781fd0ca21e1421387830c5a4bec32586d90e5a0e6c72787731c050e6e39686e909d6002c5e8822909a60e6ca6e8c4f26865ebcab187108e5b07ec1148e371c7251b49b18d3e8db308a4005862d197e0c7418082010f0a109c3c181fd25f6183c32586d903f608a471b8e391ae63694a3681771f3e34fa36cc2010016183c0fe86510f0a109c3c1862d25f623c41cdc06303f64d8c83c86090e5908063c2800b084e1e0c31681fd25f6183c32581fb04523e0c6918d211a4a1ba42698b210d5e238a0fec00b0c1e18b40fe82011a2e0e6c3768d210c8e3492100c1fd0dc207ec005860f17a208a410086f50dda1b6471c8e431086376a36cc00b0c1e18c45e882290c8e38dc6eb946d1a7e00cc979883a8403018c0fe86e103f6002c307822917a237b46e6946d040234d425280330db237ac37480850fa61f34b9a80ec8db3373437087810c8e37bc2698df7278617143d841fd83f6002c3078bd104521b6446881fd1bda37aca3686471a6a4d8c6f741fd97a2002c30786d911a207ec11487fb0c8e193471b8dd71c7a51b40fe92448ff71fec0fd800b0c1e08a45e88ce31c8638e4421d46d0c92210c7278033248923461da83af1a2e34546908647055a349426982931916197c64b46d997a21b644688d171a2a338c69248d18caa002c307865303f608a45e880630ff622f40428033108651b46238dec917b1f4cba38d92908734d46718d428ff7) (ReplayFast.packedGroup 6 0x58f2178c01b12c6252c362801b0bf6109c24585f50daa168c3c084eb0922002c1608023085210ac01485ff0b2230542d685bf0b8247348d880e70c6e3d8449c91b119864ad4132868b1fc654d417845ff982a417a00dc2c7084e142c245400b8036500c00d80a30582109c3d685ff0b420a7c989848b0015210e4218a2f0d2e2732421c6910d26270a005ca270652002a2ffc7ad003617fc40b8413075e305240bc3a9182917fe2fd85ed0d6a0b042ff8427091628945138a170d22287439e8731229e448c37a91c4805b141449f401b86ba00b4011801b084e0b1c248884301320e041bd881711a216fcb874817aeaa205c4ab8919126624b4490c2cb2cb1210e0c78817108325442a88956902f10ac28ac5bf0a890b1e49f82c19476145422c85f50bda0b0460e8a3e85830b1c22e842708d20b0451d8e11182a305a40ac6e10cd9202e888907f04de3b8a289c3c720e1125626286b8858f125416384590bda17d4339823504760b0433687050e161c3c370880b0a26109c852974d2e6e46c4870826914560a4ca5b480b85820b1c22c85f50bda109c336870f22e90b1e28982c1084e0b1c706880b0ad6284460a917490170b1c213801b08b2008c24a809b013a45ac1c3877d14690b1e24a84590046006c04d8475058e42a423a8513092a11642f6801b2eb6202c1028939221e439400d8023013a0f149308839004600a40728f470522249a405c475221e439400d802308b2125404e8515078e498422b8f470522249c2afc3f125b114562898938858f144c49c8475135e450c40a90e500360b0488780450c3200a4163851504be09a442180ce8a2b006c022861908ea387c0149521103621e40518c150a2a2724067855f094a10ea28ac5f50046498c4059286858f125422c801b221e008c04e81e70582144c774826720e6205c3f3884112420b1c14283c70dc20a04930851525121294a5f8f46935f11d424a84590046006c0c88f7f0a5a027428983871419205610381e7092a1164011801b06ba090404e42c1858228cc22e847508de463a160c495084e27dc22e846f102a08ec11e89af2e72186402282c126d607bc8ca82db2b590b0622c84950a2627dc22e846f102a08ec4d7910d084e08d487185f50bda205c420866d22fa278c3708709232646441498269058127de22c85f50bda19cc21389f722d2144c24a8459047a440481489fb0b8e45bc49c895d0dda500c4b14a3fa80619b24fdc5ed1272206405149f7884e45f422c85f50bda19cc213846313ee1c248bc870322f61b8424a91030a2608ec11a89af21ba09a496f45139866118c28989fb1466109c22c8495185e5ce48818403147d27ee61984690a262d0421389fb1c2230d24fdc45913f62d02619c4270a262d047068c33186b305451dc56b0aca28ea619c4270a26116424a8a33220230bc89a8403205130be2fa85ed185d144e22e847508de125422c8023003602746198513231e08f48a04513803611640118495013611d422e8b410a2628d470f8191182a3dfc296856b1475144e00d802308b2125404e823d0e1e37ec2894c339682117423a846f186a11646198403221e379c3878512986b28fc81c4c33a06e100c8864c2f847a19ca60ec495047a30725a0cb41183b116424a8023003602725a0c495168208f460bc42718392d062138b41182e100cba64c1d983a11742349182983b109c8ba84752345305e820842708ba40d25a0c4272e7528de2e09492946b109c51a845d08d244e251ac427228611d489a4a33884e28cc8b5847b22d128ce234846322ed27ee2fa85ed13f528ae1349520944317042c84a1b87f2520228ac5fb0bda1ad43c08515182a4c0a289cc150a2526be213944a902b11642fa85ed0ce5125621384950eae11642fa85ed0cda109c24a88150eae1c3cba4475788d6120423b916a892b205424a87570e1e109c4d78a0588ba11a475544958bda17d422c8a0508ba1252502c5ed0bea11642138ea708d219b475549af9d4e228623a8eb68eaf109cba4449588ea19b475b44358e624152005c5a51682002c21a85fb0bea174498986d50b7e26c43ab849520ba134c51b86ed20311d5e2fd85f50daa40f43ab84d708ae3c123abca370dda404224ac4950a6e28d224ac4d509a6115c78444358bf617d481b85d10daa16fc82389b1209214dc21a44578046562a005cb410bae002c5a084570852109c21587af092a22842d285910b7e28844d8875120664124515903e892b2d0400584950bda006c213848d091619ac3ab820293171684a4f47578046006c3ab44958f5e1b8422b85c5084e1254450848b0e121c0c823902f20a63fec02295009143115c214842b140a16949a283e10b22262c2d685bf241a28844d8890b0ea247ecb35903e892b115c21389af206e40a47f9849509ae2284ab690390ee24d1484a898a914318643708709202240ec13484a92bee19e445044958dc2171450d9615092926be2148427085628cc4d784d30b4a16442df89b1146a1d448194a3388ae10a42158a2b000e28cc50d85a5268a13842c8898b0b7e425429b8a2094671864011842709161c24809904529723b644a584e11e0e4d149564a2b8852109c2698a1b092a1a2c25496fb145512562148427085616942c885bf091626c451a87090ea2003a005cb4108ae1e1c2f685ff084e))) (q (ReplayFast.packedGroup 6 0x5e846454661801616342c485430f0a1e0c38786610cce1fa43018a1f143227643668278905316342c4854301860ed41d483af0cea1c0c384870f055a0a0c4bd88291baa377c6ed846309a614dc670497b8b1a16242a182011bd237bc23184d319c120a641488bb0526303c608844b182522ee0618dc504d2390a414cc09180a112c605441584d6030c1da83a9075e36f46e98e270c8610540618dbd0f0a0ed41d485890b061e0411e8d1d1bce00dc030876f1c42184c13492c510261f3410588ef051a388c38188ba8edf186c38487b10d6e1ad414084c50ba114f6381930c882b19d46f387030e120ab471182831c420a4c1348c0084d716242c6841480531dbc71f826b0b1216340148415ab8e4c5c29e40298b1216342a18e59105200a43b78e3f1c5209ac4bd8d951cb20ebc1d9846b082a34ac6f0835b047a0cb4614497b80521dbc71f8e2904d6429c6f08753256e208494a846b188634aa414c76f1c7e14d44bd853d8f0619243af4029905214d40148de1116a25ea014c76f1c7e20a429e8e510c8e14d43c180288a7b305c3608207076a0ebc6fb82ad0a79305e00586c1040e1dbc71f8e290f0a0ed43c183af1bee0ab4149942b13b21b14ae68c9090531dbc71f8e2904d630cc60b8e510c7a310444388291872378403788ef1bed30e62c4858d1871310697f84551bc201b48538d94982f002c619876f1c7e38a413580c31b961e143c185890f0216343238c17134231049b786031cae181430f8e1b186a21fc97f8de11873429ca63854c986b011445c929504521cdc0f74c178186305c6e54c338ede38fc714826b0186372c61d8c17846608f46f08d2b25fe00dc6c2476f8ede09aca638de11c52305c72884690186372c3068c32982f38a43c185890b1a305c6f090b50edd305e3b78469182d30cea698df692071d4c632476f8ee23962135c26b1c16240cae38e590ede30cc72b49039c161e0471f8779272a584c72b426b9c52002c61a81e104d6382c0618dcb0f0a0ed43c183a90766240c71f864b0c06187430f861b2e0a395cbc98e4b1bee0a0c171826918c1240e70580c31b9609ac695803708da183461c8d9512da1f5494a890303dd30e661a834f272930d618c8e0b0186372c1358d2b1bc238a495b882706b25302619c7830f02187439e49038186372c3c082db05c61d0472b426b84d637843c185890b1a240c85a8542920738a420a8c331c16240c61a4c338b120ebca924415801607843c2878308d2117471f8e1b0c96187c301426b9c1637dc6198821252a081c1d483af082a0ed47148c3904d639441568293188632142018db09887030c6e5846308d2117471a8e3f1c364d3ca648d4903da392a61cce0b186b1dd472c426b8c9a0bdc326846308d2117471a8e3f04d6386a619c7851c5201bc3f788ef26160a3472897811cb130be0248073183b062c04d4c178c9a0bda60acc7125d232ca07dc0fb24862d4e1d181aa9683099ca7a4a3f94762d5c1b68b5294770dbc1b88c18946b558cb49879c9467002c31394cc945f500400192e4944f005c9b24a25822e5052510d0ad23fa4aa250ec3f7027a0de49924a1787720dac2034a118b0616242ea4a0d8b8216942ea49c381a2270a4d8c3ef136127ee2d7936893ef3cc486a912c93c70fc493a49d593923cba4e6d1dd21e60a4c89749c9a1a60a6489549c3a00e3c024d8c375264926be0c7854893170deca3749698c2252e24b1c0c3000e09a46f44939876a24e24aec37d28050bc617886b492334994417400b9232002c4ae495786fa498a4a9c3ab24b52546305804520ed252e1e18945ad8a483249fc3df2e5924e60618282926711e4bb5492d91ea1e22493c0c3076a0ea414149198ac22542489c3bd2911210eb6492032959172627785c890831aac95a441786ea105a40bc753001d1e6e06189528ce708ec33945ff8b560f5c95a879b0d5a551a2fdc24d01b251c225bc4f1096d17d63d586ad292d17b6356952688af48cca56442987c210a2215c3d7035d10a61dc96732cbd109e1de9412858f0f0492592068583170cb74402d877a56aa014c75f12f5008e47a92068017169400582c70a1617442df88408017115c3c08427182a252c1608427005a258c014802308ae17fc07384eb0b461e0400586550bf617d4214842b0b221b542df86c50bda24e4b1e92b512121a2c4ea45ed92ae258c36285ff1232002c2fd85ed0f9207ec35c94112442249c06c8f490a6e3d7a2ffc5a30f0210a42158a20884f0b0421385ff091a24fa2ffc2c1127e17ec2fa84570daa17fc4c585a3085200a43598817001608d4011934501ce0abc21587810b2216fc04b85d70f5a24e448989571232537c0e48caa902f002c2fa85ed0cdd17fe2fd85f508ae1b542d18781001617b42148427085619b4337848d047a08d42c885bf1362258c4a582c10bfe205c3629193237e42fc87445ff8bfe205e27889448bff1b148a8445792c625a44a585fb0bea1b5422b85ff0bda1ad42d286c5125a172c40b8843247d24b696d91d49087030c1da86c51c860a0c42145ff88ae17d400585ed0a0a19b222bc5fb0bea1b542f6934508ae17fc35a894b0d8a4b6c8dd91a509aa3d622ffc5fb0bda262c178c5790d6d006e2df854280170b1c00d800b084e122c17889630a0a24e44a2896912960ef4a4488f323f2) (q (ReplayFast.packedGroup 6 0x370c6898dbd08fe31cc3039081180a1c444608243258e0c443308d4e8d97030c3658be50c1a301412187151186230494a92c7115a000401b8d1f1a3a41e4a1f8cb71a491c5638a8e2d1c3a1bc4397c637133d1c5637a839b133e1d3ca638e268d9738ac71b8d211c3e184c23389a28d3f1a3410087850f02189491d86b70d7a1bfc34f8e2b1a4234fc70f93631c711a7e00586cb0dc2030c3c18be5137a3014635869f048618c410a899f18ba230c3669295286e350a365c0c30e291a3610080c30f0a1e04346862524761adc37086ff0d961c560038d131b7a34c49b18dc48d97099c69f8d0b263634ea346c0c30bca18cc3468dc31c6e3884347c6f526351a3600586330b8e014c06182690de637046de847f0c0e420431b806323722304463907910b200d41ac88bb09aa35940448d4f015a19841218db3134226944298d7e8cc31e1432782a90dbd18ce0618d1304d2348a2f2c9631c59171e06185c70ede370a2e3c26904ce3502100c0c3076a0ea4140923b1271040e04580c3020637047158e110c32080412f85c71a4211cc4d18e1e8b8f0ed41d480c30502097c6e08619008a19846eb92c51026387c963845b26aa41d46ae42018116040c7088e2b08de022c0818e110186370430c804504021e143c187810b8e1af4252936d10f61f140f782db0e7e38ec29582db0f061e043a28ced0e6638ea2e3c08b0186370430c80450f02188c71d938510f61f1463881ee8207080408187830f021ddc3478e308207080401480c3076a163c1d485830f021bd42f284710206171c37f8a230c66132ca7046338c661a34353c00b008e0ecc2c680ad26a2026a319c0710d19171e23886330b12160c6d485d10b8e2c22319c63301861a9c3bb8dc68d4f1e0c3c0868f8c461cf2319c63308e2182c37a87850b120ebc3c087fb12a2267c25288c311824a54a90825f0d7a188c3478f152a6636ac022929503de22e411481d9083e1e0461a872f19ce1b2c90e468f8c16011494a81ef117208a439a8d44820700a410085e508e21bd406183b50b1e0ea42c187810206132c14086bb0dfe18d401c868f0c6653743ff8d3a8d1f030c6e287fb1a8518d63478d24820700a404582010bca11c437a87850c6a040c34792d11a491a3e0618d13008a182c3c287810c66502c4a888c3094a22e494a82292a4207bc12f86bd0c461cd46934103805208042f284710dea030c2c785890b06163401c81030d1e1bfc6e294dd28a51a3e2388b0a820700a4045863508e21bd4585800b0dea4c6c01c81e108e2182c37f8e232816230c46388b9252a0d6411481ef134e0224042810300be35646c48d6f015a013c42946358dea030c12186351b66345498d8dd28c6b11c430586f501860ed41d78c3f0dfe0ab460782931b8a349402281a48bcb1bd40618dbb0c1a17941338d390c6a37443478d1b08fe00dc0d2468f9ba2030c6dd860d0752160c023976f2eba355c038809b032206aa31ac0c31b7617941338d390c6a198468d4635818636ec37a86348bcb030c6dd86f50bca346c31ad31b1c1917961da83a9018617941408dbb0c1a1bd431a8e150cc23744a6b8e0c8cc3011cbb14635876a0ea40618281008e1bfc07697630c6918ee04d96bf266518d66e880c31b7618341468e0d2ede5d822f2c6f50bca346cbb783b5075e31cc60286ff046238546e882ad052631722f2c0c31b7611fc01b8c73115a1bfc94a8e15118618cc4cf42018116030c1da858f0752160c3c08283099208047078dbb1c22384c37a81d90c2609a43308c7518d226fc602868f095a34e431d82431a36531c01b8e19115a18d43a585e48c7708c431d4661aede384231dd3711ba25d746ab4201811608042c1858f0992030c1da83a90506198431d86350c725dbc35384a918d209a46e494c71b651a9e71994c71ba9198606183b507520a0c0458dc11c5609a4254846f18d118ee2c1858f09925dbc061853d000e12a4580453d8de2184402282690d4d080606187811c5a370c71b86f5008a186423882010a7a50e446192952a5207ba29ec6350c72003ca638dd88403002c71b80c30f0a1e0c3178e45040218c431c860303c23762100c0c31b8618640229439118622e494a82290e6a07ba045c00b0052030c3c283b50f060ea42c483af040207843258233214e531c301867529ce4dbc302861f0e061c3c141853d0cc2022cbab8da70186365c1348c04811701e42c1858f099218ec0458d811c1918ee00585830b1e13243c1878503c2180c30294c70f8238b47188e330e2a38bc061800703b2107c33c863b243a204c51547c188b611cc03c8d1d01170ea42c1808b26e206ba3b7c26d1a6119860618de91b6e37bc6f68de51be237d40ec80450cf212a420f863b0e2a217c43c95f70a6211cc6b489ab1a2d14f600582010c9608cc01486750e060ebc38790a70b12071c3c1878503c2180c30f83b5075e0ac42c48d672a662f546078a21186d1056134937e84d70a4c31f806124e25d02100c0290f0a14f4014826b082a20a411e87810b0616241d483b50f0a030c3b789d9075e0ab42c6854306ba19843d987e912f61f041c083870401276606183b507520a0c2c685890a8637bc6928279117611ac637497b92f61b343628c9c92f732543638cfe84030804225897b052657ea4bdcb7d18fe59fc63c47e999ca) (ReplayFast.packedGroup 6 0x186c38486b6817b022c0148f57020602f406180f1048237046ff8deb075216241d787811b4a104c20181c703165d5c14780f304be09a471b923b1c2211bc2268e2a81e736946f5840305ba08040798e1085bb160c9178c5e851f37ac0618dc1076a0ea469f828104ce2a8a0e3c04900ea026a081c0c31b8237fc05e80f1048201d41708d730206384407980490b120ebc6d28c1d2ead03c605e80c31b8237fc2c483af01e23844079828f18360b840e38d72851f03c470880f3017a030c1d48589075e0ecc18681c7a7c24e92078c0c31bfe0ea41d981032e4203c2081c0c31b820b8c1708e3b278e35ca079c45d1c3d02f60618dc11bfe0ea41d98249017a0c3c71d82e3183624cc078cdeb018637041008c0304d2099c17b40bd818609246ff8deb07520ebc05e8da50826100c61640bd8d9624ca045c08b020602f470f80f11a4216241d7858d1bd6071c038828f02c2063c0c896bf1b1a15146d28d73065203cc22e8e1105ba3e3c6eb837f11da1d8c71e428f80e2030c6e080a12b92026c1188d3f002a01346eb82671c2219140378b4a838f357470f80f11a4216241d7858d038e063cb5f8d8d0a8a53c46d241c79bd635740788d21018637041da83a9075e02841188dd705560a440e380732b9234fc14094e4838f35742c483af1b1a071c1478a6a81e303c4a638e3d1c3e030c6e0803728990bde69f923b1c6d03c603f80c30486387c2358a8c817b022c06180bd01e201fc121848115190a66030974081e300a4081829901e20bdc05e877108d21e0c2c4858d1a3a389c23c9269262e4ec223cc4791b42374c1da8589075e16341568e230526300426787630ade2d940c78544899f16241d7834506f60dfc0e18c5b16ca07245ee4479818636f43c0826904ce388469d844d8e1a58c217bc2012ed903c614c80bd020600a406183b5075216241d780f1089a133c17b8db31b325d5c039818f2b920a0423c8d32899f030c1da83a90b120ebc6de8da12eae01cc0c795c9050234ec23cc2671549113668a8d1d05ef1d443a98c8281e3030c0788d151a2634a468e860d05ee534cbd340f1818603c423c844d0c1a182c3038dbb2992370a23cc0c30f0616241d78db31b325d5c039818f068a57249348d332862376a226c0c30b1e16242c1858d089a514c17b94d30c9a3712226c7830b120ebc2268da12eae01cc0c783452b9249a469d94311c4511362c483af05ee534c2fb864d1b525d5ca998073031e1a9c04d8d43002a5ac483940f181861e141da858f075216241d785830f02377c6e48e271b5e01bc306975711ee01cc0c78e4f2b92026c383926d05020134267850e817b0a6408194c70b8e02f4694844d298e34a40618d130b120ebc68897572a660d040788d250dd650c468584790c6a48ec68d447981860ed41d482830c66240a05ec1030b8e531c05e83af08f20ca4374871529022c1a38ad4c708f21ba42c4858d0a8606145d546e988f20ea42c183af0b125d5c1a0807b0a6a4f040d54479a98e1ba205ec46d08f2389c36580bc889b11e4365844c8b8f531c2c483af05ba171cbb697570dd31dc46d745c78462198214cc08b0532171c6e64661831e028216ec23100ea3e3a14cc0c3040e1984121863b0cc2345c01b80610c72342414c835d0b120ebc6cd8481030a5d5c0438b590ee2047c0c682dd1ad1198633084691bcd198633083a90b120ebc2c18d9b2a6601c4ae481ac8cc316241d7818f2a0d18ee0618db68533030c31d41038186040c3a282990c7718346db4299853200a4081863b0116198438a87451b9a1ba4463835900c2030cba08db68dd318e4bc5865c85330a640818d1685331d1438a80290116040c31d86610e96030c6e68de91b6e37bc6a986e90c1a0a6403393ae8e970ebc2c4950700e2063c04d8dcd1bd237bc02680471bca541469a47458116040c6f547158116040c6f5810308f637a2365c7830f025baa330cdeb1bd211ec6f580c31b6e373431c8de90f06379c33092b719061f3429a88c12762267c6fa86ef0ed637b41798df08cc31e0c18c92690ea637d231dc103011637ac2e3c771298e37d2256d6df10cd11febb793c88207040c23f923b190111fe081847f009a1d142e397630959171e0268589075e5afc04d44ad8d96022c081847f0cc208041da83af065212b414682ad05561b0406885c70bca09a471b8e211bb2183437a97608b8f43145f044ad8116040c23f86610e8a1b2c0268201095a1d2c38a85c705223b7462e82691c41171e6eb8dd30dea01a426a8858895b0ca42c785830c7613342e38c691b4e368c2568d2e8e970ca46ae8d511ab6357c6ac860d0dea09a403793af17c2288463547458d9611fc1da8589075e01d403980712eae071c155922b1a991c567158e2d1baa1834378975c8d97022c081847f0cc208041da83af0d9601d4038871505561d141488a9d0bca09a46a58e208e8b1d146ae46cb8052040c365847e8e8b356c2328d588e2b1a346eb46cb809a1a7c04d85890b060e1cbc7469f809a0272346c47b1ba918ee2c483af0c75198602682010b1a163c06185890b063704a2980c3000e11946e186072102230496383111a9e01c433085c7015a5d8c5b08db28cc301c40618dc3000e163c2c189bd0d4e133469884ad18d111fe0818201011600a4061868d0d3e1b2c00390c11b82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5544b58361109e1d4c19788472b4d0cbe8fc884d05fa0cbc2bb8c16909f0fcc1f7898706c20b2c1ec85f70c021d843a98df320323ed417e816323b51f7e1c385f70bde07840ef89b881cb17941f7892f0c0217941f785f70ec2067c2de89c107e2008401383f301ca0f641fe81e1125224743a9836305961f7c482884f05de1e9c198832f0d8204a4b8189d4938317941f8892293735174b5a49938d9a0364a42429d8d8227dc14a82931e4d09c613889b90e6a2712138c727188e17941d19713188e18042f283ef0bee1d84345872719920fcc1f783f10e4e07ec4c983d90bfa17dc3d5840f262a16bc14e89ff13ce261c4e982b926d20efc0cf824d04e2241214ec5af03be1d4c49d890924220a741b18e0713810a760f089d113de093415c89c9053927063a983bf06c64c8c87e82612135264e4c989fd13be26b44f649bb8e6627aa4d6c3bf033e16f44a8c24d264517962f7860117c21e041d489ad0e7e26ec2f284190f621b84623802908b21e042fe81e103be371c6ee8df104ce09a46a28e452dee03c425284c71c76385c31c89508bcb2f841d48419137626b42f7860117c21e0439f85fd0f5e00a435b8459138e28b44e0829f148e179437989cb988e37c24e3c5ef0c021e0439f8c471c8927062f786010f021cfc0ef86931896371c1348df0937726b42f7860117c21e0439f85fd139e302c6f880291cae11644dd87af0d6e272c72286910de6270414f8e30937726b42f7860117c21e0439f8c0b132e273c72b80291372271c3d885990b5e19ac93f968111e60dec8fc8e69137526b68fb89ac98af1d4c50049ad935a2f82629c3812d0126b61d487812ba20e0c4d64a31945a273c4e58691138126b64d6856912e128b65168a470d2a28c2516c6970d2628b2628d13104d2432a627c1e303ca0f1c1db4c4b93de1ccc5234c4792ca1ccc4944c4582f606140c38e62988705ec0c2816f1cb923ae85691ed11d531061d481aa987f1704010802728d2070c1fc80e898730f4c0674c378b42323261ac5fd0bde15e41e986b52e1530ce0f081e5284930b61ed83dd13a530a61f08c27a40e48cc50b4c1d833e16ec24b938a983726541fc89e4982f0a4c3d34c138a0a175a608c2691dad300e3c08c02981f14149a24c0b93721ccc4e74395ab1a0e52604c1e103c65a0437e82ac980b09bc1368fec98070f5c92b4c0187460d425f2c3ef17c30f2492b493387ea094415883d3076e0b4c16a8933018a03240174bdd89e233ca5eac75315d52eae3ba876d22b92de6bac8aa715621a445594b598eae276c5a5ca051d4d2c1e158962701c524e606183b512720a0437f868c953b0fcca0e4a4382560d8c3aa83e5244d28cea7d81b48d671accaaa4a238b3a1fda50fc3f9268d087e10f82ae943303dc0d549d98d2e25ca4dfc3f911ed26f61dc9724934f0dc4a5649a3856e23aa4d0c61d11c925ee1e485a509b225ec0d5479f81925a9c0d344d189a2134c3fb89050f3d25eebaa88592a6125ce1de93d30811258e359955292670944155925514660a02481c3f10d1923de2e093470016070a476c5bf2925231e1b883bd1087072442148bbae464aa2439c03700c2542c106432386460c7c869485f9f6a0c847d34095812a023c017403f807e10e227cc46509f24b9ca1f43a180f20e82018c03908e600c2060c26d01812166056804f0015214e23b93b49053168c2e083d703561364a539347038602b400547c58c9a233433e841c8453186429682288997506497b80d2887f10fc06584ca8f830ef482b9233005919c630d86708edf1c3c33a462980a6558c22486290f3919fe33f80b109451dae37f8a428ecf119c044400b8016214a3a7c00b2e191d2e005957e8e8b002cb7f473b8016563a0a6c00b02991c5600593e48dd3002cb0446cb801655ea353c00b2af9038e00580e283ab002c0ea46a180165612346c00b19d518d600594cc8c67002c9e5460380161a822e3c00b29fd14f600594a4899f002c39d447980164c42226c00b25f51076005841c8887002c301402f801600ba17bc42121cd0b9631c8061006e0b9410682f706d2021a17bc60d1ece1f52172c0610c1a00dc4108827252a0d640f7836f010d0b7602a8f9283fb54347b540bd886e3bd421c408b809a110a014c029017a022c3c185890b1a42d4bb940f381ee062c0248972805302f40798029090211a468e4029817a022c06180f30f0200a41d483af07665dcc9cd82dd03fa5e6216ed3c7061a4d2a0fec6e10efa5dcc0618db91bc634646e78df90c1a21cc31c80612a4614f41468e032a2e07f2081c04f26f503ce04580c3017a1954120802905ca040c17b93e100e60ebc1d4841301e61df416e40f381860ecc1d4830d01e6306216ecde308f611d416e8f8f1bf90bde1d783a90826030c32a824107660d44544978905ee1134346831f08f6362a226c0c3076a0ea41d787070e1a0ab414196ca85ef373418f8d8282070ebc04580c3017a195412085890766040c9f083512eae309c6be8d99063e3672081c08b01860ea41d9830d183603ce08180f285cb022cbcd802882071e043a040bd820602f216ecb791bf1040e014808b02050a3e30f8201809a111a0e3c36518f9040e1d783a9082616242c187810f661d9c38785d081e7030c0798db91b8e0b946b240f3a5aa0b8c1738d6a81e3) (ReplayFast.packedGroup 6 0xa7614e828d0bfa17dc0f08021004e03a436f8572853b0a7419e83ff07a65c2c1ca870d268a1ed21ffc97d12690cf60ea829d138a07840ef83d30b4a5c2c0d58709126a245448d81c92d02090c0c88910853b0f1cb8581d50d5a1abc345828d03c20ffc4b28941125e167c3c7833d2d1a24542b9829d0dfa4834482891b11ea314c62387888f1f1ebc4ac927d12990ffe1f7841306f6246a0eac321186900b648e802d03aa0f1cb8583ff0d5a0c822b9c29d1ec20a4487843ff878e5c2c0f181df050203342b989230f1e0fbc2fe85ef07fe1ad23c7c5fd0bde1ad434581e112ea27944e889dd13a60f042cf878f11e648048fc8979201a0cf44c196752c6925e63d7893b13bd25d60f083ff07e65a344ba86ff138625e22b9c5fd0bde0f1cb8581e303be0a0406686b503c2215c2b983ff07e65744b46840f12eb40341488f0e8ae7274c2fb8601137225d43b094f70ea6260c1f98daf17c1075648e81d5005a247449a857307460f644c6868b0d5a1abc4b28941077a167c3c788ff0f9e101c1ae836d2ba224a22b9c68b131a1abc2b983d307fd15ce0f281e30bda27742b983d3076d2636491897d8576257a2f6c7812d2d15ce01483e112ca246c1de859f0cd61e3cb4088ff06ba55621ffd25703c236646d882930dfe26620eac3d32e1500b648e85fd0bee07840f1802103be00b44f189d5078e157c49382810daa4ab437f833c805b24d448e83ff005a0dc4488402d8bfa17dc2f781e103c618040f281df0bda0f4cb858281019a1ad401682ad03aa1bfc6d8402d8bda0f4cb8581e303be0a04066868b07ea0fe40168573077a25f4a7b8a00805b25ac4ca898d130e00b42cf958310cd17b60ef83d50bda0c821ffc91d03c6077c1e9970b050203341ff83bd077226a44f089b313e226ee1c295d0935317f42f789a887ff078c0ef83d305020334b8585fd0bde0ffc4d4c3210d690ffe0f181df07a60a04066970b13c20ffc0d894ab07ea15cc1ae95d1133515ce0f0898087ff1a2c1ff83e11352101c2b985b910ce23d4b528a3893530a340f081e307c2101c432886723f223d43d286c1055a0fe460d898d131f167cb5243ff8d160a341ae83ff131e27ac48288f5137626cc60d8c08931f16e44c783f9181226a24f5c35d03c2078c3d28bf70d821d241568c3307f20d9c4c349bb83ca077c3c596a50e4e167c18789ba93032604a5642978ea60a5a4e6c03d257a4b12400c5ab0f3a17bc300880092f33c241498efe928f0ddc1c289f329ee25e2400d43b0e850c864af87810bfa17dc3008c0306422f941f8892f12461b5c36384f712b21eb43b08fdc89ef15844a6432192be078449a89ed122a27344ac89c513d6248c19082710af2250427b8597100258b488f4321980627ac491895f126a27344f689c507ae0c8448e83bb23e2251a190c3f5125e24544ac85b112be0f640f0857912825c2c80184f70d160c824f5c95f126a27ac4e6c93512be27b448a8cc30202300c1ec85bd13de244472489cd1252253439a89f912460fd4497875313ce49dc3d149f9926a257c2fe85f7051a0aec36386d7225127be0e4837129ee24bc1fa89230db70aec36d920e93db24d4601895f0bfa17dc30083f907ee248c49786d705761b1c3b08753225527ae24d80bb12b227ac34587b7256927ae4fd8905106e16bc93c9535123a13dc2bc894093cf0d7c16596a8872b1ab4b854321a3121b0415780d1072a0c8484a49e187aa17b24eac3f1189d0cbe39a832e939f063461f49cd8bde18047248742939327cc1f189d6938f1c0415749c5922a27064ac81cd126926e61c195d0936f27d4432499d83c2006401081df0a16026c382824293370db41b389e69333078c0f28da9076d265e2e0801903c600ac01388bd26261ecc3838991960e559a4c0c865240247e442f44578b3207341de836d08ae49fa4bfcc0518223b524bbc911039e25624b8c2cb2ced1556133855492a31664ad4485faa0658b4906484f84c24332426c5bf0a8d205e47a8c768f831f044c847df93f2493450045e5891a08f424545778bee17bc0f080190042077c04d842b8cda090a191c5ab085509c649a891d057a257a072c6010bca0fbc2fb87610aee03941f883f307b20784010802b04e20e041c18155064625fc2de899912e21d4c0908fab05220a4ca41432392fe25c43a981211f6909c630085e507de17dc3b0857701ca0fcc1d181e103ca077c187830d0fbe09c4b788817109a0c8c42f8fae86470cb419190ce909b43f41918fb4902f0084015818b02a909c62fb85ef21f6028c33787ab04e11f7e0ef85e5074603940f2830f0bde180439e85e507e251744af8923057224722bbc0e50bca0fbc1d181e503be26741c0830f04e21f7c4fc856912ed09c62f786010e7903962f283ef04e2267407285e504e20fc41f9899912fe265c4cd819f0b7a0f0c4a842718bca0fbc49780e50f0e09c42f283f107de17dc2f786010ec21cfc2bb89d106c61d4c8b2840f23c515de2f7860101ca1e1c2bb873f04e2179430083ef0bee1d840f0875323c6273420787032d0115de072878704e217941f883ef0bfa17dc2f786010dae1d8439f85fd0bde1e1c35b8577136e278434988168aef0784197c7531399039613885e507e20fbc1f983d9004200ac0728981132a26144c38983049a0b2c1df897f0fbe)) (q (ReplayFast.packedGroup 6 0x235ca3686cf001d02ce0408e7b0c5a000c827900b2832208441387e5110a40fc1739049090a532483785dd001e129476d80a70181020631680590006413c7b6808102fa05948128f8b0166402ca0c882706b25cfc22c844681670d04115807b04424f6481f828d0c62193c2368a2f09c24172040d03f0102116406987d3258e132c80591b9212e0b9c007905d29aa4122040c0d30fa64b1c837903f23720b9c00784c12091000e81f901901663c347b6800320924d3c2418edb007606ec80581bd25d641bc73d80811ffd06f60dd900b269e3b6c05384830c3e1294260800f01821f8c3f588d510361b3c82e85e3045e07b47ff41bba69e3b6c2418645007a3ffca89906f001e12941368822800702cc78680692032187c7b684d50006191c0dd81bd03d2402c01e86731ffd07a630f81e8837b3db40598f0d00d213540dd8e7b006a119c44c900b1cf6129c7b641bb88b2121c73d8035113205fc80580830faa1f4c94a92c708a611442ed872d00f6429c4bb90251ff23ffa001d01901663c347b6905d0376116424384ff1cf6000c0bf9096837702cc78684d50376187c0de81e9846a42f20decf0d09aa39ec2338b0283773c3480c905d052a0abc55f415f88ce42da059cf6d016601dc03880791f1639ec81f900b006a53b2059d03f203207a47ff867b1cf625dc8058f6d02fe00d403094ed054611ac7c58535010e1f4c3e6890f20ba018404387d30f9a4adc18c87ef051a057c0de81bb275201640598239033a1fd2059c7cd0fde0a347cc9657079a2d84ac980b283d33db4105900b20320a3c824934f09063b6c81f80811cf608d402690928103099c020817f00c611ac5a88081015641843ea800f252a1c2c0f494db20490a3e7b6820b20160a3c2538e7b046a1a7a253c07f08fa05fc5468a5704660672147cf6d2032010422c84871cf640fc0bf80630ece537434c87d520ba003c94a80db05521bf411991e7204a293c53182b903d109aeab1800e841700f480c41278ef2418201ed03f007a049c2358e7a824f00f4093845d2065049e01e8459051e049a01ec12703ce082c73d803d20921224135903329924d3c007828512fe2a92135c127041639ec01e9049091226cc4d59025047a1982105c1270c8a01bc01b820b2092129c76d83051076184c135828d001e4ea482e420b806e049c322806f19c6417414c86470faa1f4c94a87cd0db2082c9e6800e894f00dc093934f2066186425387d3102621c4a1186d9258a4db4786800f04be12944d444a78c8a01bc3e688ef0416417414694ee824f01bc827860d134a129c73d8037034a0c140939048894f413c30689a529a619146d6803d20922054a1b8f111026206c37887cd258e21e4007941925624bfca6485b320661c5ca9684af094e2f7428c885c934b11a48274815a09e3b6c093845908be423c81941279db61834322806f1b5a205473d803713a21f34a8c943d1e1a0a3405680e900ee3e2c4d28127010d274601b87d301092056306864503d6204c43888c10cba1b84378800f20ca532481980452a4254b40f7825f0e6a4e2483041eb8f9a41d4a0c8f0c807b191476e8f0d007a413c30690811382230483a8eda807b3b747868071007a3b6c0239075102621c49bd9033090e48ec78f800f047a184c36c8269204a01040f58f6d05c64f1c830403d99c64174322806f03ce02ec3fd82672066121c40a803d10261f34105828d27520a14639870320c900f601e86470db24ddc00790610dfa485a40ac6451382413c32387fb2066187c40a49c18dea3c424d5c9ab0c8a01bc079882110fe0834ac492fe936726cc11e89b98a921cb461d49b39f16081c77e902493571f6c7b649a98e164cc4a5386ba93331df481240e7a626039a058c0b109724aaa4c6c3d72e2526161808ff4930700e48e9441188ee10420adc0170026056a434c3b910d1247615b891c887f16a421f42dd81860b72298c0430a6125f62358a0492f311dc4ed434787560d1a219c46f086525de06193e692eb030c858494181863e4a487c06111dd20a6024890e88cb300c4144311846226aa173c465062107c617381f0837316f40dc4401875a100233fc0c31fd512f625e867e925f0d8cb254923abb65602353cf170d4d21a61af8868923b0f74a7c478f8b6a3c6a3a7c2071e391ca61e7874e8e4b0efcb4e46dd857a48d2350c61b2c0511fe1b386dc860b00f418243e587ca56c2200c3b50d410ffe16a8724872b594c432433d84a25a6a016c91d005a0a7619e8320805b0a74016891d072a0f4c00c802b08020ffc4914401924611fc39485a5035604043c789350bde180439f970b0d1625944948c47080225d41fa892e8f1f1ca4b8581e10032078c01581e5126a24440e4891507f2170491c82ad12721c042ea472992ee24d223fc1e303be5c2c35786e10bde078400c802b08921e3c4e283f924ae0ab449c8dcb1bc2386c394870108fe38a430c97611c7d1e3eb85868b0d5e1e3c2f786010b4a39240d5873f188e04044a0897507ea0fe44c3898513121006200878b11f2212c4f34975803200ac92b89391cad25064ca8a3d183652042a88a448f1f06c44e094ab0b4a39241fa81ab188e04044b2878f08021e2c9f7892e8f1f281c4f489f30b3e280a1ffceef07e224e44ea4395986a247214ec02d053a247219ec3d50729) (q (ReplayFast.packedGroup 6 0x41843ea861d252a02f43374059806639ec0009033001240fc230864b0ce2003c0f0872d214e01ec81282dd010a06247ff8f0d01560202019c00909124f84396400980120a9c7ff803300b239ec244831080b300048198045214e3e2c02f805910f61f7423b8173010d02f600090330e164064515800e80b30164387906480b3000402c903281670004819870b00b3536c9dd90608067000481980592e3a52c403a903f1cf6118401940598012016473d80750092064404c4059a09200048198009054e3ffc30c90a71f16192c6d7805f08e6016478695750542406419d830503463b6a02cc0012066412423990a71f16017c30c80452032508ca8487d504be09a445c800f086e2a4425284d70ffa417201ed049000202cc8194009800240cc0048e7b007a016482480b388e62a3202cc0591e1a00f40048e7b010b40fc3258671001e4064000903308c200e4a1187d50fa64a549638a2b0f7a3ffc408905c80b300f40048e7b0c960004819807901b60b7480c905d1ffe01648248671207e003c23080630c7a28ac964845480b3036c82e8001206600e423994dd207d00f681f80091cf6018c22c8001206600f403c80db05ba406482e8fff0c7a186422a830510fe3b6c45c9295020500f600484591e1a00cc0048e7b00c611648128001206613ac01e845110fe221c45c87dd2776530483093431ffd00f60c48063000240cc01c8dad09b6137c80c885308221f543e9906111724a549639343299e3ffc2ed86992a5a09f429280bc80673c3473d8063000240cc01c904909aa1cac0424009905201d4a58828d0c9656dc1fa867f1ffe01240f0800120663e2c1aa82d3005e029400484590912412481f806d00663c3405690190ff63b6a019c4d527fe1142004c04928b500060048e7b0066413c00093e92015000680c80010066413c0048e7b090e01649f0872d0a923e2c01e8fff054e1d3c81240598066413c0048e7b007708ec085403380663ffc0048e7b00b212148248459207e18dc000803b11824b1c09682e71f163c34105900b03c2216480c89c11db500ee0198fff001239ec02c8485209240fc1cd9018806700043bb90612a5e15e4a514009a07e0004004904f00763ffc153902500ae02cc7c5818903be11ac0698f0d10b2002c76d80a5006602243ea87e511c6129405f40d380763ffc004904f0002015c0598f8b12ea402c23582a7204a062480c881f2a3102ce0008009209e00ec7ff82a7204a062403f811f033640fc2a4872d11ce402c1178b5e80d31dec830403ba07e0024827846b00c601a401b820b201600ec7c5872d02e6021c3ea87d3252a4b1c09684510c7a41740598f0d09aa41240de901881670aa480c93a90db2003a01dc20b201607840008009209e11ac0318069094a00dc02b80f7214e01ec812802f298200ec05287d50fa61f5c83087e5252a1fb444d93c7090641240598f0d09aa057c06e84fd0bb6406415c92c48167078442c9019274e3b6a034c0010012413c02b861f089100ee30b803729820b8c1a5400980020024a978068801302cc8058009209200ec81f868f2031002602c84590002130c2608edb001e00247ff80ab02c205cc0698f8a801302cc004900a8167049c059800104163ffc17f85792565049e471810b84163ffa069c0f700ae130c25f92288167406402c8459204a195403f800101663b6c069805908b240fc03188cb0075034e805824705ca3ffc9a1812681833e2c42c8f0c8167409403f80590caa000424984c32a5e049a053c22b197d020642c8eda80b300049e380688007082c8054001a032000c827805900023ffc040841b00d102064cc904e80d31ddc8304059a07e39ec02c900b0006413c7b6803508da01a48248ce3034a4174304860720c2003c179906480d3000c827846d00b2402c7b6803500023ffc034905d299618b4001904f09821c0433e86b50eee41943c9906080d318e408540598006413c000803b9ffe002602c87770efa4184812822b130900060008f0d0006413c7b68041001201a4007803b11864a54a1b95631db500ee73d803d2016413c81f846d00c600ec46586eb1db6417405683a080d339ec82780410de21b6494a88c3207e00ee236872e8013413c0049295118600ec00786f1010100ee30694c92092420481f4009a86e22b436c8edb04be003c26393708003000c82780011ffe183401d80691cf6121481f904905ce00248404069807611640008fff0006413c02e88cb00d209ac76d403b80023ffc001904f1eda010401d800f0de21b6494a88c30006413c040d03f0c6e11a44cf40698006413c0008fff1eda010436c881b06b21204a11403b80023ffc01e900b0006413c7b6804100760a5482e864f051a1834312923b1db6029ca1b8267139a206c2528359088a004c0268225250e39ec12490c906823e2a01dc0691cf6017401d800f24763b6c465846d207d01a6026808100d23b6a040c60d014e2d0413389cd0de21294a14800e80d348ec007803b8de21b6413494f28003000c8278f6d0c5a01a4000803b006a3b6c73d8081201650644138885207e0b9c82484850bb902063168059045a01d4a36879b207e003c327905d09c21b3cbad88db08b22214a1f40698c5a0164001904f010239ec059822d00ea1e6c81f864f00d24174270975b08b250fca6888811db6) (ReplayFast.packedGroup 6 0x246c04280bd03c200ac0ef954301b608fc12197010e1257aa06dc02b017a550c0f080190042077c06d824101cb19ac04d40db8936300c14e80a503c25c04af583770d561bfc1fd9371055d02f61eb85ab053a17bc3008027198a1d0cb009576810b246c05285f70c0202f401f803306ee1d84042800101b626244b587c1130d036e019837706ba0fb43a987df128d02f648d80a50bde180439f80db188e02f206dc1e1142a26544f883b906da587c2de898110ca494c4f292010d82270ca8140bd814a17f40ef901720c63ff4016826904be0f0c82a878b01e223fc05e96810f9e5bbc49a40d58b4a4d72052c5ef01ca0a7430081d501aa0e0439f825f005a02946239130814b17bc300873f01ca103c4e580a481ab03941e3970b03c2077caf040d384c24c8a060c755000102fe61689c8817b0f8449a40b381b202ae12695f4814b0f4c92b40878ea60002042c5f70c021d8462b800081031d7c034c75100010196a2f88f323f250ca030c59d00b9017e2178f4280bb3ea48eb40598b4a006401381ab18724dca01fc3cf137500f61b6842680670f3cae8400383ee549a000c003209e00048198475006500eea3c81c28067000c01d8001092200ca01dc003209e00ec31b903e80774064001904f00761b8437586f10dea4174007904920ca19f43bb90610c461e4c3b586b4807700048198003209e182c32e80012066000c827860b118622e446092c7207e1ddc127812d20c23db47c5818b01e603dc40e8ffe806740fc001904f000240cc01983351cf500ce001904f0066402c01d8231133100ee80c803b0006413c4dc809f133100ee001904f000240cc023804900963b6c7b68fff0a5a1552019c20b1ffe00048198003209e182c019800f0c4e406481f94d320ba19f401d90490e0200f4786803f1db609fc24a403f8c1650640378639104e221422a88211172154401f403d8006413c1058fff0096424c11b89988077000c8278639000240cc30590810dea23043ff81eb1db500ce81f80012066000c82786390c1600cc32e88c311721dcc76d88c103d64062019c003209e1bc480c40098bf21ae2001c0092016042c0018f6d054e0162001c03d0c8e41740018e7b006640fc025803b00ba412424490930cea3c3480c870b0f7a52d4007405d807a191c82e80031cf640fc01d80092016000481984d3256221fc45c8c9b095212ac007973d1db500f60018e7b007a12248248033207e188401d8009201619bc832870320ba338c80c4059a04a00cc9a18068807b00cc8f5403b800240cc22e903e8067000c73d80090076402a001c001206611dc0199025000240cc004900b00b23db402e8fff0472000c03081fd0c2200f202ec0610c3207f202cc033204a002480582a7021500f6a17800e8007417401990250012402c03080031ffe0a9c7b694090fa61f3401e40338012402c000903300720164019882706b2531202cc00108ee40ca019c009201601840009033007252ec019903e807b243c80c40338012402c0308001206600e4971800920164adc18d87ef051a22bc0018fff25fe4ac4019800f2752572a019c061000240cc01c81db0c225d2c21b80330faa5312019c5b31f16077c0009033083e36b4218824f1eda00cc02a87bf014a03540058f0c8067146c07a857a8007000c004c0012066002411a8e7b08ee00cc7b68001206600241178fff0c3208d473d80390466409480c81e1207e018c1828edb00b21f5445c929526da1b64a90803d094a003c12f90490ffa537482e4059800240cc01c942312da030201ec001206600241178fff0c32406411a8e7b207e018c1828edb00721b64a90800f04be13143fe89a920ba54547864033800240cc00482351cf608cc812822f1ffe41ac40d8359207e1184ab84009807a00cc73d8001206600247b6804320320194786805d00b221ec3ee84770105016602c803d006639ec0048081001e02cc02f4081806639ec0048f6d000240cc3088f6a80cb00f40198e7b000240cc0048f6d008601e406d905d207e118403180830faa22e4a21906100ca003c34c89691ffe3b6c028894080cb187402c864b29d50166824803300b2002401e805f833a292a02cc0331cf6429c7c5805f000240cc239803d00123db402180830faa22e4a21906129b6016476d964104523ffa02cc001206621f43b98fff001e0c040ff86ad0e8100f60198e7b00123db40be8165204a429c7c54033800240cc0048f6d0086192c33f8fff00663b6c01e8f0d00b240647868edb2092000481984ab04ce52fc3f3887508de21f202cc4890ce2003c1378001206612c402194bf0fd6206c9b781f120c100f60198edb000240cc33f8fff0c32192c0048f6d01b6406482e803d20921224338800f096222fc469887926de14c4830403d84ce000481986ed0fe240fa019c001206619fc7ff861900ea52c432595b707ea0c640048f6d008e016401980db05421a34a2d8099207e116409b8f8b00da00f202cc489277100ce7869049006640fc7c58065000240cc33f8fff0c32192cadb831900123db422d803d8e5a493a019c001206619fc7ff80091eda429c812903f08b600043ed9032801300240198e7b10521cb2019c001006601fc246803c806700243258001206600cc73d803900b2116481f872d00c6429c03d902505ba06247ff8411010e)))) (q (q (ReplayFast.packedGroup 6 0xbf4054950283bb2eb459786db15862a54b4480dda9ee2ba2054c0a901ba1fcc0ee437b95ae219cb0f8af907920fbc209837b1529125640189052a8a58d43a4811f136111b61ba930688571db43c6426b84d610ac4ad442187e6170c210940e88a749044f34395872a5cb2221c649086219ba212c4c30839108e1eb8425224a108c19144418286126c21bc0c7019600ba218c61d0c362632215c561129d109e05681952b3a011c017442580ae4f1c9d5898c88231d4c1f2c3e510a21042211d5631319108600c81c2883f147c0a4811328fd06fe1fc80e3037d10761eb85ab0c520c8c02b952f089218944c64415997a175a208c9072a890fae2df87af2a810e862d085090ba10e6e2d187ad0ba50d662df83248697168432985d0867f00a42c84335a54e041cb97432f87a64a0406281ab01920752192c5a3064909ae4a7856504d624f2192c7a90ba5030618c80c086431d4c5764305a6ba0cfc2eb428f8642070a135c26b0a16141418283fd129216e414743218b4a0f4c9408019035503063b180c085cf1fdc173426b84d64d1448b431b89e24262182c26b122e069449b426b84d60c143d6893712920c6c13585bd0b46108421183210d8a482c48389090fa21f2c274832503664d74212842112aa1d4429f432588460c8436284210b7a482c48487cb09d2036448687cf063609ac2d18781127e4d74492891f12aa587cae0892b217624c2190c26b060a1ea44b0431b84d60c143d487ad0b7a14141474305860a175c282894286231b1484c43058622175c2858949060a2582188c26b0f521eb425285bd051d0c162de842108460c42147c4210846252449b8961051e0c14b1e431189e2482c182c6c511250c06285935c85cf241498442e58a0a0352171c37105bb0ef4a56429d86e2493214ac59f0d2225ca138c7312bf109ae138826b0a16175c3d78a0b0aa20354507426b92ce09c40cf826b04fa16b414a8ecf0202253c20f8425084616743988532852b259c138826b0a0a4d5a135c5bd04d60a3e4a4894309e22582135c19f084a108c1478a2904d6253c5118890851f067c20f84250846167c42d8889096612d434880bb0bd2284a138c5bd04e109fe42d960c84fb1684941427192ce09c42ce894e84e3067c212842310b61fdc47989052b521db4aa2426b8842108c27186c512c109961e292fc84c309dc17d424f84a20e94169828324aa0144017422f87ae16acb51422d8df6499c906422986ce0da41b18b84844b168c3ce422180de11749d1939f2a59040e2e081030385082e385927283ff130422041f787765caa0f8c599214224ea0f5c3e1077a166420387750ef63ea4b8c40fb81f616420adc3d72e0d027e0ad809e83d314ec29b8fb883cb0eac92e41e38fd2417a0f0c8dd11be47e447a95f283bf3ee429b8fbe8033006442c4095803202520edc0190f89075600c89be837b006447b41bb803224ca0d2c01912f5002e00c800a82bf0064394414d80321d2a096c0190e89049e00c95608217006439d41038032053207ac0190e2903ce00c86e881e3006436540e780321a9a071c01901c5039600c860281b700642e340bf803214f205ec019099d029600c8632810b006459c4059803222da01fc019083900ce00c8442805f0064017402d8bbe1e62015c6cd0bf5009e28585d6803313dc00c402187d6484a00cc02712b200b448d80a5017e00640ea82708033142461f8059146e142c0f080190042077c38780bd0486063404d4027806600b448d89590b4a021401f802b035a4d140f0801903c600840ef80270a16142404d80cf04861c2c141402b923600b40198085007e170400c81e30056009c1d180bf133a264205fd345005900fe2f78601007e1cfc2d280a503c2077c4cb83a30356311c89880bd03225b3c9a240bd83c2077c120870f2689021648d802d0b8216942fb85ef03c2077c04296b5139e06ac02c83a32d7e303c2154085923600b401980a503aa17042d287b30bde17f435b85d5224e28c428285768067246c0f080190042077c1eb8321017a00cc400824101ca08fa019c32109360a7400c80270d56033a016c91b010a02944e2891b010a036c01980f30bde02f4300803f0e7e17f40ef8c47219644c4016825f18a2099c8ec8ef1291e1af2019c0db010a246c05280f501e207840ef82410cd600a43878703047e02942fb860103ca02f401987b50b4a4d743af80bf06ae0d4c1328b52817f029407383a307a6589c05f899b12520d8c4f940e78b4a0784010802724ae0fec07382ae81eb246c052808501b61b842f781e1003218040ef80f3017a0e143da873f0b4a311c07a81ab03220634121866b0e061c3c3848329088e25e4192918d230e428c86f8415221103d61e983a3014a03cc05e837f070a0d742fe85f729561b7c05fc0bf0bee18043b085ef0e7e078449480f51412275c19789f281eb5be44b282c7129903ce05280f1926a24440e4891481b7246c05283210f66246c04280db03be078412196810bde17f40ea83210d6e029413889c5224e28c407883290aee06449ab974d09864dca06dc5f70bde19b42f785fd03aa0c8435b891b014a021406d9127146203c62fe85f7138a141436a911b12be1b9489640db83aa246c0528270810b246c05285fd0bde02140ea83210d6e1ecc0ef905920364004134802c810b) (q (ReplayFast.packedGroup 6 0x243442887cf115254dc08f89b51585010602084cb15f22c940548ad70e6a330c08082e915d21d4c4f392772a890ba602084bf09962be459280a915ae1cd41b68cc302020f7c14b8b2f07720dec1748905121a21243e782ed03ee079c5568a9505660292174c4cb15f20f7c14b84b3165d0a5e1bd80410b461ea445e837b00822c745d68aad0f52132c57c80a915ae0ee42d1878114f6067c2dd8cc30936529c1eb8cc9256a17fc08080bb0e4e188ca22868b0d3a02bca4d874306da00fc016839d056e2b0c1fa8ae926461d4c42741d38b820c92054c37b1c9201041bd83d109962be40548a5f039229ec2e0846509b60fe4574876315861d4c1928b2f05761b1c076912a80832cc425f837b1c922b5c0b084cb15f20ef42e280a907c20db439984af14f6074c2e090eb101a2ba494a82cb0ea613845618297108e219447489e705d210143bf8041056e22b2270c75307f22c740e18e6d023e599448344af966212fc1bd8e4915ae1ccc2658af906da0f842748aad09c212ba274cb31097e0dec7248ad70e66132c57c836d0b4a0ef42bc83d3014a2c4c0d58b250b3e040490391ad11f20b2c4258ae905da079c1598a9489c316f40cf8b31097e0dec7248ad70e66132c57c836d07c20ef455684e115d24fac9918905121a21243e793fd0809138659884bf06f6392456b84cb15f20db41f084e1058e2c92270caad033e132c57c8b31097e0dec7248ad706da0f8415b8a9515860dfc1fa95df042213845898c8f105e0b24479835323f25692270c37f1c9216940d485090742175c2c395b304820acc3848437186d136e2d284d90356013c08144cf8d2620b2081c3f7020602b49a344cb86f6132c59887ad0146133c1c38a94899f0dec2658b310f5a50741f78ae9034a29ec52f815902421d8ca3d44cb86f63b3c08084bf1c9252445928ad715d21cdc2ce8a02897f297c2b48b24896749ac58e44afa5762cba127c0e5049d12a636684ef2185129e82b926512750e7e2dd86c901b24aa44038bdc83ab125c95480d90d9a46a2054c0a90b722c72054c0a914f612a459681d5153a2be423283f707f22ba4561839f165e102415d93690772243456b87cf198a479452f439f815229ec2548b2d03aa11941fc8ac3153a2be45d6839f155910261f082bb23de4da21cfc1dd1639075659880a914f612a459681a515f20ef42d2839f14be102455683d3250206ac06480c503aa06f456183f715d20d9492986cd163910261cf8a5f015229ec2548b2d034a2be42e08b1d03ba2b0c50f88a701c210221cfc0a914f612a459681a515f20e7c5984409815229ec2548b2d0b4a057c56b81a515f20f845988c2716490e7e87584df15d10b46366925283bb0f841dd90ad056e47ba096c691125904a643288f3080e1dec4a840a981522b0c5108b1c81bb0d741cf40a9825a0b440548ad701ba2ab41df84af01522b5c06e8aad077e240457c8a9502522ba41af8981040e1d4c434412984220db44c040dd81522b5c06e8b2f09660fc4265941d1659037656b83d70b562eb435689e10bea2cb44c6925500a218ac1018af92c3e5a2443289f515d102a60548aad094e02a455683d70b7a037457c83bb152a0b7c26d8ae881531e0485d81dd15d22be42048b2f01520d9454a812914bd10265d6837b89522cb2168c12d1662102455683c305a22b5c1bd84af965e0af42678af886f72ab41688ad7078616f41bd8af9152a0db426f898104222ba21bdcad7098e2cb42cc837a85a30b44253cb2f057a077457c42d18b7a0b4457c8a9509be2ba416fc2cd06ee0b7a168c2d1094e2cb2204cb31025a102456b83c1095e2cbc259825107e2486c47994891626033425f85e90b322cb2257cb3108122b5c1e084af15f21384574953f240e2c92257c4af098e2cb2204c5bd03ba2be426f840889c35a2454a44df877a136e73491ed2c99135e12883f5217656d4ab78927043a0392259caf901520d7c204ca952d122ba2096c5bd07da04b456b84b315f20ee4204886523f21e9436092012a0603449f58ae928c62a52259c12d096623143d58b2f09ae1eb42658b2c89af2b5c55683bf099f0fc49bc8ae905162a52265c3f10b7a0944359921b162622ccaa444b3879204b456b8b31078212cc59684c7165e132c556872511e62a548fc828b27d62ba2265c3f104a256d49318d9b26f20cec57444c78f5e2312259c12d09662cc225fc3f104a2555490d868b2c1d12ce2cc8ad706f707c493f8ae911ea0dea257c59907e216f4128833d24362c4c45985c916390c563d690ee825b16f41f683cf09522cb42d28e4914be12bc598878129ee2ba41fa82cd21764bb41db8aad0496095c2588af92a760dc41dd886510ce59549298a3323f220dc06886c1023e1e8c3a4925f043a086c09680bd02161a2c18a81e72c7512c63d6963e895f392452f83ed03ba2be4afe83bd038e219457483f5059a1f841ae924d164912a62b08b2481bb1eac06e44a787e2496c5d342d1878a1ebc06ec0dd20d1077698380dd87060dd406e8a5e81530af45568251152a0a34b448ae901522b5c92485bd0252033452f8b13038e4ae41de9201166222cc0ee9549165904a61e981f32a4e09440fc9249022e0e14189830d07560b3c16886232b6a18d434640a98b7a0f7c0cf83b90596494ca568a330d861b1443281292402) (ReplayFast.packedGroup 6 0xa1c31382808e47163439183b6817300bc2ee80b88c0f094c303472f8a3a1c8cacb80328e5703640db47298e1a51dc072471b8916013424945c98b92107a098c56d02611c5e32484928e03527452946df87ea0e340a99026835f0f4c2ee8479022a06ba356d2f1204516c6b698a548b5f0dc4b66407780ee4a121b7c3d3035506de2d881b68533050c09c829884531a8c26e898c82a7054c114836e82a708a42d7414b82a6052c01745af86e20db45c1436f971a0dbc64f459599ae32a43988ca4884f0da461242998bba126a009c2990af216540a785c50cf65b9437d8013084e107c35785af0d5a17262b08b1b14422b022d7c6170b5e158449d8b1b0b92242a357c5611621109e2e19223027e59a42a440138b561ce408b84270026050c084808f03321c541bc87608b93223c2e4464f9592288459141318262296222bc3d3076e565c12886de85330a6437d948b083e193c2b08af71656115c56a464f85321beca45814f0c9e1d2408487f9084d193e20f9545121a1f3c160856103d62bda213c3d3022e3fbc357440d8afe3fc2160c56116550a66b7280d105321bec2bc814f084e170c1609223027e103427f851d0a3e15240628761012a1c52213c41f212a1d242a481450c9d1036160857f08190a6622c85c50f6a053c29a8701018a032414c86fb1fde19cc21347158bce192422484908e0350b437dc5610dd315b452e42998032042c8208f8d00e201e473e900d0c8a4bfc97c8887204e1f7417f829920010d6e166835a8d9f1d743ad93048d87031436146cb9f8205cc75246c3819202fa0fac25103e91af602483228d6f047401780c506451ace012851f1b7d07d61e981f48d3f031433941f984a2492435981f90d3d1ace1c281f3011a5102339c1430ce51abe0d785dd818a1772356c3d304a20fd425986ad0f6e332495a86b10e851ab635689e1131a18ac3a146ab8d5a4952353c56d0ac22ed2350c2d30bd91a7e062802e8d3b0f4c2bf851f081a06ac064811c8cf733244c686ad0f6d038e2e183f9038a070c0a480e28ca715845f743e3828645820a7c14f0ca60f8c2e2869d0cf643bc300c7b112ae51d41f884ff04a2330c24d85ed021e180234ec3e30cf651d44ab95e50c9d1a6653681f114dd19ee33d868f839a19fe2b08af68cf7053c20f4673827200ba338c0c50501194eb7081cb0c63158452e43e3829e0f8c329814f0c61194e53581cb149d18c62bc86532dc2072c318465394b2072c53a46318952296a1f1c3e307a6132c31886528cc31584560465387c6194c661810f09360314265802f028615848b08a928ca70f8ca48864f8ac22cac56a81f115cd12a61f480d9095118ce09c810f032d18c69178cc5022e0e0c7f7942d0afe15f4062802f028615344a9959089d300bc04a922c87c7053c1f184bd839a107e2b08a7887c7053c2bc8a7115720fa457a80d90979053e2e183d3029e0fe412881c5038603843cf80be829f053c2e183f303860524a07954b083e0f8c274441f87e6576c0749593002a04749f943e38b860fcc0e181492bb6576423c95930f764fcc2c193e2829f107c2bc83e3039e293c52c85970c62527452983d30b8607140e083ad0292053c52e8607005e529c06495d914ca069c528873702020b2c1af91ac8c630f742bc8a5901a212a452d43e394aa18c40688ab9293a2b7c1f18579097918c6a4e8adf0b8607140e083ad15ee181c05f94a72bb22bfc25f8acc8c0f031405c8581081912fe1b08970897b2ae457984a915e9107ea45813f293a12fc327948b027e107c319948b293a12fca4685c529020eb409f85c3097a18c43da44bd897a1d043034633a916527425f948d0b8a04fc3db86330c9f107c1c54633a9020eb4a45813f293a170c319841f883e045c213942c8c6715e41e984bd0a62181e97891671fce43d49de9130897f1714a4580d129020eb41d5949d0b8612fc30383850c62185c49d92f1120a23d42b08af712a22caa303c60d0c621ed43a0860715de2b7c565873306da459a318c57907a61ab42d5849b131a102c14180c50c56128c38d44bf8b8a1edc30b863106ba16bc49d890d0f9e158457b8ac1097e2ca225ec5ab09364ad466484bd0d621c6a318c6170c1a181a30bc56115cd18361e98a248c0f181c3a092f12262459c20183631599181e2d5849b256a332425e86a10e3512fe36382bb097e54da301d577015e0edc004c2f9020a26342f580088c031a342ffd26f020917f619d84b301b60ab22fdc01f002604720b2c1651ef917de5e386c5176d17d65d38d01178917be3d488408bc70fe423245df9992263437f822e8bbb032401745238e3e03f429145db8d621a8c01945c7870e500a2d9c3f528cd15ee1a487212c5115de1fc825107a613fc01d81bf01c603d4af181c4807704d4087803a8aab56e4483422d8cb608b229ec5eb276514ce2d085cb0a0a0cfa298c96f2c85146e21784b489ff0f4cb6044fda6b6236227bd265240d13a61f9927a89c3045c0cb44cb822a03249f944bf87320082259c783253d0cbe2d2832e84d709ac90e44af81a2047ca34449f87a6136a1cec1731f190dee35780cd27b9041e08392a726e50ba61e784da852f038c24f40a986ca55a201ec733007901061bd84cb15f202a456b83b9097e0a5c597804114f617048758ae907c20d7c3a984b3120e))) (q (ReplayFast.packedGroup 6 0x2ae21a80bd01562dc40858b81174a07745dd410b81562e942f18b4d021647e490695450d821d4c5cb83f5045d042e432838f2c3e2e2c16f8b628157042c0558b6716ee1b1c1eb82b903e62cfc26d82d7202907ce1cf8b9c8157042c0f98b7b16d60af41dd83dd0942219441991f9049a1b1c1939309241e02ac5c88bb12be22d0a0f9c10b03e62d9436382bb0f4107ce08582bd0d2a126c05d891d0fe1042e52a87f30182178c0f98a4d07c21a543bf972d10ca219c90091f9106e58d4a81920d2a8a047c06886c10e921d4c5c983f524be599c10d921b2ca652841258393021609ca0f9cb3b0efe2d12060c2bd149902f65258a6314b2030421a80bd14aa0f5431a81f3149e292426d8a53100e0bba0f9c6350b7a0f841ea8a4f0d8e483c36d84092b3224241ae836d06ce0e6408f921114a2294c14d802103e60b3410380d1061e0c341a8879302260eb414485dd042e200c1168a568183292c0608a62900f24341b3921e818302f4197880701820c140204807865e172c40396891491201e5248a5b01821b148ff80412b32034408f86b08fb71d4c5cb40c194920304b448a528f7f00043b6877120991ac62a285490a3a49a4af745db87aa1ac430e879c817b10d43df83d50b461e643c08251017a526c3ed85da900713d452b46a184a20fd435047ff81da1dcc82f46df89e2296a2edc5d30b8216fc020876302b2000429d8f8c817b09441ea88cd0d461e643c085db017a1b7c01647fb8eae2d2a3f8cb771f022df23dfd01b0c6b293c15d8a54886b18d421a87b08c6b10d45d98bcd17961a443f888c516fe1b1c401443594b21fc431a86bb14ca1fec5b887bf0d2e23cc90091f9034a2d34b1a93eb2a8a047c5cb874913622f043a084348ff7299431a86910b4a17a41e481a52aee02ec05787fb149a0f0c41788fb1062513c52747fb949a292441788f307e2486a31aca5914ca1ffc2cf81a5169a18d43fd8b808c6b06945a68ecf07e2094490d926311e649fc5c5863506062f449f147ff8ffe06945244803a0b20c7482f47ff8ffe200653286910b3e293c907890511ea1e243988a5c8ee71b1c3b947ff8ffe0cbc52447ff84a20fc453286910b3e486c47996830f121cc431acb891e4a2d72053c2512c7249b49378635014e0a0a3fdca211775195e32b865b08a91fe615b83dd13b11fc653287f114a91fd62ee92808fe31fc453147f396d61dfc5d747f194b20ef4a4488f323f258f452d47edae2a58dc0ab4417878a105a099c6cd02651fae1bb95dc8fd315845f145c9824a048c53744ef89de17223f3c22b238d10ae12b87da83d7529c99b8cc280d31d8c0344129877a0f840f5812910ce47e447a842b2e311f964db964c821702ec08547e38776269a3f0c3c3094d1f7e1dd83b9153d0e3e5b8838f15d91f763699620848b084412247db87ea4bf23ebc3bb17bd17f6947811c829f030c0a7428784a24a6c14380c30bf91b262b08aaa8ac7293c2b18ac089cb0ae412683e9092e1b2427247c599861e041e483ef04ca4a3caa147c18ada15845b646878d0e128a3dfcb71105e2f3a3dec6910d2a2dca343c687076d02e623c80b8842f024410b409f831e027a059c2b9016513861c184e08c1b0e1430640ab857202aa220c13908811e2e1fe8a3e84cb0fbc132477f877651aa105c61b0415030629a80c08d570f54355472b8026010235ec2510f8513462dc84d08d370ebc49c4699924e557a300c4751f2907f623b81fc8bdb004c553439f873e2e7a12ac7cf05c5037606e840684a7094c12a84a28b930fa439544a187ba0adcb08438f8776593219bc3bd11d50c8e1dd89a285b31f3ca9b40bf817e070216bc75317190a2e59086c7157d096e250825a8217042c1914051840a01540288322849f011c35e4131846e18ba009c0130b9204c4877414f84a2093a098c0130262524400986010b9204c4aa5947507e209441e3814f25ba5af449c83b705b217ac2f98839036f09442f69578829f004c2e48601026251d41f88251078e488436986ff0efe1a6c141805110721efa098c6010b920cf400985c9029e171409881b7293a11b41f896bd2dc256d4145821b255a1cea0dbc33724c504c600986010b920fc412883c705ae04c4983954d070255bc17d80db25360a0c4f187090e1a01e4ae9878b2e2104c60a780130b92180416b87ab01a20e3cb7a87bd0d320fb409881b6871f0f1c1c781f501c50b5e1f88251078e48842af86d10da61bfc3bf869b05060b5c17d930685af0944141805105ae1efeb5d961a8c03004c2e486fb0b8a18023deca8114ca53dc57747a5950a1b3454845c9829e004c37d954b0b911e7e218866c82cb05947e045738ae627da3a7c74f0a911d9e3b3866e8f370954ac3478babd2123a127c21b049e0eda2f6c2030dfe0a0a19bd2210abe0cdc2f641bb8abe086c0dd42d784a2084c00185dd05ae11322f6c3f104a217b43bf86d30f611dfe1f88251078e4bb41db86d50dfe249a127c2d5043a093a3bcc73517fd1dce3628b7c8ed756444d847678c9215223aec3b101fe11e21c7c3f32a9652741c784128eb717ac80f474f8a3a1d8210bc21700f91d2e2a4851d24d11d161db87232d66151a39bc04d263d06060c087371d491cfe03c8071048d1cee12883c7252e1a6a39cc5e717711cde0bf8f7c8c4f5adcb79811c850f) (q (ReplayFast.packedGroup 6 0x50b405d83c50df60e0c00984a907d2067c591817d15510b66094841e84eb10841f4819f0df60e0c1e28013198a045ca1680bb04ea2cdc558817d849a05f213ac01305b209d436442d980262acc16c8b2288431beca1680bb198a004c54087e904ea29fa0bec82f07861a5c0be42fd896a1bea164c1710df63c5c1c183c5198a045c5888b190bda0f0c2538ae3059a05143b542b98ad631b213ac24d057213f4458417d91e623ec17e88310592565413a4171808205f433f866102e207342cb84ef06cf158458d417182e21aba0bec1710cc204a40be82c117f61bec53a8013079e045c0d380bb2dba29e43c88a6882fb0b04540417182e2171478b85f482e304a40b8836702fa198478b80130f820084353436782fa19842b08a21199d05f60948f172dc105c678b96d6825305c42108129159a552c138417188420d9a0b2c16502fa05c47b445259ce63a940b38e64887b199421e44218df604a4af684210026334a210cf17285a17e4a458cd284c7154457b41cf8b523b4c21081ac8253098c55a8263025233142b1412984c62b241de85990252073c527922f0afa2b0491184a7156d0d9e2b68a5084c7098c2b08ad484c7098c160ccc50df509c62ab804084c7098c009804104e214941c282c100ca2a4a138c5f704e2157a131d6d104c63c5ca16922f0afa488c16085f92916010403283670c630adc55545f9ac324cc2131c5f704c609c60e7863084c70f74138856d04c509c62cc82710dd117de2b68a6486cf0194436836715cd157e2cc81288a4b045ca16954f019203142be80f50382591c0c94137826e59f21d2c3a501fd146e7b281731cbd146676084691d69111602b844489cb32d48b344df8c9a00ca187c161061d135e1dc87532d0e49dc5fb430d87da0c3225ac7ab28a112be06c91fb037100ae15b81c900550a3e1df824d051d12861d28c00886b1594666412f877e04bc19140bf8b8602fa0eac5bd03a90f566438bf1144233421ccc64929cd0c562f09352861f15742fa40a987b60724054408388b2020a178c36d184101461eb85ab28aa0142147c6cd0f1d09ee4248867064509963528742825b4fec02c913882330e148f341118222046401740ab8b5648bc95a8f211991029e0558a61051e069452c80a7025a1ebc2df85a50bd2131c18085d501760ca42758a4914ba296c0e88a4f0b76125c996830e825b296405388ed14c6292452e8a5b07da166c3d6926b14ca2414398812c814f29640538041098e06942da8a5d1492296c527819f07da098624b86cd0731029e0538a58845b1ccc1e0805c814f17a4767804f034a0f241328041062a09ec1f8822d24c6094405396390abe49b496e811d04c21a643cd82f0862b15445e0427b90022922132c5e90f5a07ec3e4826521de1a8c13d80a30f8a57aca4d86d7062909962f481fb0f92188c3d685a307961e04abb86b91eea02bc33e82651dde0c5618a8a6285bb1b3416e43998b361d4428c882b0f4d0e5e2d187ad0ba90e3e2df839a862b1d8c3b991e104ff1d4418a422d8d7608b413f8bc7071e2d3213fc22d0b3e1ef413f8b6f0bee252c5a4427f8b3e16d43a8838f001e2cec5a28b47280e0f0c24b86c51c8209fa116cbbd17922d3c5e184970b72067c1f6822c871f0fb4198855116d90a3e1478a5484ff146413f433192324c22147c28f14c202ac19893450a160d6652b856514b90cc652e833114ca0d64285856506510d6603280d500810cc62a8835900810c563a98b948043093415b85bd00410a3e52c8a5514c20c54531838f072e0a3c1fc83f70c6a03b45be83d516ea4a0436280d128d21b0c1988040872f0e3c15d83dd05de0a3c1fb8a52851f17041479346866314d43aa876322550bbe1b382ef121a1f3c4849211120e21443a9953707320e5cafa84af06610f565be839f87c20c6e24b86c506350e3e52a8a591492298c2de819f14b61b7c24b963d120a4a0405d8a5d1116166c3fb852509690c9e32d86f6862b29645318a550182293434a8f8114b50c3e2cd849709da146a116c59b04590c36363849709e20b72010c6cd01b2008216bd20f07720db416b42e7a7fa218216ec0d921310b6627885bb09c90b5e16c890c85374f1400041d38b3e4b5a055c1d314c202ac26381a5149208bc5278a5b14a61d4cb02422f8f5e391a0e9ca610156074c16b822f14a90a1eb1c828684974a445aa422f84960a6c2de822f05ba137c52942dd84a20fd490d886505ce0b72117c3bd045d0b9e3c583cd09ad0b5e52a8a610156074c125829b149e288452d429b94920f4c26d8a5309be16e452d424b975a29920e9ca6103a6092c52c4289874e095cabb424b84962952139d6bd2e89092e526824b07c20eec139930900822994525882f045e23fc52487cf2c9a1c02139c90511ea20bc532424b949a178c52483bb149608be11788652c3e593452882df14a508be90091f92a8a217c3a9821114a508b628c82e683a72984055822d149e29540e9810d1499074e11781d314c908be52682b7149200ac52d422d973a2dac5bd81dd175d04be0978864842f4884b1c96bd0e7507ce1dd971e821b167c3fc410b994e587a05ec10d17ed02ae53084350156042c18a80bd17021eb4b3d941d169a2eec1f787db2c0902f608583150179042e0fd87c90c461eb435c85f927aa3b3a05ec7ad0ffd) (ReplayFast.packedGroup 6 0x2eb42f787a9051200b46648265256904de3a88535026e1d8c13187870f661ccc3a091e284c7098c09b84530a9e008c2f183a506da0ae649084bc84c704dc229814180462b7c57f83630bc6248453841378572098c09b8551028226f209bc02308a614d494084b307ea5a14a0381368adb004c599803b14fa0f7c36e8579155d158674090931e310e561f083948aaf15dc00442ef85760bba011c4531c92008c147c55115a904eeaea878c81e7004c593405d80262b62011c55115821544011813b01e618c42ab40238a6a0174079802321d6069409d878705b61d8c3a885510e82165465c8c67199e394c147455fa8d2070c292c3a32ae504ee02e80f300460694875878705b615e4052813b0a4a15442aa455787825c922aacb1115ce167c1af92ca8a4b14d43b187410b2a146e3a88fe50a7246ca011c013158a03cc00980232b7d133e9038b26804724140118b26839b126c661810f086e529c2e080c701ea01c403c857900a209f40d290eb0716090c9a2879f098a0732191c49b07ae16ac30140f380ba114c2e080f3064a153a079c0f308a6017487585350ec61d4419180a5027603b40be91af0a723f8225ec55115cd0c8e02e81a5064503ce02e8453034a098a030ca21160501761d2806100ba03ca191d4df137901761b687330782154402e91d70b3e243458887cf0af22b041918aaa80c30e94030851b079212f43d7849d01e6133c5608b1b13262b9a28dca7101e613de57b84cf8b3a08b2030c2db01e60f040098787196a29f40098061164d12f607984bd14d629fc53c85b509ee4da225ec51b08a603cc13185e9017616dc25e85790782154459484cf155512f61e0855116525b1c58842f9802649fc903859f19ed03ce28d854f08a60be40798bad137a154431842f98a360be407943a58aa229e217cc3a50573154459440f384c612f40798ac904c612f407982610572171c5ed42b987921ebc24e8aef13262c8a130c013166903ce28d969f14ce067c1e487ab093a330c66482f90f02126c95a8681076e0f64b4f97290b6a0ae40798261152112f62298263097a14942a7c551165514963d68414897b098c22984bd0a4a154464c452584c6114c25e85250aa22ffa292c26308a612f42a88d0719f20c3467e44bd8f5a12f228dc551158112f647e84b38aa22a4a229c0130aa22c9a20fc57929be105e0758a7101da2ae457a817d26310416082971a8803166c60e43e995f6004e00986fa874b0aec4de437582aa0b2210ec86523f22ca4b1e8b1a829f09441fa84b301b6039612883f5096649d410e814f01ca0a0a009c5570e56004a1b3d1fb12164c22198caef12262b8a188c2bd1541085e5948141857a2aaa060c0c114c504de1bf81370bba05049c841f184a2085a0f2c1f103c90b06325835685732c3c4c98ae282af01cc0ab41c18ce63d6c01740f581ea070214bc3bd27b503863ac80e08517310c28d412f86da04ba13dc59d264d09c62dd88ba83e322d40f841cf8792073a0f8c3b10af500b63c1802c827b0ea434d40b39756003a009c6c9027a15840098ad5016603cc59581f129222b9a079d69f152502ce09e8561165203cc53c83c91636482c484921101662b0441c856c849b1b1458d41cda93626320e5c145244906a622983db2e4d04f633f86c9039606a41b381cd10ca4804954813c839b004c2b081cc827b0eec90091f923d2047c2b08ac10fca5c6430b8749027a2a4a0e6d61f15a9072e079841e837f0e8cb3841a98cfe03cc25e417187da0c42094cfb30a724432088cfd50a72465a079c0f3022204a42b08b1b15822cac8568817120903ce08881290ac22aac5608271093602ec66181012a96527457b817115cd002601d83f90f02330c2d580f307ae043cabb8257076e2d6c2ef800883271544020417d85161b343628ac6826b1b1437c403b835200ec09a829701e900ee1fc81bf0386043c01d8585074905c612682b707720d7c13d832313ce219c39388372b42263209ec37f23a1004e00986fa82331004344401385b6004c094811187f2520413840138026107a070c5551d11012e398805c8027012c34781110096072c16d85c5002605c40708a65149a29743f08a5281c30fc41ba80e1082d004e16d85c50232004c33083e91e2e524409e854f13262c6a09ecaa115de0cc457141198706038405141118222012c0e68cc52db104460258cc505b605c479281cb1495012e16d817d0096046409e82c1022104f608c804b0df651d43294119823215b416f813d07761f9430b41198df6045c0c981190ad904f609e867e8327158415c413da8ea1bea088c55f150103fe9ec864b0925038698387b480d314949ec404b87f21bec03482cd027a28741bc9399267a0874a409223293216140708111032603fc0df804b276e0c4a2ccc309273901a61fc86fb290201a22cbc7990e1a1e722b6c561152515ae7db853b22650d6e1fa821b06b5158eadb85258ca2152227ed2dd2d85057e2d486bf02bd13be32d8a9880d301a402044a98d2212da253c7fb0eae25f445044219fae14e48cc43c5855e0aac323840082cb059429240698a6a01a210fc6d3043d026603a809885fb0ddcb3042d98cc619a401942c98e9e151213acb3f168e01945a7417d8aae004a0b8c0130a6a2e9a009c04102e2198409482c904ea0b6417e86fb022e))))) (q (q (q (ReplayFast.packedGroup 6 0x126c1eb8023008207c4004949d2916049c3db8ca302b6580421b966900e2098a0f8c26519860bc40c5810f294e0294028849b07ae1e040468437005e056c05782030936529c661810f05e2023401780af014a10dc0ad87b703160bb402883d70f02008c02082f503e10c6e00982f98aca2c9a0f8c01300a20f5c2d585492cd2165c0f88329093229f20f8c1f1201d0bd601180410a920d2412042f185da108c0528051004601040cd844104920bc42868b5885e3004c61e413badb604ea111c7710001034e009822315b22abc53e8aeb033e16f40d480d309ad0bb6175809704c90bae24d8493084a1242168ccc907ae16ac01180410573526c26e803f0a910ade88e84811d310ace0098caf17f2042c66041b7802610d466a413b836e04ea14cd2730a910a3e009874109c90a1e00983e915b22abc53e8b33166a0f7c39992ba84f71d0c38c854884ef025c3b342038026080c65196610482049c1a490fa836f004c0db8b1e83e3049c12082070422004c0f8426580262a5a131c24904f643f2111c01318c5083e0728013227e455475284731611080e00982f1186107c656c8afb15d62f5443441b780262f9c3ef8a7d158a0394a7e412780262bec55782b7158903960098ad906da2bea052c03d0996008c020954b07a6029412883f110725244877873b018a19cc0f8812701ca1bfc93489270506098c17a83b6824f0fc4391926f024e49a442641279b0e1ec41db85ff198503962f585f3036d029601e84cb0af2008c020954b01ca16fc2d2935d014a174c0a191610f5e049c28741e783ce31543998c1e83cf1cc439a8c22835f467c22e9180824f008c0208143003e0074084808f09d203ac0f340e584ee004c13281af007a132c2bc80230082552c1e9949104461d6c2248203024e32d414780e52cf20eac1d68281018a19cc0e0808f01d601f2072c29906ba132c2bc83d3081e0a1c07282b3021e04e4107875d0e520a0a159c3d308f21774140429989960f4c319927b09d20eb4338428f80262c545628a7d163e0c345994127abca330c24d8443021e031404a849080cf049c785806720110a1e0098143011e06540808c491856308462c859f2701099601e84cb00460104aa5883507c60eac132427780262c9c2b28b0884cb09940e041af802600f413b8cb50e82132c01180412a96524407586070ce606ba13dc0132d4106be00980eb17aa29f40d78f6303663f9213bc0230082126c661810f02121772132c0eb0c0d098e27f83d30356069c34f840c843f004c56c8ac515f62cd457596af164d08660098afb162a2c7c1cf8b3283cf4e5c03e41af80262b1453e9605163d03961e9857f0a3e06bc391405b80262b642678b34807b0f4c0118041007a16fc2d2935d014a15e427f85d300b6050c0f382510aee039403c80712d5615242a2858d0a3a0ce493482c92cd2179c32487152bd2129c28783290f523054093c219209903960f3803d004601042df85a50ba602940a1935d024e1ecc383821f01ca0b22129c5d306021eca096c4ef04ca04b422e91428433402481890172a46416a0f3c023008200f405283d30af216940d585bf0ba6049c0f3830126ba1c3c3838335050e040410c80712d56129c1ae8acf160a2c3413d8ae08433049c1e9803d004601042df85a50ba6079c97880a50af206ac180935d0e1e1c1c19a828700521c343a08143003e4a04a4583fb00be098c0c8838b0e8a09dc129862f0486164410c872e84c7066c0468262850f43ac07587410286017c978828706fe0a3c159829914cd0ace3d28f5c85330364542428f963615945814287a42a098e33b826304cb0db454342639f7a4b0479c405f81d61d0455c8af715e629c45788af50b2a036402f41e7807a049c2d2802319420102093c023008200f405283d30b4a13fc2bc928126ba16fc5d6862904521e0400e80230082143c2518109011e1c542488431024d00f600981e70f6a098c2bb825107a62b6457d8b3514fa2c7c01e836d0e660cf458a859f24fe23cc8fc8e6d241a1d0457586c122ce0fd4143403d8026098c2bb8a7d0b7a079c59a8ad90e662bec1f0836d07722ccc2b68b150b3e1a4401e89450dd61b0454b8f9b2d0a2baa0f3c01307d2098c4b1802300820a642bb83d315b229f41dc836d163e16ec33d872704ca278435581e70c56031426b814f15d509960098b1f0b760f7c58a87b716661444278831b0d8a3f5c0d9925284c7004c131857915b22b1459a82f911e647e48568b1e84c7004c661810f093617740808ad9158a2bec59383b906da1cd458f90ad120a212417689e703ce2bac1598a9683f7004c65d41418b720b4209dc01307a9008e0118e4908a504de5688adb153e47045694023851e04dc011845302763b3c08083c910720694a48814107821ccc2a88ae717ae0b2c1b182eb148505065ed91d7120e21445218551198d04ee26387ad0f9207ec87784151e4104de09d8453026e05042a89433120a156447a927f0b3e2c145888c0f074905062a88023074a155c595413782760db409b82b8827704dc0a083c10e66098c0118adf14e204ec01d859f15e5098e8eb822d120e16744288a43197105062298141026f098c09b845321d6008c21485510ab20ca4aad8a9281cb0f4c94080c501c9098e22990eb14e213dc0118453026e0fd457f85a507ae) (q (ReplayFast.packedGroup 6 0x53e0098cee827f004c53e413b8026075a09bc013155d043e0098b1e8213004c530410580460102042d6e3242d000e0019685010a0f4c082408580065a141fa953d010a036c05582d508ad0216354969480071af405683d3010a0424001814e810b043c0208085025b004c2ae80a6824f1ecc76787b0821f0fd410881f50d7a02b40a587eb07a60214b42869d199652743d9810f024e5a64a93412783ea1af4056814b07a6094406880c3255a1cfc19c854d0b7e0862087c01307a60fd410881f50d7a02b40a587eb010a029c1289685016a249c14183b7047608e4169811d02c9042e1ce8e7c82131aa40a7410584a25a4492a40d38b4a48bc00440b58c364bd2055c7830f0a00ca042c0a50c1a0b3c0fc40678b4a553a02dc0230082522c2929480801302940118041005a16fc2d285d30012016ca4594810f660e8c1d0957280b704240168085004601042df80ab0742041c00487410b4a4d742e987070e1a1c3c02d80a525e202d4069818f03220e2c9b981ab012608c499883a3037e019c0829756821300b40428023008216fc05583a1020e00242d285d326ba1c34387805b014a04243a092f101a602d2084c19106fe4dccb1b93b881a719dc19481af01a6100c0f840d388ea442205acaf115fe2a8c5798af7085e1a5c8c3405b8012008c020802d010a1d042df85a50ba600a402d935d014a02ac1d0870f0e0e55cc08380eb07460e9c1568079016a129c2c88329182a147409d94af0ced02ae0118041005a00242df85a51925017e02f8be90e622faa02fc7330ef1016e0118041005a016c00485bf0b4a174c1d087b280b7016c01685a5004601049ae80090b7e358c2e9405b801200b401180410b7e16942e9935d010a1d0408380ab0e0e016c0a280d3031a4dcc0d581bf00bd034e33b84a70651016e01685a5004601049ae85bf0ba602ac3838085020e00243a080a501a613641d183a70562016c0e5805f80be042c082c56516562b542aa8ac081a700b40118041032a04540cd85a526ba16fc2e980ab0e0e021401480a503464abc0678591015e147408280090e8200a4052837f0656016eb6581e700b502ae0168085004601042d2930e810b00240168023008216fc2d2825280a3034c0844009814a008c020849b015601440049335291501460168cc3015606440c580850936169401180410b7e4d74052810f064a01441a584c5086e102c4c696ab011a01d4a4d85490daa0abca6f812d082d01460168cc30156062c1eb849b0b4a008c02085bf0f024d7405294a7255e164428e815b2aee02bc02881058d620412084d30122ae1dd48e740d38e4e1db4980877b22b101460528023008200b42df8325198602ac0c5815b09361e041eb85a526ba55dc05780d3044a143c05285e10046010404b928b00a1034e0528023008200b42df8325198602ac0c5815b09361e041eb85a52aee02bca4d84dd261e008c02080970daa01462a48349055e0142055c023008200b42df85a50f024d74052849b294e4abc2c8851d0a2e02ec6618101064a0f5c275813f021210c43a182250d16131418a85e103960c8c3b082c907b2063409387df026e0db406980ab042e1d4c39a9164827f008c020802d0b7e0c94052948b027e056c0e6819a8277088c82640d381a6101439a821c824f2bd45388af708022bca084c2eb005a008c02085bf0b4a0f5c24d878126ba0294a5392af0b22147451a83250211042e1948a73159e042c57041098b4a008c020935d0b7e143c253834a81cb49ac48687cf03ed034e202886523f2034c2dc926b06422fda069cad303522b92055c31115d901465488a8f15322a141868a66805b008c0208051005a0214069801301ca527465180ab051d03960098741196a418c131823d2db5034e028802d010a1ed2055c23d0715021601180411986062c1688431010a1c2413d898c810b10c413b8298805b02940118041005a02ac042812700261d0465a906305f20ca2055c0850046010401680a50156286c0fd40ab802600b465a8741010a01440529063015619acb6d40ab81ca0a1a042c7b5005b014401180410b560f5c6618431294e00b4223808519924ad4a4d84dd0f3e00fc385820f031a1522042c051010a263438487b6810b004c011804100a210c43a1851d0e321d1c0168727198604040528549028a328c06981b6805b330c08794a700a210c4052849b07ae16ac0118041010a332495a949b09ba1d0cab1803f0a3a1c740848747086e070495687fd015602bc335802d11e2004c15785731589021601180410936330c08794a700a210c405283d70f021edc38487030cd6197c205898d0066147438c871d02121d1c95681c1010a02bc1db88f1055e04ea02dc2b70652405a028c0510406008c02082b3014a016c093d49d1436049c10f405b802632d43a0835d00b6418c1bf96da80b7004c56c8afb0fbe2abc53e8b3500b62c9c5758bed033e23e447f82c70596212c17341fb824e07ea159c20300a2098e072828e840701443da41f188ea44f2028c023008216ac1eb8cc300a206340f882b9199107c66618051031a0bb41eb802300821edc1019601293607c4a4e85c30591080e02882ed014a008c020815b291607c61f4826506fe0c6c19482b280a3330c011804100a2332495a862305e2062c13d40518026330c08780a500a2) (ReplayFast.packedGroup 6 0x2b820a0c03b161904363a08c1520a903fe05487890e62336a01dc02100761eb457840e78856566a030c03b00c21eb405e4061961a1a44580403b80422bc42d280e7074606ac1d68061034a0fc419480a301fe416401d8283054e406c378905081ff1b8418e81e281cf486405ec02115e101860108061010f0ca40d28af080c300845788cc907ae106405183ef2bd62b84b34808680770b9c348869318d100860d8816900c2491c1f0814f1fa600845528b030b7207743d180bd1576241447a882f160203fc53985c10076039c5c340ff80c22a940a78b03151a077455d8169248e3f4c0a08acf1c920b7c52b81c715c100860a8874900c22a945818a7300422aec7e9814f036229cc0308aa501fe2c040a08acf1c92295c0b48061248e06c40e38ae119623f4c724815f0d7e04340a5835a828306c40a783fd05b600240a041519606053c0308aa503ba2aec1fc8fd30b82070c3a9875115c2054402041b182d22c32054c59d0b3e336a030c169029e2c3403080a90283295c6148b048153018416d80a480c33f4c5678e49159e05a458683bd04be053c52b814114e616f40548ae103e6018455d4141879a05a458683bd029e3f4c26d832f15c22aec1b28141160505a60b483fd1fa6034c16a801282d33f4c2f78b0b02d22a320cfc751008105a60cf8579154a053c0b4419f833e1b841f0814f1fa60ff45868b01077a522414a88ff09ce48dc3e7802d0006101c009836515c1067e0d88fd315c20f840a7819f0bc6139c177847f1915067e0cf8a7283633f4c0cf81b107ea119453941b187c2053c7e984e7033e06c4009953b10ca47e493583d709b62fd20d8c2631fa5067e0a785bd03622b840cf8abb0db6102416b8acf06e20eec16680130c1a2a920cfc14f2d12067a0d8c14f1fa60ff4a7b80d30025067e2de83e1029e0fd416f8211033e06c4432920123f259bc0da9545076256ba0cfc14f06ba0db41ca8c60829f3f4c0a783290b824d141a583250a1d053e194822b15c252740a785c121d60d2c8af8012829f33c40a78065033d08ae7e983290b8208ac72482d305ab15a458242d38696004a115c3fd00122b3c52b83b90ea60f6c5868733125e39b458141b183620ca4a56961f07763182103d5ff008107ce18c8aa503e62b3a07fc3e101fe0b4a0f9cae1005242ea0b4c77f160504361b883bd1086010207fc35d105e04340f988f315c2594c55d409f8afe5cca01ec169002500b6724803c804b009419a809f214e0d0403d80d5005a03fc15c8fd2805b0e1c1c2802c835315a457b415587c20b4a012d0a7066a124c19a90a7057200920a6c2990a8500961a0807b06724f64115809f040e047c1ae836326ce4a140aa82d5004a1d240d48ecf071a50140a641a986522e6c5d481a90b7a4dd495c4363a68a3f4a19cc335013e429c1a0807b040e124c32882b905aa170c2a1857f0b8617447e942d5823e0d740aa832901fa150c2d685bf17362ea40d492b9100a214416a8332866b08c40c780a1031e429c38d8218865715a458d43238ad22c42190c7410f7d03863b18efb0001027e85383210926027c1a08207023e0d7419180e1029d0c8e1a08763013e429c19084931df64d14194800081c303840d443218682063c118964511a1027e853834108b20ae4118809e8637122c050431589960294011942d0082031433984e0862316949b981ab2b9201c49a440278f5e009a187c2610446072c1878109096a0172187c22305a20422087c5b9021d02de05b83b6822f0de408b42f9847a19d217ac5eb2f090bc644a920a85db072c1768c0d18990bb63498691180d0bae25592cf28ca06da0b1c1631ef90b9e66f869518e90b563a981a885a70eec256840685a33314004420f8a5a083a167d059270e418a163c48d0ce90ae615c847d08f6118c75b42b98a321204235918e856f322466c80d917e50ace73c81731f110a662bf88ce851f0dc421341e983d2452a145c5370a723f62143c5a30bb505fe2de96c682d3310c145817f02d2399a13dc58128e509962b4801284c70ff406941cb965215440e58265166e098c53f827b153a2bf213dc041165209ec2b48a6284f7098c53f8a1b04c629fca4e8aed07b6072c1328b370b464d74a4584eb01a2072c1318a7f0b822ca4590817d2132125c58b8565069502f61f080bc84cb099457e81cb04c629fc594945f11e647e42b48a6321d62bb47368b2084cb098c0d28a7e84c7072c132826314c609ec011804116520e3c59b859d2c925244576427b84c6298c13282db001109de28f811c84cb2b6c0e585a5245e298c131c5691651094e0299258843f0f7417741fb8de244b20ebc5e72c3907065bc87c9038204dc34a81ca839f1ebc777413f8046174c2df80408133093c04c405d80ba069409f83c903f6075c13281f11072073a0fdc05d03f604dc0d2813f135a07c20fdc05d03e2069409f80a5039f04240fd83e4834b069410f954b039e004c111c56901e5087e0208023034a0c3c084421d90c65a0a08bc023022e54440204201890e080210cc2310131083e23a886f0cb206fa053ce490027004c0534203802613e20fdc01317a907e60098e8283e3004c57541d780262b120e6c01309f5072e0098b328383004c58a41bf802615c20dbc0130a0506be00985008353004c660419f802633a20b2c013177d))) (q (ReplayFast.packedGroup 6 0x14142d0853506c642243bd907b068a4c4c0ac43638a6a50421a7d08b0a6e41fa151c55d0aa214d484187710eee1df4845908920f64a4c121819916b907867c8853920fd0666841907f006a39fc0c88402829b06147f64059a0fe00d618a82a320fa058401a8f910a72017402c90890112120c3bb90828113018c03f800701e6175c1e892e101110166151907d00b200d40a6807f27ee066a02ccd05006b0534151907d00c601fc0b080590906420c02e8637033207847b8803501061f4c3e692c7069e4e841b6419980b20a8c83e84831482420a02cc1610332063483d808900b21dec8444199829a018c0b08f71006a020c3e987d90f9a22940cc834f00b2422429793a1037d066603181611ee200d404187d3258e001c0a6807f1f22066429c94ed06c6419c26a8231271a3c4a02cc14d00fe1c5c151907d00b203cc3e992c70f9a001c031834f2c5614d402e83d10bad0d3e18c834f07f5027e04f851488071df483d43d186da0d8c31e864509aa421c8338f130e0650820a6c05d054641f484587712106120c29b80410b7e0532151c1610546422c29b8ee111061dd4452907b008206fc2a4852d031a3dc2151c07f085a1244324848d00ba142c01c806302c218ec20186691306020c84487d30e324b1c019840505460db4833863d210e26843a1868507a20d2499c44058a6a14e43b28f9106fe0d3cb5a440380fe10b4248864927f619bc844852b277621dc45281bf0ef614d429c907b2ad610061a28f9087f74adc83343f98a0a004a12cc259210e134c10143eb8e1e42320f4c1df0a7207a20b9ce7702e63e121f4c001030a05bc7384231846208cc079404b8b3a012a18dc31b01c104fe2d2813e826b13c409a43e580ba16fc020802314aa2bdc02e85bf0aa601021f1c71909bd06461ca819107ab3b3c02e43cd877e40e416f902c877f0c3c1ad9028877715fc28a43b98b7e567c2e942978b3e0a5a1d2c5bf1f1e0e921d8d18105be467a1d6c5bf074b0a642a2439f83762f621ced10505be443a1cbc30f22010e56069805c86f30df41bc8008871744f416f9148870b116432e41cd88b207320dfc459037d06de22c81b6835f11640d7437388b210e21b6c45908a9022622c808886cb1164227436388b21142010c47700410d6e23a8020869713cc010433989da008219ac56500410ca62398020864f11f401043258ab6008218ec55900410c562358020861f11a401042f988ce0082177c46300410bae230802085cf117c01042df88ba008216bc45b00410ace2408020851711ec01042238516088a0e0c68b038107160e282b281cb0f84072428984a20a2216ac5070879021eaa8808685a711c417542cd8b3e12a20a8c48902a102d637e80b4858f12c402e42c38a82148a100c61f0401092e1258b56857316949b9804924510ade30f8444854f11bc010429f8af2004a14ac567004109c629c85371f69098624482f8834309a43098291058620fc41e854b0f9a0682117c50500b908ae7d8853b222d088e7e4853b234107ce5488a8f1506470454541f18d0e16420f0c49101e61414a97413b82c201042ae812b83e2296c36285e9002604ac26287c90a0a0084275813b07ce15e45268a6507861a4c0f08326825704ec18c80130af206942d281f10ba2175c2d685bf0f5a01040ac8e890ec61d64483890b14921f448fd812b2cba3f545268a6514b60f0c34986c509aa25142ba853e83e304ec00981a50b4a29240e584c707d6293c52d8993008104ee0098579149a07cc16d81f114b61b1437081a507fa292c792838101d607440768f371e120dcc42a880f027507ce52881f114b606941df8a4b03e6088c39288f323f2262c9058b3c8447262c5cc41f394b616e40f885e901760f243e487ad0d1659b4777882d16e907c60e5822f14a5078e2ec935c839f168402e41c78042150c93984a6807b065401e41c5830a05bc73741bb8cb600820d8c2c701c105a627a802082bf168c02e4151847a1dba0a7c44b0041052e7bd902302ee3a8a0a0c1c50386248c00c8c40826f06941c841179016045c76f82691dd5045e133826d2155043e02e810d0b8216842ea86e1021e04342d09312821f0c3c3c381a50f690436284805c80cb2a4c54d80651515042614796ec81ff16bc2d840f389260ae401040e1891e2d6401040bd894e0082054c42f0041017605e805d022e02a205ec0e101e602f4130810f03e239a448288f50ad2581c0848315026d038608780bd04c207c41f48e69120a23d4a2f80f2817b16ac02e922f0153088c084405d80ba03cc00480a880bb03cc02e80a98ad2042202ed49100b9021e3dd800880c315bc010c0210b5202f41e48fd300c2021c011849d00820a7c9ae408785aa295a030c021017a3f4c0d2832901c216fc1a5403b8f5a32f41cb40218042021c05e81a514e601841e48fd300761ebc20c83ef15c2073c0d285a501d61ebc05482b71e1d02a63d78b03092e264c3668271288e0102030cfd300760f240e78aba80772c2c7e98061028202a401d80ff2d062b3a01dc8fb111a23cc0a080bd0bd202ec0d280610296167c25b8bf523f2480405480bd034a0ca401d806100521b84a81920f27d60344570810d0d7606ec55d414ba3f202f40d28bf324163362054c141017a02a42d2922f00260694194806114e62c148fa94f7092a) (q (ReplayFast.packedGroup 6 0xd9630d861f0c420ca411a90ed231646ac86383650fdd0bae75182eb22790ca6334861d0c3e0ca4012839d004a187c33483d11d3e0b7c75043d18cd2187430f877b06510d660308358878f01840e8439d80420c543bd91348733444c16f9106872f446416f910a86cb0114404433f867e0c540109174867f3afc16f8eb286530ca475882df1d790ca618a802122e1089690487b3044a0e8c928428787e2104c9049250806f0a1c3d94035866a29e2012c33f0c3e00d411e8ea70cd2199c30d8621004a0ca48b6909f006e1b6440987cd121e48248b7433f804a186c30f823d006a0cfc75686690cce072c37392091d5d0cfe3348314865308cc86d823d062a3a1a01ac6690042009411e86210c36187430283291d023af475c804500690ca633482de806b1b64295881b10f200d421d416982d23aa418a916882d3008416f8eb480b305a48bc40258c4219a40124035894a08cc11e80590c42199c334850f000e0ca412f952110261f3401a9209067d00d630f8034867f0cfc75a8e8b1f423b1219fc2eb06ca243c8714329894a143c30d8169086212945bc42f98b9a0cfa0b4d19105d63b0a02cc667039619a41a58169161e186c30f84eb00ba168402c42d786520b5c17c8eac865345b41948eb882ff0f040bf436585d60ca48c94363937a1f5c436436183663f2a1a7c67501790c0e8b783151d5d0bee17d830f05663ae217dcec9062a466a05bc0b70b210bde17b8eb905be3ab217bc021062a45b2179d1b7061e4642176c28122fd02ce17680b2854715f42bf82a285cb0bac75242a3a62e150a140c35b05be466a135c56914f10966095805c84431c64b49420d84a20fd485d85fc84170fc412883c72442278cb1c96bd24aa0a0417d87e6840718d40e541ed873a0d6c1cb41e187464fd20ecc50b00b903060608a54839b03f4ae74111822214ec29b8fc6835f06bc29d85371ded06be7a685391df106661258c2506c230620bdc17b1e9e0bbc7a3417b85160c3c7a2416582ca3cfc1ad8f4682cb0b7c1878f4082bb3b341878ebe810b496c042971682a3054477482df1dcd0546187835b1dc905363ad8050824b3d2c7aa82e71e8501b6390875e806b00d419382a71d1d00d674980212205009601281d9006a08f41198089024a053418a8021222e01b486891010c3a190c9a794bd22323b8c889870f242e17c40a89111022e184c0f6867910e6204c3a6826a829b022419a8e851d223a6c110876d1d1e3a7474c861f269e52f438792171cb63a5c2f8814d1d2a054626093be829b191403781d90c2607b433c88130f9a0bdc3a6820c824b022401281d90c92082c0928e851d223a54037864505be184c747934f297a396c74b81ed0cf2204c3e682f7041a1c4c18c8760824b192418a80212202057438791188113022474983152219022617783271d2100d601a8191014100d601a8327062a44343b79118806b3a44177803480db44543b69116806b3a4c3b78e9c804b009473f8035062a41fa01ac0251cfe053401a405984f6132201ac0251cfe41fc036908300b200d4241808900b900d60128e7f20fe00d4009822f091903a602e87c9001101b632a80251cfe41fc079803507f20172012c025033201b40a880e9090e420c3bb877121124fdc845406d804a059483d402582a203a42439083080601b47c8815101d241fc2439083024a001c0c880250026419c252806f04b21ddc844877121160d1499c406d82a203a483f8487210618dc0268059024a001c6da806d19f61ddc8468883211222940df877d0ee241ec84588c9263e4fdc84284a51ee21bbc10185270a521342074d07d00b20494003815120fe122c0bd80e9210e134c1b2887f117207840d790890eda10cc845908d073242120d7c1e120fe0544092848b02f6016400380e9210e134c1b28881113618740d786e10dca4a8484690850be21e4c35a84a5039906be0928007035e05420f0c151024a01647f680970bca41ec0c380130082063e172805c81d30544092848b1fda03a404b85e50cd241ec0c387750ef6004c8459089211a1c641f182f30d06169c39e40e9a0fe0544092848b02f641f402c8007285e421407490890ef61db4219907b211621c49f892c720ce01bc1b640e9824a0544074848a82f7190431e86452116421c833823527e241ec3bd908901d3505c84640e3815a4ab407180e8824b05442449083080605440c8805d0a0a004c0bd8f7100920864833812502f63dc40a884892106063c3bb8771211a422484593390606421c44b86e3210905ee0a8819100ba14140bd8012831f05440c8805d0a0a004c0c781999ee205ee0bd8fec831f054483f818f0632064424490830c6e012410c906700de509c1b6412582a241fc03784892106121483e860b0c6e0e14a3e88c11ee21f3496392b706da0c6409285352a563e420c7c5370a7210048454151a0fe0c3c84182ef000e0fac83f82ef000e0c3c841908d031e054483d418fa0fe0c3c84182df20fa187c9398775211505960c38fec80b314d418e855d00b2420c15187710eee1df4845908920f605940c8929320ce2e3c00984a50a0a001c83f806f04b1059602c855d0aa206640b240598aba154402c802302c9016618e8363069e078432480591cfe025c0c7848920f6175c3bd908913421ea49504363869e078418e855d0026) (ReplayFast.packedGroup 6 0x1742bc802d0b3e3b3c080926306ba131c0e585e901765a0c47d888d059a4b5c5724143950229bc0e98a6c82831ce49a9408d87920232097d40703c90496733817502e502ae2bc800280cf4abcabb850f015e1c8c2c883b30a861d6c38a80ab0ec21c7c03340c7a66e047413b80f90a8e5e3403340a7830a01fc0c48172811b1f1c7d188ab018e03dc99b802f02860412043c51f0a29017e02f80870f6600240a2819b0a92025c11393ec810f0df43d9405f80ba05141dc400980ba04fc0a080a7028a43ac2e6812f03221454724851f01960024043895d211e143c0de83cd086e0234b55805f073e079c092830f06c1017e1e6805f0ef60ec202fc38b1f763cd40d9805e837b19d41bf802502f104fe09f805c828305040c1c5d700b905e606982c10cd905060a2814103360a8c0aad35d00b9052e19382ef054e3a9a0a4d143040244d20a0c14107de064493d414182820b443da4141828a0eb2097c14506f2066a069c675004a49ca053c05d072a164c02e8e490e8100b601680a715a100b6588802d00ba034c132402d805a0c8c009402d96220b6c0168a7500ba04bc571859306fa2c643a094030782415c47991f9014a070435d8bab2a8904be0168a75025e5ab458c412f80ba1eb409f402d805a0694579402d805a01040968105005b029c56883fd00ba5274571835f025e2c640a08013005a0522097d49d15c6029c568805d025e178c55e40a780ba0c8c053414994365b9c0a4412f80ba087c09781cb175a2a9a0a0c4bf162104de7e7853b236904c6098805d01a60502098c023008204c45598137079632b402e413180460104555814b14d204c45509491028305045554131a7d64994098414baa9605062b48a4c826f01741ec83f307de29a455085bd0ea604843d687a31566241447a8aab026301742b49207149a392454f412191da0172011c55d0046293208dc05d0a12046c00987af03b20c944768040823701743d7813e8227022c098410f87da125c16e4109a0de02f207dd14d05ca44fa065c7ad01a5029672480a4816f507c012881880cf02dc0f8406580ba392400981a504d6017403284c707e20b1c23681cb019617a405d920b120a222c0338ae3059a2bba033c05d00ca131c0e580cb2416241c42885a505120fc4724801306d21d4c09082f12cc60cca032c0cb0b72019c02e8e490026069407d83e70ea601943d38a791582242c09084ae8207222c16640fb80ca215c57340cb80ba392403dc32b0025019e02e8e49002601ec195805d1c92004c366806680f71b0402e8ecf0226046c2f485a50512240a033c5691581016e02e8e490026016c0e48af700cb0174724826480b701747248013003209aa018c2710455006602e8019034a00c478b8008806300642d49313003200c426c81790a0a1424261834e806300640bc85790b8216a40d283a3074e0ea49a483d7079e576c0e1805b019610dc0a081a302065a2c07d84bb07121294070964f055a043c08492cd2ca2181401880c125e2052a018d0f9219e43dc0188e8c80b70e8c1e785c10306070a00cc1a50032017401685a500b5006602e806500ce044c17483cf09b2004c0d2813702aa06f419785dd003251a4a46828f200a3e1454487a5065a0a6c8104019865e069400c807b03e60a3c781900505222a120f9c1a50212403a0dec155026e05e4032806702360f3c26c8013034a06f480781891ce9055609b817900ca019c08d83cf09b2004c0d282eb037a0bb209bc06505d204da0a4cb0f16320cdc55e40658292019400981a507260ca480741498292004c0d2805d0b4a2a3c5458a8706d605540818a89037a0f4c19781ab150a040415d81cb175a074c54d41bdad964cc450f4155834a01940a480c9294e05520ccd6d5033105560098a8315362a3c5458a8706d605520a4c49b00ca004c0d28741072628ec35640ef8b4a0ebc1d481bd03550196175805d002606940a496cb0bc601940778177864a010202cc2d700b103be0d2814905d60c1c02e96cb02f2178c032949d0712041c3a092f101dd01962d2817706020194020417783e6072a0a4c2eb00ba05241cc81830b4a55cc0d18179002606941c9817687330bac02e85a5269206acacd95768653069451d41498b4a17042af41418b4a170406584370972040c07b814916a605020c1c05d26e603dc0c1832906cb28dc02e432980ba4dcc24d929d034a358c02e8179017a01740bc849085db061c1764183a68a01720bcc17900e620a4ae9937282f31704a3481c300e20e8caeb417782ee060c0bc8e6082ef3a340bb8f7685d70bac02e42ed830a3a32175c579034a00b400982938ad22a4a143c7050a1d089614082ed061e45b2077c2eb229100de0be912c804b009401b86690cce072c077861f0c3a0e5c373926d22c61dec8ef40378cd2199c1948235004a188430f861b0c3a0a1c14982250cd2199c30d8621004a017414380370527144c19a8aaa850f19a433381cb01de0ca411a861f0c36187412f86930525089602e9209044a05f414342938396017419a8b2b0f5a4824112824d050f537c1cc40ef8cd2186c30e8287234e0b7c07742878cd2199c30d861f004a0ca411a8293050e48240be91a505be4612149c4310cd2186c30f80250526451416f913a8527199c30d8329046a1ecc1b290ed224e0a34149933f23a9)))) (q (q (ReplayFast.packedGroup 6 0x9c60928201029242a40c487370eee42ba0a4c125085a064413881490536062439b82a38eee452214dc125032240740268015212619cc07a8f3325823ee2138c201024a01343be903904e2002400a9093013a19cc07a8f4700ea3f240d990e505230c7c5e942718efa08040928191011e0624138873703160c4c8cf8f7f05c25d3a147c5490c920494164401d803a0a2c147401d803a0bbc153916a803b0a448bb4015802a007404e4299861e44d2148c2df231d0a3e187835b22d10a261a581ca850700b40e584f115e909f609280d30a85029e0698548810f021c17780a6810f44dc16f914080bb021c02e426384c60172065c0cb00b90296052805c84f70be402e427987720172138c3a500b909461dd805c849f171c02e409f813e0172013c02700b9092e28a805c848f127c02e403b8076017209dc13b00b908fe15c805c81ab035402e422b86220172114ca9d00b9087e1c7805c842b4ca402e41e383c60172105c29900b907e613d805c83eb17bc02e41f386020172083c10700b907c6197805c83d30e8402e41e5a92601720e3c4c700b906f6506805c835b0e6c02e4199860a01720c4c27d00b9061e609805c8303284402e417faece01720bace4900b905ce5d6805c82d7136402e41538bd201720a1d30300b904f69ab805c825751a402e4127a6e60172092c5bf00b9040e3d4805c81fb170402e40fb8f5e017207cc7ad00b903be2e9805c8193174402e40c78b9e0172061c5cb00b902e62d2805c814f0a9c89a401b8036017203ecfcd1faa3ed40fc8ef880ef01742c685830b12163c2e9853305f2076403b957300fa03b43c086bb014d01f602e83af0b1e16342c485830ba60be40ec8785076a1e0c15582b124da113203bc05d00fa160c0d581ad009e16242c7858d0ba60be40ec85330f02031407780b900ee249cb4c820a817301742c1858f0b1a16242e982f903b21e043d9805d0b0616242c7858d0ba60be40d581ad009e031407781d901da029403e853301860ed43c183af0f020a0c39c80b90702262c3b080c7008205f413c40b98f0201940e5802d14ce2a1c54d817f1509029e0be8b791c8501f61d7927b00ef01743c085890b06174c2c7858d05f207643d9401f80ba16941e981ab00ba029c05c83d304a2007c1fa928f0fe9007e02e807d014a040c1c9832f003e02e49a0800b27b2061c02e8651014a15e403b8012814f017403e80a502060e4c197801f01724d041e995d700160ecc3c083af116a029c1aa80cd27b2004ca4d81428173017405285fb0379007e02e83d30b4a06ac02e80a50bf6017400f87f4814f09441db80c32535007e02e807d0016040c05283d3002e007cb22851f01f203dc05c93d907ea083406197530686029c94d40b980ba16fc328854c814f017405280cd014e004a03ec05d00160854109821103ea040c05283d304a20cbc0a9838d00fa0664064858b0b1a0edc15280b90a3e03f4290876900ed032602e800b07a6084419781030426066406487630b7e02942d296330a89032602e80a5071a054c1e985a52c660174426807680fb017405281f507a609441d583b30bfa06f203bc1730081002e02e80a5053e0174052800b02060e34092832f00ee06040ba85fb250901de02e80fb014a002c081838d02a604941e9832f019204ac9b3816b00ee311453394f7151101de02e832f001602940ac9367067a049403b928501ee09dc09e807c8193040c06487b281f70174052800b02060e3409280c9048e03ec3358189024e06020c4c05d014a002c081838d024a07d40a99337025503ee02e8103024a002c0528153071a06f41238025047e07d4197812b02b201dc2df940d04ee071c157870301f505d6365818902ea39ca0e9d35f00b901f602e80a5065e169403e82af02b250d42df859083330174052829e830f0664125412580ba049419783d30b4a06b4b1282af03a615e4064800b020602940f29527046e061a0f2c05d2d32271c37f85d683a70174092800b020602941978389030f054c0c3412580ba002c09280a50b7e06f402482770a8906f602e83d326bd049602e80a507a60cbc2d28a192b9d032602e800b014a0cbc06481252b9e03dc661412580ba0cbc4b181bd03a616fc12780a5024a5d143584125849e024402e85bf0f0202942d2812483a7017405295c50d3a14520dec05d014a040c1c6815312c6004c197804102b21d8c0b940c9819201720c3c04102b21d8c0f441738ea217247df412584521acc35b40c9814a002c081838d02a6258c0098781065e169406485bf04521accaa140c980ba02940ac812a8017017400586a1014a550a005c05d07a6169400581aa817b124405e40a7814e04ac0c3812481574a0402e400b8156017400580c9250105ae128929724a9002e02e80a502060e4c005412b82e6029c735400b80ba0f4c2d281ad018a09441fa80a50556002c1a883b30419040e02e83d304a23b3c1f884c724c615e4a0e8103131604ac990926d25ea32fc141412b80ba131c1e983f1283a15e41288103131614c42f480c924c602940958ecf065e086419d948702874bc40b58daa82070174931835d07e2507476781010af20294095832f005a050c0818aef08222b72081c05d065e3b3c08083f1283a498c1ae8579005a050c26381cb0bd202ec0de8acb27d624140818ad2837b) (q (ReplayFast.packedGroup 6 0x1ce0ec815b024a02843ee810d042601cc4e382af03c2094416485490da21c1c04b82fd03b61b3c3a0811280d7056c086801309d600b403580870236072455c810f15e9021e086815b04d6004a035c10d005a02e40ad801303b201ac5358a7701b229c407d806502a60f241ea80a3083229b4027835d07de1b3453782cb026601040928277010e041c53c80b1015240ba06cc06b14ee29ac086802d02b6004c1ee90ad03ba24144868a6911ea1f3c0b98a171502299c536859f077a263c06e95a880d70434016811b01c201ac06c815b03b20f1a06cc10d005a046c070815b0026540c900813110ca1f8a035c06b02e6540c9008865021a056c00982e30c9d01ae0b9811b021a056c009814901b201aa070c4eb1572075457a4045808a0382093c12506e902ae1f281c906c500be0ad83930cd60e3405580fd07ee576c0e18341028e056c093823f2b3600bc12140ab808205a437f815b072605ac1d3838d0b66049c24d80ab0cd6076437092f1237a189c09881971eaa3d447688f2d05a6099c7a192b31e45065e2ae81d082d307640c141658b3e166c59540158fba00520afc04304a603ca0adc13f01f60e520a6c7630c9a1d7c3908350829702e40f9414987da2bd459181c906e2493458d413b8232053453b81490026052c275813b040e057c0aa413b8232053453b81490026052c0af84eb0392055409d8282829b04640a48013029613ac11481990082154c58d4119823200b20a5c4eb029a00b408c814b02b62ff4275816501720554103415b8172052c0b2802d023213ac5918a770b3e05a4141815b02aa01020b4c91304aa23fa0a5c4eb034a052a0b2c165034a13ac0a58165805a0464275814900262c8c53b859f01720554020815b03922bd20adc065045a2b4a0a6c1390025052e3d981bc829313ac09cc0d50209046627881ca822f0a2452d40f786de033c0934037821a15e4a6f803680ab08d413982ae805f03dc02a802e81eb5b8c950409d82c205642e4819f02fa3f8202cc7511745011e00b8047047d015e04e82fb00b2014ea2c805300ad036e14281170261027617b82fb269e3e740934097acc25e04b3082b506ad025604a8ebf05de3b1a04ac327062a4662049c07528ad023e049808f23aa1bac8934093a392023e04786e303f5023e8e686e72241015e02b81268043008416f8302810f09ec077408599860dbc35d406b94d62ae45648ac107be0a72034ca272585006e00d801300860074050823d010e0a541b88af680bb0ce4016401b80260c940208125008a010c00e80a1004a03242bf801b030603ec9394045a546022c0794043829605a2010c30300423aea01ac12503120012013c027001a04940c48027035a0644076817d014a1aec0e091c30efa456a019c097011e00cca488068806752441f8954b006658ba006c097024a122410585450a860514ade4005832200d41ca8009024a06b400285492c260b2401980a7001a010c0e5804524c605f40dd877b239501160e581d70262089434983351655010e02182df2271010e1738298806b04e4039818b01aa049c21b850e80671d2c125400d809a111c5b4820100121d6c4d78050800b00140498097001200341ca83870402111c5b4814c801b00340c583d507290036002800d012e002404985490eb602940ba8204801b00140068387072900360068005012e14d40b080330a92062c022803522e61dc48b5403586b6183a019c005001a090404b81ed001204949958651072a06b41278f2524c64bc43a081310ec245c485782690a7a0a02006c005001a093c1ca400d800a025c012866d01a617cc11e823b024a0e540d680850e7a00343ba92f10715003697891b2800b003400280d4802b00cc06d8118801b00540c880732d56023c03a948b0012003414783cd02ca3f240d98034801b19541df8165001a0d6c7e1829121b500361ad9134800b00140248047024d001600a81910a6a058404e8489001a062c022806b22d640e47bf852d008606fc45188b925320dcc30c805d21523fd416d800480d7058429a8191002a062c3be8045a26a450c1078f78801b02742448191032e00349a180450546450a02ec05d22d618548cf405d8c1618248b840458efa09c2006c09d09120644a308015013a03d402e85e704f215240ec8191001a1df43bb914911924514a0290d70c723ee4302831926c249b43e691471182011202ec05d012a092c2c682790a9206440cb81d9024a06242448563044e095c1a4806b0c5e1e5c35d89570f6501ae1848794808b1b8c1c2400d8c0a049404e819103b2062400a84890a6a05848b591431f920524872806b063e00347fb82090c7e0a3499f919c801b011481c8821104a4a5418b952103de4dac006825f05b6467c0d9874102b63d1a0a4c1910912450c13c805d012a092c2c68549032e158c113834d04ae0d243bd919f0b321e5207ac05d012a092c28e858d0a92076400a8489032203d40a4916b22863f2430c804503c643942b18227069a095c3dc82718ef6467a0f1c06b063e078c7fb82090c7e0a34076919c83c7208494a81ef26d60b6c3a1919e829309e42a481910efa1ddc8a480cb11c903d6244819128c1005602680150c5a05fc0f14015824a01340c8807f029242447f9827100120054849809d0ac219cc07a80751f2e41b4148c1b30521) (ReplayFast.packedGroup 6 0xdc06180b700ea006404587090472001c266805701120334134802280eb02dc0618125008202241578325040500de0c1801724120abc01b40118022042a039c0270a7204da02ec12501fa1fb2008c16f0021011609d857907ca03f40e48a7701ca29a2015c1cb01fa03ac076877303a2080c795401ba5e2146a007c00f015200f2007c763000a056402e8fd51f6a006c252800f008a3ed47ea800f00321b841fe81b70cd62274422802b051a0b12007c1cb0dea1bb43798fd91fc24eb4007405d800a05643b18fb5007a005c02e822f00e63f640e586f10dd6009c0078fe101f25a62039c48907d10176030803c803700140ac876300363ed47ea8fd90dea072c0e3802b9fb203ac03e401b8ec600140ac8fd5003600ac335804580ce3f32015c00502b21d8c0e5802701f23ed437686f31fc202d4007401b8ec600140ac8fd50276006601581c700360f3c1eb808b003201d402e815b002e0e4c51f874103ce454a00dc15b00ea028400c8017008a006c0af807280eb052c020815b003204b2037ca4b14ce07245454019810e07d400c804102b6299c5258a8b118e2a6a003d41b000d01ae00b821480570064015815b0026005c03b4063824a48f201ac017030603ec0e480b9006900ae00b818303d203ec045801702b60dec525813114ce2a2c0158a84809b2b0415d8af6809303b493783f5078900e601c804d0242025a01cc039004e01240318161014208f4035816702da3dba035c163204d018e0c18017009a00e400680a1047a018a024c039001a0124050823d0306005c026806381460a7c0608396809300e400680a1047a009411d804903065d140498017009a009c09580a300c605e42d740638146409c8a690d9227e43fc84e8f3d03965d940d982bd14e1013609f803900c60284026823d00de018c04f806700d501be8cc828b2345013601c804d013601d4050940d04020902035c06300821084192811680c704fc01c804d2e8a026c05080170286130c0a9816b07460e9ca8f80ed006d00e604a803902ba0acc18a91a2807300e400b80270a72029c020403d800a096201cc017014e034c09b8040804f009c7ed80b11fae0044117801701a600e2013c0b11fae0044117830f1f9d00460318f69007a39cc0088fdb01623f5c01384851f8a1df47e0800d002621bc43892c71f9e18dc2ae877106da3fa403793f11f59018e01e8e73001a004c02480631f4a009c0588fd71f9e12147e280111fb61df42b48fc104323eb47db806f0c01018e0088fdb007a39cc0318fe708361df47e0406380221ddc7ed403d80fe00f40088fdb00fe02f4a9787771fcd009e058806b1fad00460588fd7002e00440134039819e3f3a013ce7301623f5c00b850f09063f1401c8fcf00c6009c7f1863d015e198c05980c901063f9c3e992c71dc20db47f48535276d02be0588fd7002e143c73980af01623f5c7e7801701923f9c9fd80cf9fd2152429b8040819302c47eb8fcf00c6120c4c18fc4804f3edc73980b3002602c47eb84831f8a00e47e780631306020c7f387d50fa64a549638ee11fd2009c7ef8611145607f47d28f69061603a44d040b3815e39ca058c4eb030502be0c28f8c814b02940c1409d809e039c106825c8063028404b823d046a00c4904809d07e2596a04ec031015e096402080972412034c04e40318142025c11d8069008205dc06980130062030410183d3019a4a6a057c0a1012e009411e806902f102a62e48040814b010404b817f211e07fc1928041053e296c0a791ab029e42cc776826f1499025e00e8040804f19f4013401d864a07b400e8017020a0964046c29f0181019e045814f0081017eb22804102ae01460cb81ae80870d5c99e84a1025d00d61f280c88067123402140278c460f8a008c4890a1d00361ca8005820a05d4002815b001a029c13e820b011a143a006c00502b60034013801106fa0e0c0c781250172054c1e48139027e02942078066804f04541ea4011800a009c324815b043e063c008814101ea02940594027814a0014008815b0cde17ac006819b028a087c0c7814101ea1d84059401182b6063c10f8011014a1aea008c0a5000a056c0c7800d033a004428e82d902a6056c02780cf0346096c41c80ec80230354002815b001a067404b812502a6013c9578010800b01440ad800500a20f2405280b902b600d4abb8153015e0f540c581910c6605d404b812500661d141f880268067087c0ad805f028a00ca028c0b1032a014410f837d01520e1c1c1835d005a05940808a8715364b5c54440b180a206341ea40a9817a087c02883830e82073c0aa818f02b6423c0ff940d0396036c0dd92f1062a3b2a028c1750336067404b821f024a1d040a98139014a045495780110586014204bc58300aa0552045c08b0aa22c6a045c041010f005c06a407180e2038a03bc55d01aa0102039c2b7034d01ae2878017802e04340ec815b0032069403583650e1e01cc03b807301fa0fdc0e18341017a41bc1214077871a5bf405e407382120922035c22b009230bcba2812a80ab0ea403b401780aa005c05e870f03b2015400b833e80ab04340ec8106802f005c0ad81d9014201ac086828700a9005e0ec810d0116056c0ec810d002605dc035815b03b2028413981ed0fba01cc04d95c9002e054409382110d7a04c44e3826d0449))) (q (ReplayFast.packedGroup 6 0x2e008800b0006001c0e58001005a054c03280bb14da29dc10e82cc801706940014001800e000c00280130ad2000407c8b2a800300040f24003800e000c00681a90025002600881cb0d8a000c003802d0dee04d432b82bf108a221a001c0030012008c1f080188013004400381cb005a002c004813123822c6a004c011001600245738781000e098c00983710396091c53c81c90db6006c5604003802200240e583fd057a04c4001878100162b9c00d804c800700440e582bd0262001c1fe802d00461ecc348801500061cc400b8011000e098c00981cb07fa0af4098801500061ecc15d81c9003a006c0078a6a8007004400381cb009a000c549401ba176007a00ac0110012072c003833111e647e4b1e8ae480130044005802107b6001c131801306e2072c0048131042e07dc43588e10276093437c40098016006c020800704c6004c00a80088047002c59540218022001c1318013002a00b40e586950262002c00d80410013002453c401b800e098c09640198022001c131801306e2072c14b802c8017098c005400fa93a064a005c00704c9002600883d302d603140e9804f03e21b0c05f817d01da01c40e240078002004400383fd039e062407787b300360d62003c0010312001c18e8040800f073c007800700162bdc004829514a9002e00c800b0081006601e818f00c1003e1178154800f001c0d2800d001e295414a8af6801f00040c44007800e003c008841e801f00440e58005001e063c0be80ed0376008c008827d014e00640129367039a111c010402381d60f1c7a940078af2003400080230076001a011c0010022073c011822f02aa031c00787b2804700040e78029000e0f540a9800f007a013c0118591255e07e2011c2771e4a0a4a007c19f001d006600c8674803b01540c0401b819604fa00bc011059d00560e494f680230004035400783522952000c0070002002e2ae803c800f04940204001824a04140928041001600041f2800700260a7c0fa804a800f006c0058001002e0fb40038125008203f409180152a7247ec485801102b21d8c07f81de8037002c013801a802300642d694632b46004200dc001002e002c00381250082006c00a801303ea007401b831c803b049479d933b05ea239200dc12500350006092801d0ec601043a8802f000100760058125008200bcaff8023005e00ac024801700160fb400385ad2a8a242c8fd81b5023e00741088a4a805f002c0928041002a0142015c00b004f049402080fd03a20054aff402380160124ae1801700160fb400381250082555c0dc8015023e004c015829f01820074108821b01e228fc794401d824a010a00bc0fd01d6005c15496bd25ba0a84152868d0afa48a200bc017024a03f427e80d10016001c0208357003a005413f9545121647ecb2e8a52803b0494068801b80160fb402083672a05005e09280fd09fa5af407580070ec60bd41fa8017003a4cf425095dd00da192400d9685040a0914b12816a803703f43a480d10036002a00ec1250ec603f4075874901a2002c108801b80de425200bc0fd01d604943b183f50552053200ac1c907c9004600c821107ea049407e91d106a613f41a3400b824a010407e855d1491001e092800b0082004400386e1002e0064033812501fa08c403a86bf002a011c11b823d240a01a400e817b01be4eac02b40158066014c0794007824a03f409e87b30a1e029401c82610cea08cc27e80068023049407e8423002200540618031006500560088183197a050a008c0170206060a005c00b0022005c00c866b024a1794079871b2ac61894224809101e200ba008c00b002a004409e849b2ac61792008c00b045e00441eb83d30d7500462be800b045e02140618015024a01040b580112bd633240f5949b09ba00fc0394011809e049402091bd113e1ce43af801106ee4cdc00d4015801604940208393002a030c11795eb00b6227c39c8080802b002c1c983cf02d6558c1c8812501fa04f40d8831b2c2e026421893f90046017a008c125008203f40ac8763004e15ac2e4808c8017002c07e812502b2010400883770965004600580110afa049407e8a2726b24cdc1b7818700b9004600580110afa049407e8a2726b205641a284fd06ba01042c38585018604f400c866b06ee1d0499b83ff06de017416a801506424bc401a827503a2012c02c8f62806b049402080fd006a5b740554011ae0207aa005c35d024a010407e85870afa002c117843f09921334066801100c61ecc66183d72e02263451a811d071a0e4c110926f25ba599c3968111005601140e54063824a010407e810300c609d40258125008215445d0404bada229740258a6480a3154452e4011830e002e00981250082002c00b80c3002212240399407011e072a005c00b00320e4c09d805b2e021ecc825400b8016049402080fd00ee01e409e866b0e2201f41d387c300a101f609280fd0b1215f40d5816b013a014203cc41d0bc901de0058013024a010407e838d2e02172409287630082009c3d9866b0446067c03e400b81fa15f407592dd2d7a48a495680ad266201e407b800b07a60bfca934051a7264ec40284075864a004a02bc4a50af2015c098807504d20a2c88740758516466a02bc12921c606841794049824a067a01bc66b0031008e02482ae800f049402085870afa) (q (ReplayFast.packedGroup 1 0x1c001800500f50006008800b0b7a001c01680010b3e072c3488003000a004c2ae8119092e1b14905830d02e2251448480d707861f2c470800909c5) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40251 : (runProg 6 (evenMask 217) (s40251,get4 s40251 0) p40251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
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
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h44 h60 h63 h64 h72 h78 h80 h88 h99 h103 h106 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s40251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R (R Z7410 u64 64) u80 80),(R u1 Z3 1)⟩,⟨Z932,Z4506,Z932,Z932⟩,⟨Z1620,(R Z5313 u20 20),Z1620,Z1620⟩,⟨(R u113 Z2519 113),Z6516,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3645,(R Z7504 u88 88),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1142 u88 88),(R (R Z4782 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u44 Z1838 44),Z5526,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2714 113),(R Z6797 u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z3880,(R (R Z7643 u88 88) u99 99),Z459⟩,⟨Z1348,(R (R Z4859 u8 8) u72 72),Z1348,Z1348⟩,⟨(R Z2055 u8 8),(R Z5838 u106 106),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2869,(R (R Z7070 u80 80) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u44 Z581 44),Z4194,Z7756,(R u44 Z581 44)⟩,⟨Z1450,Z4975,Z1450,Z1450⟩,⟨(R u109 Z2315 109),Z6244,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7285,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3500,(R Z7440 u80 80),(R u65 Z26 65)⟩,⟨Z983,Z4568,Z983,Z983⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5347 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6584 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3719,Z7523,(R Z192 u72 72)⟩,⟨Z1186,(R (R Z4801 u8 8) u72 72),Z1186,Z1186⟩,⟨(R u109 Z1917 109),Z5588,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2764,(R Z6830 u99 99),Z2764,Z2764⟩⟩,⟨⟨Z518,(R (R Z3992 u8 8) u72 72),(R (R Z7677 u64 64) u88 88),Z518⟩,⟨Z1369,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1369,Z1369⟩,⟨(R u109 Z2128 109),Z6008,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),Z7091,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4274 u20 20),(R Z7785 u99 99),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5005 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2357 109),(R (R Z6316 u80 80) u99 99),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7317,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,(R (R (R Z7460 u64 64) u80 80) u99 99),(R u1 Z43 1)⟩,⟨(R Z1037 u88 88),Z4676,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1759 u106 106),(R Z5380 u20 20),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2589 49),Z6673,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3793,Z7552,(R Z270 u8 8)⟩,⟨(R Z1223 u20 20),(R (R (R Z4819 u8 8) u72 72) u106 106),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1962,Z5667,Z1962,Z1962⟩,⟨Z2787,Z6857,Z2787,Z2787⟩⟩,⟨⟨Z546,(R (R Z4014 u8 8) u72 72),(R Z7697 u99 99),Z546⟩,⟨Z1394,Z4927,Z1394,Z1394⟩,⟨Z2231,Z6084,Z2231,Z2231⟩,⟨(R (R Z2995 u106 106) u124 124),Z7131,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4334,(R Z7817 u64 64),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1507 29),(R Z5038 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),Z6380,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3321,(R Z7352 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R Z7486 u80 80),(R u1 Z91 1)⟩,⟨Z1096,(R (R Z4746 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1822,Z5433,Z1822,Z1822⟩,⟨Z2661,(R Z6752 u88 88),Z2661,Z2661⟩⟩,⟨⟨Z340,Z3829,(R Z7596 u64 64),Z340⟩,⟨Z1321,(R (R Z4839 u8 8) u72 72),Z1321,Z1321⟩,⟨Z1996,(R Z5762 u103 103),Z1996,Z1996⟩,⟨Z2840,Z6951,Z2840,Z2840⟩⟩,⟨⟨Z565,(R (R Z4035 u8 8) u72 72),Z7727,Z565⟩,⟨Z1416,(R Z4947 u20 20),Z1416,Z1416⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6156,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7169 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4406,(R Z7851 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5212,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2495 49),(R Z6448 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3368,Z7393,Z3368,Z3368⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3465,(R Z7420 u80 80),(R u1 Z7 1)⟩,⟨(R Z957 u20 20),(R Z4526 u106 106),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1630 u64 64),(R (R Z5319 u20 20) u103 103),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2524 49),Z6528,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3671,(R Z7509 u88 88),(R (R Z166 u8 8) u20 20)⟩,⟨Z1146,(R (R (R Z4787 u8 8) u20 20) u72 72),Z1146,Z1146⟩,⟨Z1863,Z5542,Z1863,Z1863⟩,⟨Z2731,(R Z6809 u99 99),Z2731,Z2731⟩⟩,⟨⟨(R Z482 u14 14),Z3884,(R Z7649 u88 88),(R Z482 u14 14)⟩,⟨Z1352,(R (R Z4863 u8 8) u72 72),Z1352,Z1352⟩,⟨Z2070,(R Z5906 u88 88),Z2070,Z2070⟩,⟨Z2877,(R Z7078 u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u44 Z585 44),Z4210,Z7761,(R u44 Z585 44)⟩,⟨Z1460,(R Z4984 u106 106),Z1460,Z1460⟩,⟨(R u109 Z2320 109),(R Z6260 u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7303 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R (R Z7444 u80 80) u99 99),(R u65 Z30 65)⟩,⟨Z988,(R Z4591 u103 103),Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5357 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z6600 u64 64) u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3735,(R Z7533 u99 99),(R u1 Z206 1)⟩,⟨Z1193,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1193,Z1193⟩,⟨Z1936,Z5606,Z1936,Z1936⟩,⟨Z2773,Z6840,Z2773,Z2773⟩⟩,⟨⟨Z529,(R (R Z3998 u8 8) u72 72),(R Z7682 u88 88),Z529⟩,⟨Z1376,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1376,Z1376⟩,⟨(R u44 Z2149 44),Z6024,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u60 Z2947 60),(R Z7107 u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z4282 u20 20) u103 103),(R Z7789 u99 99),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1488 93),(R Z5014 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6336 u80 80),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3304,(R Z7323 u99 99),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,(R Z7466 u80 80),(R u65 Z63 65)⟩,⟨(R Z1041 u88 88),(R (R Z4734 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1763 u106 106),(R Z5385 u20 20),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2603 113),Z6684,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3800,Z7564,(R u78 Z290 78)⟩,⟨Z1254,(R (R Z4824 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1971,(R Z5710 u106 106),Z1971,Z1971⟩,⟨Z2797,Z6869,Z2797,Z2797⟩⟩,⟨⟨Z551,(R (R (R Z4019 u8 8) u72 72) u103 103),(R Z7702 u99 99),Z551⟩,⟨Z1401,Z4931,Z1401,Z1401⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6100 u64 64),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z2999,(R Z7141 u99 99),Z2999,Z2999⟩⟩,⟨⟨Z783,Z4352,(R Z7836 u64 64),Z783⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5045,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R Z2459 u64 64),Z6396,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3333,(R Z7364 u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,Z7490,(R u1 Z101 1)⟩,⟨Z1108,(R (R Z4769 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u44 Z1826 44),Z5464,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2670,Z6766,Z2670,Z2670⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3858,Z7608,(R (R Z349 u72 72) u103 103)⟩,⟨Z1329,(R (R Z4843 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2003,(R Z5769 u106 106),Z2003,Z2003⟩,⟨Z2846,(R Z7003 u99 99),Z2846,Z2846⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4044 u8 8) u72 72),(R Z7733 u99 99),(R u44 Z569 44)⟩,⟨(R u60 Z1423 60),Z4956,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z6188 u88 88),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨(R Z3051 u127 127),(R Z7187 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z904 u20 20),Z4426,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1567 29),(R Z5240 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R Z6464 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3376,(R Z7397 u64 64),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,(R (R (R Z7425 u80 80) u88 88) u99 99),(R u1 Z18 1)⟩,⟨Z967,Z4536,Z967,Z967⟩,⟨Z1645,(R (R Z5332 u20 20) u103 103),Z1645,Z1645⟩,⟨(R u49 Z2528 49),Z6548,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z177,Z3682,(R Z7513 u99 99),Z177⟩,⟨Z1154,(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),Z1154,Z1154⟩,⟨(R (R Z1868 u99 99) u108 108),Z5547,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2748,(R (R Z6820 u88 88) u99 99),Z2748,Z2748⟩⟩,⟨⟨Z488,(R (R Z3974 u8 8) u72 72),(R (R Z7655 u88 88) u99 99),Z488⟩,⟨Z1356,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1356,Z1356⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5972 u80 80),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2889 u88 88),Z7082,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z605,(R Z4226 u106 106),(R Z7771 u99 99),Z605⟩,⟨(R Z1464 u124 124),Z4993,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6284,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3183 u61 61),(R Z7308 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨Z35,Z3531,(R Z7450 u80 80),Z35⟩,⟨Z1023,Z4614,Z1023,Z1023⟩,⟨Z1729,(R Z5368 u20 20),Z1729,Z1729⟩,⟨Z2575,Z6620,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),Z3756,(R Z7537 u99 99),(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),(R (R Z4809 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1943,Z5613,Z1943,Z1943⟩,⟨Z2778,Z6845,Z2778,Z2778⟩⟩,⟨⟨Z536,(R (R Z4003 u8 8) u72 72),(R (R Z7686 u64 64) u88 88),Z536⟩,⟨Z1383,(R (R Z4892 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2156,Z6048,Z2156,Z2156⟩,⟨(R u60 Z2958 60),(R (R Z7117 u64 64) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z724,(R Z4300 u20 20),(R (R Z7793 u64 64) u99 99),Z724⟩,⟨(R u93 Z1493 93),Z5023,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),(R (R Z6348 u64 64) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7334 u88 88) u99 99),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R (R Z7478 u64 64) u80 80),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R (R Z4738 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1787,(R (R Z5397 u20 20) u106 106),Z1787,Z1787⟩,⟨(R u113 Z2616 113),(R Z6700 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3813,(R (R Z7569 u88 88) u99 99),Z300⟩,⟨(R u93 Z1287 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1978,(R Z5727 u103 103),Z1978,Z1978⟩,⟨Z2817,Z6898,Z2817,Z2817⟩⟩,⟨⟨Z557,(R (R (R Z4024 u8 8) u72 72) u106 106),Z7708,Z557⟩,⟨Z1407,(R Z4938 u20 20),Z1407,Z1407⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6120,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7149,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4370,(R Z7842 u64 64),(R (R Z798 u8 8) u14 14)⟩,⟨(R u93 Z1533 93),(R Z5194 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6412,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3341,Z7371,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,Z7495,(R u65 Z115 65)⟩,⟨Z1117,(R (R Z4773 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1830,Z5468,Z1830,Z1830⟩,⟨Z2677,Z6777,Z2677,Z2677⟩⟩,⟨⟨Z406,Z3868,(R Z7629 u64 64),Z406⟩,⟨Z1336,(R (R Z4849 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2033,Z5781,Z2033,Z2033⟩,⟨Z2853,(R Z7035 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z573,(R Z4058 u20 20),(R Z7738 u99 99),Z573⟩,⟨(R u60 Z1432 60),Z4962,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u44 Z2264 44),Z6204,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z7203 u88 88),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z908,Z4462,Z908,Z908⟩,⟨(R u93 Z1581 93),Z5263,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),(R Z6484 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3386,(R Z7401 u80 80),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R (R Z7432 u80 80) u88 88),(R u65 Z22 65)⟩,⟨Z972,(R Z4558 u103 103),Z972,Z972⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5341 u20 20),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z6564,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3690,Z7518,(R Z188 u72 72)⟩,⟨Z1167,(R (R (R Z4795 u8 8) u20 20) u72 72),Z1167,Z1167⟩,⟨(R u45 Z1879 45),(R Z5570 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2757,(R Z6826 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z499,(R (R Z3984 u8 8) u72 72),(R (R (R Z7659 u64 64) u88 88) u99 99),Z499⟩,⟨Z1360,(R (R Z4874 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u45 Z2084 45),Z5988,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),(R Z7086 u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4258 u20 20),(R (R Z7775 u64 64) u99 99),(R Z615 u108 108)⟩,⟨(R u29 Z1470 29),Z5000,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),(R Z6300 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3207,Z7312,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,(R (R Z7455 u80 80) u99 99),(R u1 Z39 1)⟩,⟨Z1030,(R Z4642 u103 103),Z1030,Z1030⟩,⟨Z1736,(R (R Z5375 u20 20) u106 106),Z1736,Z1736⟩,⟨(R u49 Z2579 49),Z6660,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3765,Z7542,(R Z244 u77 77)⟩,⟨Z1205,(R (R Z4815 u8 8) u72 72),Z1205,Z1205⟩,⟨Z1954,(R Z5656 u106 106),Z1954,Z1954⟩,⟨Z2783,(R Z6851 u99 99),Z2783,Z2783⟩⟩,⟨⟨Z542,(R (R Z4008 u8 8) u72 72),Z7691,Z542⟩,⟨Z1390,(R Z4921 u20 20),Z1390,Z1390⟩,⟨(R u44 Z2198 44),Z6064,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2979,Z7125,Z2979,Z2979⟩⟩,⟨⟨Z750,Z4318,Z7805,Z750⟩,⟨(R u29 Z1501 29),(R Z5031 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6360,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3317,(R Z7344 u99 99),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R (R Z7482 u64 64) u80 80),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R (R Z4742 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,(R Z5410 u20 20),Z1818,Z1818⟩,⟨(R u60 Z2639 60),(R Z6712 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z320,Z3823,(R Z7587 u64 64),Z320⟩,⟨Z1304,(R (R Z4833 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1989,(R Z5753 u103 103),Z1989,Z1989⟩,⟨(R Z2836 u103 103),(R Z6938 u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z561,(R (R Z4030 u8 8) u72 72),Z7721,Z561⟩,⟨Z1411,(R Z4942 u20 20),Z1411,Z1411⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z6136 u99 99),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u63 Z3018 63),Z7163,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4382,(R Z7847 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R Z5204 u20 20),Z1553,Z1553⟩,⟨(R (R Z2487 u80 80) u108 108),Z6432,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3355,Z7386,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z7499,(R u65 Z126 65)⟩,⟨Z1128,(R (R (R Z4777 u8 8) u72 72) u106 106),Z1128,Z1128⟩,⟨Z1834,(R Z5513 u103 103),Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R Z6789 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3876,(R Z7635 u88 88),(R u65 Z440 65)⟩,⟨Z1343,(R (R Z4853 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2051,(R Z5800 u106 106),Z2051,Z2051⟩,⟨(R Z2864 u64 64),Z7066,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z577,Z4078,Z7743,Z577⟩,⟨Z1442,Z4969,Z1442,Z1442⟩,⟨(R u45 Z2306 45),Z6224,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3067 60),(R Z7239 u99 99),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z926,(R Z4486 u106 106),Z926,Z926⟩,⟨(R u93 Z1593 93),Z5272,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),Z6496,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3413,(R Z7406 u80 80),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,(R (R Z7411 u80 80) u88 88),(R u1 Z4 1)⟩,⟨Z933,Z4514,Z933,Z933⟩,⟨Z1623,(R Z5314 u20 20),Z1623,Z1623⟩,⟨(R u113 Z2521 113),Z6520,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3647,(R Z7506 u88 88),(R Z163 u8 8)⟩,⟨(R Z1143 u88 88),(R (R (R Z4784 u8 8) u20 20) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1856,Z5528,Z1856,Z1856⟩,⟨(R u113 Z2719 113),Z6798,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z475,Z3881,(R Z7644 u88 88),Z475⟩,⟨Z1349,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1349,Z1349⟩,⟨(R Z2056 u8 8),(R Z5841 u106 106),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2871,(R Z7071 u80 80),Z2871,Z2871⟩⟩,⟨⟨Z582,Z4198,(R Z7758 u64 64),Z582⟩,⟨Z1451,Z4979,Z1451,Z1451⟩,⟨(R u109 Z2316 109),(R Z6248 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7293 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,(R Z7441 u80 80),(R u65 Z27 65)⟩,⟨Z984,Z4574,Z984,Z984⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5350 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6588 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3726,Z7528,(R Z193 u72 72)⟩,⟨Z1187,(R (R Z4802 u8 8) u72 72),Z1187,Z1187⟩,⟨(R Z1920 u103 103),Z5593,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z6836,Z2769,Z2769⟩⟩,⟨⟨Z519,(R (R Z3994 u8 8) u72 72),(R Z7679 u88 88),Z519⟩,⟨Z1370,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1370,Z1370⟩,⟨(R Z2133 u106 106),Z6012,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2939 113),Z7092,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4276 u20 20),(R (R Z7786 u64 64) u99 99),(R u78 Z714 78)⟩,⟨(R u93 Z1484 93),Z5006,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),(R Z6320 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7318,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3548,(R Z7462 u80 80),(R u1 Z44 1)⟩,⟨(R Z1038 u88 88),Z4680,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1760 u106 106),(R (R Z5382 u20 20) u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2590 49),Z6676,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3794,Z7555,(R (R Z273 u8 8) u14 14)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4820 u8 8) u72 72),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1963,Z5668,Z1963,Z1963⟩,⟨(R u63 Z2789 63),Z6858,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z547,(R (R Z4015 u8 8) u72 72),(R Z7699 u99 99),Z547⟩,⟨Z1395,Z4928,Z1395,Z1395⟩,⟨(R (R Z2236 u99 99) u108 108),Z6088,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7134,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4336,Z7833,(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1509 29),(R Z5040 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z6384,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3323,(R Z7353 u99 99),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R (R Z7487 u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z1098,(R (R Z4747 u8 8) u72 72),Z1098,Z1098⟩,⟨(R u44 Z1823 44),Z5438,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2664,Z6753,Z2664,Z2664⟩⟩,⟨⟨Z343,Z3830,(R Z7597 u99 99),Z343⟩,⟨Z1322,(R (R Z4840 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1998,(R Z5763 u103 103),Z1998,Z1998⟩,⟨Z2841,(R (R Z6973 u88 88) u99 99),Z2841,Z2841⟩⟩,⟨⟨Z566,(R (R Z4036 u8 8) u72 72),(R Z7729 u64 64),Z566⟩,⟨(R u60 Z1417 60),(R Z4948 u20 20),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u44 Z2255 44),Z6164,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7170,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4408,(R Z7852 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5215 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2498 49),(R Z6452 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3372,(R Z7394 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3469,(R Z7421 u80 80),(R u1 Z8 1)⟩,⟨(R Z959 u20 20),(R Z4527 u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1631 u64 64),(R Z5321 u20 20),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2525 49),(R Z6532 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3672,(R Z7510 u88 88),(R (R Z167 u8 8) u20 20)⟩,⟨(R Z1147 u88 88),(R (R (R Z4788 u8 8) u20 20) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5543 u103 103),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2734,Z6810,Z2734,Z2734⟩⟩,⟨⟨Z483,Z3885,(R (R Z7651 u64 64) u88 88),Z483⟩,⟨Z1353,(R (R Z4864 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2073,Z5956,Z2073,Z2073⟩,⟨Z2878,(R Z7079 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z593,Z4216,(R Z7762 u64 64),Z593⟩,⟨(R Z1461 u124 124),Z4987,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2322 109),Z6264,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7305 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,(R Z7445 u80 80),(R u65 Z31 65)⟩,⟨Z1017,(R Z4592 u103 103),Z1017,Z1017⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5358 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z6608,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z218,Z3738,(R Z7534 u99 99),Z218⟩,⟨(R Z1195 u88 88),(R (R (R Z4806 u8 8) u72 72) u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1937,(R Z5610 u106 106),Z1937,Z1937⟩,⟨Z2774,Z6842,Z2774,Z2774⟩⟩,⟨⟨Z531,(R (R Z3999 u8 8) u72 72),(R Z7683 u88 88),Z531⟩,⟨Z1377,(R (R (R Z4887 u8 8) u72 72) u106 106),Z1377,Z1377⟩,⟨(R u44 Z2150 44),(R Z6028 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u60 Z2949 60),(R Z7114 u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4284 u20 20) u103 103),(R (R Z7790 u64 64) u99 99),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1489 93),Z5015,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6340 u80 80),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3305,Z7330,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R (R Z7467 u64 64) u80 80),(R u65 Z64 65)⟩,⟨Z1042,(R (R (R Z4735 u8 8) u20 20) u72 72),Z1042,Z1042⟩,⟨Z1770,(R Z5386 u20 20),Z1770,Z1770⟩,⟨(R u113 Z2605 113),(R Z6688 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3803,(R Z7565 u64 64),(R u78 Z291 78)⟩,⟨(R u29 Z1255 29),(R (R Z4826 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z5711,Z1972,Z1972⟩,⟨(R u63 Z2801 63),Z6871,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z554,(R (R (R Z4020 u8 8) u72 72) u103 103),(R Z7703 u99 99),Z554⟩,⟨Z1403,Z4932,Z1403,Z1403⟩,⟨(R (R Z2240 u99 99) u108 108),Z6108,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7142 u99 99),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z784,Z4354,Z7837,Z784⟩,⟨(R u93 Z1530 93),Z5047,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2469,(R Z6400 u64 64),Z2469,Z2469⟩,⟨Z3335,(R Z7367 u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,Z7491,(R u1 Z102 1)⟩,⟨Z1109,(R (R Z4770 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u44 Z1827 44),(R Z5465 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2673,Z6768,Z2673,Z2673⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3860,Z7625,(R (R Z350 u72 72) u103 103)⟩,⟨Z1330,(R (R Z4844 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2030,(R Z5770 u106 106),Z2030,Z2030⟩,⟨Z2847,(R Z7004 u99 99),Z2847,Z2847⟩⟩,⟨⟨Z570,Z4054,(R Z7735 u99 99),Z570⟩,⟨Z1425,Z4957,Z1425,Z1425⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6192,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R u60 Z3054 60),(R Z7188 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z905 u20 20),Z4434,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5245,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2508 113),(R Z6472 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3378,(R Z7398 u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R (R Z7426 u80 80) u88 88),(R u65 Z19 65)⟩,⟨Z968,Z4539,Z968,Z968⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5334 u20 20),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z6552,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z181,Z3684,Z7514,Z181⟩,⟨Z1155,(R (R (R (R Z4792 u8 8) u20 20) u72 72) u106 106),Z1155,Z1155⟩,⟨(R (R Z1869 u99 99) u108 108),Z5549,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2749,(R Z6821 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z3976 u8 8) u72 72),(R (R Z7656 u88 88) u99 99),(R u78 Z491 78)⟩,⟨Z1357,(R (R Z4870 u8 8) u72 72),Z1357,Z1357⟩,⟨(R (R Z2081 u72 72) u103 103),Z5976,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2893,(R Z7083 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z612 u80 80),Z4234,(R Z7772 u99 99),(R Z612 u80 80)⟩,⟨(R Z1465 u124 124),(R Z4994 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2329,Z6288,Z2329,Z2329⟩,⟨Z3195,Z7309,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,(R Z7451 u80 80),(R u1 Z36 1)⟩,⟨Z1024,(R (R Z4624 u103 103) u106 106),Z1024,Z1024⟩,⟨Z1733,(R Z5371 u20 20),Z1733,Z1733⟩,⟨(R u49 Z2576 49),Z6624,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,(R (R Z7538 u64 64) u99 99),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),(R (R Z4811 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1945,Z5615,Z1945,Z1945⟩,⟨Z2780,(R Z6847 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z537,(R (R Z4004 u8 8) u72 72),(R (R Z7687 u64 64) u88 88),Z537⟩,⟨Z1384,(R (R Z4894 u8 8) u72 72),Z1384,Z1384⟩,⟨Z2161,Z6052,Z2161,Z2161⟩,⟨(R u60 Z2959 60),(R Z7119 u99 99),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z729,(R Z4306 u20 20),(R Z7794 u99 99),Z729⟩,⟨(R u93 Z1495 93),Z5024,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2393 45),Z6352,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7335 u88 88),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R Z7479 u80 80),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R (R Z4739 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1788,(R (R Z5399 u20 20) u106 106),Z1788,Z1788⟩,⟨(R Z2626 u99 99),Z6701,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z315,Z3816,(R Z7576 u88 88),Z315⟩,⟨(R u93 Z1292 93),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1983,(R Z5732 u106 106),Z1983,Z1983⟩,⟨Z2820,Z6918,Z2820,Z2820⟩⟩,⟨⟨Z558,(R (R Z4025 u8 8) u72 72),Z7709,Z558⟩,⟨Z1408,(R Z4939 u20 20),Z1408,Z1408⟩,⟨(R u44 Z2246 44),(R Z6124 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7159,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4374,Z7844,(R (R Z799 u8 8) u14 14)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5196 u20 20),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6416 u99 99),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3351,Z7373,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,Z7496,(R u65 Z116 65)⟩,⟨Z1119,(R (R Z4774 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1831,Z5469,Z1831,Z1831⟩,⟨(R Z2678 u124 124),(R Z6778 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3873,Z7630,(R u1 Z408 1)⟩,⟨Z1337,(R (R Z4850 u8 8) u72 72),Z1337,Z1337⟩,⟨Z2036,Z5784,Z2036,Z2036⟩,⟨Z2856,Z7039,Z2856,Z2856⟩⟩,⟨⟨(R u44 Z574 44),(R Z4059 u20 20),(R Z7739 u99 99),(R u44 Z574 44)⟩,⟨(R Z1434 u20 20),Z4964,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2297 45),Z6212,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3061 60),(R Z7206 u99 99),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z920,Z4470,Z920,Z920⟩,⟨(R u93 Z1582 93),Z5268,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),(R Z6485 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3388,(R (R Z7402 u80 80) u99 99),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R (R (R Z7433 u64 64) u80 80) u88 88),(R u65 Z23 65)⟩,⟨Z979,(R Z4560 u103 103),Z979,Z979⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5342 u20 20),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R Z6568 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3691,Z7520,(R Z189 u72 72)⟩,⟨Z1170,(R (R (R Z4797 u8 8) u20 20) u72 72),Z1170,Z1170⟩,⟨(R u45 Z1885 45),Z5572,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2759,(R Z6827 u88 88),Z2759,Z2759⟩⟩,⟨⟨(R u78 Z502 78),(R (R (R Z3986 u8 8) u20 20) u72 72),(R (R Z7666 u64 64) u88 88),(R u78 Z502 78)⟩,⟨Z1362,(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),Z1362,Z1362⟩,⟨(R u45 Z2090 45),Z5992,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2927 113),Z7087,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4262 u20 20),(R Z7782 u99 99),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1473 29),Z5002,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),(R (R Z6304 u80 80) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3208,Z7314,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3543,(R (R Z7456 u80 80) u99 99),(R u1 Z40 1)⟩,⟨Z1031,(R Z4656 u106 106),Z1031,Z1031⟩,⟨Z1737,(R Z5376 u20 20),Z1737,Z1737⟩,⟨(R u49 Z2586 49),Z6664,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z247,Z3767,Z7543,Z247⟩,⟨Z1210,(R (R Z4816 u8 8) u72 72),Z1210,Z1210⟩,⟨Z1957,Z5658,Z1957,Z1957⟩,⟨Z2784,(R Z6852 u99 99),Z2784,Z2784⟩⟩,⟨⟨Z543,(R (R Z4010 u8 8) u72 72),Z7692,Z543⟩,⟨Z1391,Z4922,Z1391,Z1391⟩,⟨(R u44 Z2199 44),(R Z6068 u99 99),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2990,Z7126,Z2990,Z2990⟩⟩,⟨⟨Z767,Z4322,Z7808,Z767⟩,⟨(R u29 Z1502 29),(R Z5032 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2397 45),Z6364,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3318,Z7347,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3591,(R Z7483 u80 80),Z88⟩,⟨(R u93 Z1088 93),(R (R (R Z4743 u8 8) u72 72) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1819,Z5420,Z1819,Z1819⟩,⟨(R u60 Z2645 60),(R Z6719 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z321 u8 8),Z3824,(R Z7588 u99 99),(R Z321 u8 8)⟩,⟨Z1307,(R (R Z4834 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1990,(R Z5754 u106 106),Z1990,Z1990⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6944 u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z562,(R (R Z4031 u8 8) u72 72),Z7723,Z562⟩,⟨Z1412,(R (R Z4944 u20 20) u103 103),Z1412,Z1412⟩,⟨(R u44 Z2251 44),Z6140,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3041,Z7165,Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4384,(R Z7848 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5206 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z6436,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3357,(R Z7387 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R Z7501 u88 88),(R u65 Z128 65)⟩,⟨Z1131,(R (R Z4778 u8 8) u72 72),Z1131,Z1131⟩,⟨(R u44 Z1835 44),Z5521,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2705 u61 61),(R Z6791 u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u65 Z441 65),Z3877,(R Z7637 u88 88),(R u65 Z441 65)⟩,⟨Z1344,(R (R Z4854 u8 8) u72 72),Z1344,Z1344⟩,⟨(R Z2052 u8 8),Z5802,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R Z2865 u64 64),(R Z7067 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u44 Z578 44),Z4084,Z7744,(R u44 Z578 44)⟩,⟨Z1444,Z4970,Z1444,Z1444⟩,⟨(R (R u45 Z2312 45) u61 61),Z6228,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7245,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z927,Z4492,Z927,Z927⟩,⟨(R Z1604 u127 127),Z5283,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2516 113),(R Z6500 u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3417,(R Z7407 u80 80),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,(R Z7412 u80 80),(R u1 Z5 1)⟩,⟨Z934,Z4516,Z934,Z934⟩,⟨(R Z1628 u64 64),(R Z5317 u20 20),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2522,Z6524,Z2522,Z2522⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3649,(R Z7507 u88 88),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1144 u88 88),(R (R (R Z4785 u8 8) u20 20) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1857,Z5532,Z1857,Z1857⟩,⟨(R u113 Z2720 113),(R Z6806 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3882,(R Z7646 u88 88),(R Z480 u14 14)⟩,⟨Z1350,(R (R (R Z4861 u8 8) u72 72) u106 106),Z1350,Z1350⟩,⟨Z2067,(R Z5845 u106 106),Z2067,Z2067⟩,⟨Z2872,(R (R Z7073 u80 80) u99 99),Z2872,Z2872⟩⟩,⟨⟨(R u44 Z583 44),Z4202,Z7759,(R u44 Z583 44)⟩,⟨Z1453,Z4980,Z1453,Z1453⟩,⟨(R u109 Z2318 109),Z6252,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7296 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,(R Z7442 u80 80),(R u65 Z28 65)⟩,⟨Z985,Z4576,Z985,Z985⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5352 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6592 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z3729,(R Z7530 u64 64),Z194⟩,⟨Z1191,(R (R Z4803 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1924,(R Z5601 u106 106),Z1924,Z1924⟩,⟨Z2771,(R Z6838 u64 64),Z2771,Z2771⟩⟩,⟨⟨Z522,(R (R Z3995 u8 8) u72 72),(R Z7680 u88 88),Z522⟩,⟨Z1374,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1374,Z1374⟩,⟨(R u44 Z2138 44),Z6016,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2942,Z7093,Z2942,Z2942⟩⟩,⟨⟨(R u78 Z715 78),(R Z4277 u20 20),(R Z7787 u99 99),(R u78 Z715 78)⟩,⟨(R u93 Z1485 93),Z5008,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6328 u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7319 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3551,(R Z7463 u80 80),(R u1 Z45 1)⟩,⟨Z1039,Z4686,Z1039,Z1039⟩,⟨Z1761,(R (R Z5383 u20 20) u106 106),Z1761,Z1761⟩,⟨(R u49 Z2591 49),Z6680,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3795,Z7559,(R u78 Z281 78)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4821 u8 8) u72 72),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1966,Z5670,Z1966,Z1966⟩,⟨(R u63 Z2795 63),Z6859,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z548,(R (R Z4016 u8 8) u72 72),(R Z7700 u99 99),Z548⟩,⟨Z1396,(R Z4929 u103 103),Z1396,Z1396⟩,⟨(R (R Z2237 u99 99) u108 108),Z6092,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R Z2997 u106 106),(R Z7137 u99 99),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4342 u106 106),Z7834,(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1527 93),Z5042,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,Z6388,Z2435,Z2435⟩,⟨Z3328,(R Z7361 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R (R Z7488 u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z1106,(R (R Z4749 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1824,Z5444,Z1824,Z1824⟩,⟨Z2666,(R Z6763 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R Z347 u72 72),Z3835,(R Z7599 u99 99),(R Z347 u72 72)⟩,⟨Z1323,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1323,Z1323⟩,⟨Z2001,(R Z5764 u103 103),Z2001,Z2001⟩,⟨Z2843,(R Z6992 u99 99),Z2843,Z2843⟩⟩,⟨⟨Z567,(R (R Z4042 u8 8) u72 72),Z7730,Z567⟩,⟨Z1419,Z4952,Z1419,Z1419⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6180,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R Z3049 u124 124),(R Z7173 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4414,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5227 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),(R Z6456 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3373,Z7395,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3470,(R (R Z7422 u64 64) u80 80),(R u1 Z9 1)⟩,⟨(R Z960 u20 20),(R Z4528 u106 106),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1632 u64 64),(R Z5325 u20 20),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2526 49),(R Z6536 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z175,Z3675,(R (R Z7511 u64 64) u88 88),Z175⟩,⟨Z1148,(R (R (R Z4789 u8 8) u20 20) u72 72),Z1148,Z1148⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5544 u106 106),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2736,(R Z6818 u88 88),Z2736,Z2736⟩⟩,⟨⟨(R Z485 u14 14),Z3886,(R (R Z7652 u88 88) u99 99),(R Z485 u14 14)⟩,⟨Z1354,(R (R Z4866 u8 8) u72 72),Z1354,Z1354⟩,⟨(R (R Z2078 u72 72) u103 103),Z5960,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2880,(R Z7080 u80 80),Z2880,Z2880⟩⟩,⟨⟨Z594,Z4218,Z7763,Z594⟩,⟨(R Z1462 u124 124),Z4991,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2323 109),Z6272,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7306 u64 64) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3528,(R Z7447 u80 80),(R u65 Z32 65)⟩,⟨Z1018,Z4606,Z1018,Z1018⟩,⟨Z1712,(R Z5363 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2558 113),Z6612,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,(R Z7535 u99 99),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),(R (R Z4807 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1940,Z5611,Z1940,Z1940⟩,⟨Z2775,Z6843,Z2775,Z2775⟩⟩,⟨⟨Z534,(R (R Z4000 u8 8) u72 72),(R (R Z7684 u64 64) u88 88),Z534⟩,⟨Z1380,(R (R Z4889 u8 8) u72 72),Z1380,Z1380⟩,⟨(R u44 Z2151 44),Z6036,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2952,(R Z7115 u88 88),Z2952,Z2952⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z4286 u20 20) u106 106),(R Z7791 u99 99),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 Z1490 93),Z5016,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,(R Z6341 u80 80),Z2382,Z2382⟩,⟨Z3306,(R Z7331 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R Z7476 u80 80),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),(R (R Z4736 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1783,(R Z5388 u20 20),Z1783,Z1783⟩,⟨(R u113 Z2612 113),Z6692,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3810,(R Z7566 u64 64),(R u78 Z293 78)⟩,⟨(R u93 Z1281 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z5712,Z1974,Z1974⟩,⟨(R u63 Z2807 63),(R Z6873 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z555,(R (R (R Z4022 u8 8) u72 72) u106 106),(R (R Z7704 u64 64) u99 99),Z555⟩,⟨Z1404,Z4933,Z1404,Z1404⟩,⟨(R Z2241 u99 99),(R Z6112 u80 80),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u60 Z3003 60),(R Z7143 u99 99),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z787,Z4356,(R Z7839 u64 64),Z787⟩,⟨(R u93 Z1531 93),Z5049,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2475,(R Z6404 u88 88),Z2475,Z2475⟩,⟨Z3337,(R Z7368 u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R Z7492 u99 99),(R u1 Z103 1)⟩,⟨Z1111,(R (R Z4771 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1828,(R Z5466 u106 106),Z1828,Z1828⟩,⟨(R Z2675 u124 124),(R Z6770 u99 99),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3861,(R Z7626 u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨Z1333,(R (R Z4845 u8 8) u72 72),Z1333,Z1333⟩,⟨Z2031,(R Z5772 u106 106),Z2031,Z2031⟩,⟨Z2850,(R (R Z7008 u64 64) u99 99),Z2850,Z2850⟩⟩,⟨⟨Z571,Z4056,(R Z7736 u99 99),Z571⟩,⟨(R u60 Z1426 60),(R Z4959 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6196,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z7200 u80 80),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R Z906 u20 20),Z4450,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5253,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2509 113),(R Z6476 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3382,(R (R Z7399 u80 80) u88 88),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R (R Z7430 u80 80) u88 88),(R u65 Z20 65)⟩,⟨Z969,Z4546,Z969,Z969⟩,⟨(R Z1654 u88 88),(R Z5336 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2530 49),Z6556,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z182,Z3688,Z7516,Z182⟩,⟨Z1158,(R (R (R Z4793 u8 8) u20 20) u72 72),Z1158,Z1158⟩,⟨Z1871,(R Z5560 u103 103),Z1871,Z1871⟩,⟨Z2750,(R Z6824 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z3982 u8 8) u72 72),(R (R Z7657 u88 88) u99 99),(R u78 Z496 78)⟩,⟨Z1358,(R (R Z4871 u8 8) u72 72),Z1358,Z1358⟩,⟨(R Z2082 u72 72),Z5980,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u49 Z2895 49),Z7084,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4246,(R Z7773 u99 99),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),Z4996,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),(R Z6292 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3197,Z7310,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3538,(R (R Z7452 u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z1025,(R Z4628 u103 103),Z1025,Z1025⟩,⟨Z1734,(R Z5373 u20 20),Z1734,Z1734⟩,⟨(R u49 Z2577 49),(R Z6628 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,Z7540,(R u65 Z233 65)⟩,⟨Z1200,(R (R Z4813 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1946,(R Z5633 u106 106),Z1946,Z1946⟩,⟨Z2781,(R Z6848 u99 99),Z2781,Z2781⟩⟩,⟨⟨Z539,(R (R Z4006 u8 8) u72 72),(R Z7688 u99 99),Z539⟩,⟨Z1385,(R (R Z4896 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2189,(R Z6056 u88 88),Z2189,Z2189⟩,⟨(R u60 Z2962 60),Z7122,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z747,(R Z4308 u20 20),(R (R Z7796 u64 64) u99 99),Z747⟩,⟨(R u93 Z1497 93),(R (R Z5029 u103 103) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6353 u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7341 u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3583,(R Z7480 u80 80),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R (R Z4740 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,(R (R Z5401 u20 20) u106 106),Z1789,Z1789⟩,⟨Z2628,Z6704,Z2628,Z2628⟩⟩,⟨⟨Z316,Z3818,(R (R Z7577 u64 64) u88 88),Z316⟩,⟨(R u93 Z1293 93),(R (R (R Z4831 u8 8) u72 72) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1984,(R Z5733 u106 106),Z1984,Z1984⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6932 u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z559,(R (R Z4027 u8 8) u72 72),(R Z7711 u64 64),Z559⟩,⟨Z1409,(R Z4940 u20 20),Z1409,Z1409⟩,⟨(R u44 Z2247 44),Z6128,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u60 Z3009 60),Z7160,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z802 u8 8),Z4376,(R Z7845 u64 64),(R Z802 u8 8)⟩,⟨(R u93 Z1535 93),(R Z5198 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2485 u80 80),Z6420,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3352,Z7375,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,Z7497,(R u65 Z117 65)⟩,⟨Z1120,(R (R Z4775 u8 8) u72 72),Z1120,Z1120⟩,⟨(R u44 Z1832 44),Z5471,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2679 u124 124),(R (R Z6781 u80 80) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z429,Z3874,(R Z7631 u64 64),Z429⟩,⟨Z1341,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1341,Z1341⟩,⟨Z2042,(R Z5792 u103 103),Z2042,Z2042⟩,⟨Z2859,Z7054,Z2859,Z2859⟩⟩,⟨⟨(R u44 Z575 44),Z4066,(R (R Z7740 u64 64) u99 99),(R u44 Z575 44)⟩,⟨Z1440,Z4967,Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z6216,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7207,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z921,Z4474,Z921,Z921⟩,⟨(R u93 Z1590 93),(R Z5269 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),(R Z6488 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3390,(R Z7403 u80 80),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R (R Z7435 u80 80) u99 99),(R u65 Z24 65)⟩,⟨Z980,(R Z4564 u106 106),Z980,Z980⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5343 u20 20),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),(R Z6572 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3696,(R Z7521 u64 64),(R Z190 u72 72)⟩,⟨Z1172,(R (R Z4799 u8 8) u72 72),Z1172,Z1172⟩,⟨(R u45 Z1886 45),Z5573,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2762,(R (R Z6828 u64 64) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z3990 u8 8) u72 72),(R Z7675 u88 88),(R Z509 u106 106)⟩,⟨Z1363,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1363,Z1363⟩,⟨(R u109 Z2121 109),(R Z5996 u99 99),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z7089,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4266 u20 20),(R Z7783 u99 99),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1474 29),Z5003,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),(R Z6308 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,Z7315,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,(R (R Z7457 u80 80) u99 99),(R u1 Z41 1)⟩,⟨Z1035,(R Z4666 u106 106),Z1035,Z1035⟩,⟨Z1750,(R Z5377 u20 20),Z1750,Z1750⟩,⟨(R u49 Z2587 49),Z6668,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3773,Z7544,(R (R Z268 u8 8) u14 14)⟩,⟨Z1216,(R (R Z4817 u8 8) u72 72),Z1216,Z1216⟩,⟨Z1960,(R Z5664 u103 103),Z1960,Z1960⟩,⟨Z2785,(R Z6853 u99 99),Z2785,Z2785⟩⟩,⟨⟨Z544,(R (R Z4011 u8 8) u72 72),Z7694,Z544⟩,⟨Z1392,Z4925,Z1392,Z1392⟩,⟨Z2209,Z6072,Z2209,Z2209⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7127 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z768,Z4330,Z7810,Z768⟩,⟨(R u29 Z1504 29),(R Z5034 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6368 u99 99),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3319,Z7350,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,(R Z7484 u80 80),(R u1 Z89 1)⟩,⟨Z1091,(R (R (R Z4744 u8 8) u72 72) u106 106),Z1091,Z1091⟩,⟨(R u44 Z1820 44),Z5421,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2651 u20 20),Z6748,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z323 u8 8),Z3826,Z7589,(R Z323 u8 8)⟩,⟨Z1315,(R (R Z4836 u8 8) u72 72),Z1315,Z1315⟩,⟨Z1994,Z5757,Z1994,Z1994⟩,⟨(R (R Z2838 u103 103) u127 127),Z6948,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z563,(R (R Z4032 u8 8) u72 72),Z7724,Z563⟩,⟨Z1413,(R (R Z4945 u20 20) u106 106),Z1413,Z1413⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6148,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3045,Z7167,Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4386,Z7849,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),Z5208,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2493 49),Z6440,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3359,Z7390,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3642,(R Z7502 u88 88),(R Z139 u99 99)⟩,⟨Z1138,(R (R Z4779 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u44 Z1836 44),Z5522,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2708 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3878,(R Z7641 u88 88),(R u65 Z447 65)⟩,⟨Z1345,(R (R Z4855 u8 8) u72 72),Z1345,Z1345⟩,⟨(R Z2053 u8 8),(R (R Z5821 u103 103) u106 106),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2867,(R Z7068 u80 80),Z2867,Z2867⟩⟩,⟨⟨Z579,Z4114,(R Z7747 u64 64),Z579⟩,⟨Z1445,(R Z4971 u103 103),Z1445,Z1445⟩,⟨(R u109 Z2313 109),(R Z6236 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z7247 u64 64),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z930,Z4494,Z930,Z930⟩,⟨Z1606,(R Z5288 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z6504,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3422,(R Z7408 u80 80),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3464,(R Z7419 u80 80),(R u1 Z6 1)⟩,⟨Z936,Z4518,Z936,Z936⟩,⟨(R Z1629 u64 64),(R Z5318 u20 20),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2523 49),Z6525,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3651,(R Z7508 u88 88),(R Z165 u20 20)⟩,⟨(R Z1145 u88 88),(R (R (R Z4786 u8 8) u20 20) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1860,Z5537,Z1860,Z1860⟩,⟨(R u113 Z2726 113),Z6808,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z481 u14 14),Z3883,(R Z7648 u88 88),(R Z481 u14 14)⟩,⟨Z1351,(R (R Z4862 u8 8) u72 72),Z1351,Z1351⟩,⟨Z2068,(R Z5848 u106 106),Z2068,Z2068⟩,⟨Z2874,(R Z7074 u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u44 Z584 44),Z4206,Z7760,(R u44 Z584 44)⟩,⟨Z1456,Z4981,Z1456,Z1456⟩,⟨(R u109 Z2319 109),Z6256,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,(R (R Z7298 u80 80) u99 99),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,(R (R Z7443 u64 64) u80 80),(R u65 Z29 65)⟩,⟨Z986,Z4584,Z986,Z986⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5353 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6596 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R Z7531 u99 99),(R u1 Z195 1)⟩,⟨Z1192,(R (R Z4804 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1931,Z5603,Z1931,Z1931⟩,⟨Z2772,(R Z6839 u99 99),Z2772,Z2772⟩⟩,⟨⟨Z528,(R (R Z3996 u8 8) u72 72),(R (R Z7681 u64 64) u88 88),Z528⟩,⟨Z1375,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1375,Z1375⟩,⟨(R u44 Z2140 44),Z6020,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2946,(R Z7106 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4280 u20 20),(R Z7788 u99 99),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1486 93),(R Z5013 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),(R Z6332 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7320 u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,(R Z7464 u80 80),(R u65 Z62 65)⟩,⟨(R Z1040 u88 88),Z4714,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1762 u106 106),(R Z5384 u20 20),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2602 113),Z6681,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3799,(R Z7560 u64 64),(R u78 Z282 78)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4822 u8 8) u72 72),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z1969,(R Z5691 u106 106),Z1969,Z1969⟩,⟨(R u63 Z2796 63),(R Z6862 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z550,(R (R (R Z4018 u8 8) u72 72) u103 103),(R Z7701 u99 99),Z550⟩,⟨Z1400,(R Z4930 u106 106),Z1400,Z1400⟩,⟨(R Z2238 u108 108),Z6096,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7139 u99 99),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z776 u77 77),Z4350,Z7835,(R Z776 u77 77)⟩,⟨(R u93 Z1528 93),Z5043,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u44 Z2453 44),Z6392,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3331,(R Z7362 u99 99),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R Z7489 u88 88),(R u1 Z100 1)⟩,⟨Z1107,(R (R (R Z4768 u8 8) u20 20) u72 72),Z1107,Z1107⟩,⟨Z1825,(R Z5457 u106 106),Z1825,Z1825⟩,⟨Z2667,(R Z6764 u80 80),Z2667,Z2667⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3854,(R (R Z7604 u64 64) u99 99),(R (R Z348 u72 72) u103 103)⟩,⟨Z1327,(R (R (R Z4842 u8 8) u72 72) u106 106),Z1327,Z1327⟩,⟨Z2002,(R Z5766 u103 103),Z2002,Z2002⟩,⟨Z2844,Z6995,Z2844,Z2844⟩⟩,⟨⟨Z568,(R (R Z4043 u8 8) u72 72),(R Z7731 u64 64),Z568⟩,⟨(R u60 Z1420 60),Z4955,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u44 Z2257 44),Z6184,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7174,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z883,Z4422,Z883,Z883⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5230,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2506 113),(R (R Z6460 u88 88) u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3375,(R Z7396 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3471,(R (R Z7423 u80 80) u88 88),(R u1 Z12 1)⟩,⟨Z962,Z4531,Z962,Z962⟩,⟨Z1639,(R Z5330 u20 20),Z1639,Z1639⟩,⟨(R u49 Z2527 49),Z6540,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z176,Z3677,Z7512,Z176⟩,⟨Z1149,(R (R (R Z4790 u8 8) u20 20) u72 72),Z1149,Z1149⟩,⟨(R Z1867 u99 99),Z5546,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2742,(R Z6819 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u78 Z486 78),(R Z3910 u20 20),(R (R Z7654 u88 88) u99 99),(R u78 Z486 78)⟩,⟨Z1355,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1355,Z1355⟩,⟨(R (R Z2079 u72 72) u103 103),Z5964,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2883,(R (R Z7081 u64 64) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z599,(R Z4222 u103 103),(R Z7770 u99 99),Z599⟩,⟨(R Z1463 u124 124),Z4992,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2325 109),Z6280,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7307,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3530,(R Z7449 u80 80),(R u65 Z34 65)⟩,⟨Z1019,Z4608,Z1019,Z1019⟩,⟨Z1723,(R Z5364 u20 20),Z1723,Z1723⟩,⟨Z2574,Z6616,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z226 65),Z3741,(R Z7536 u99 99),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),(R (R Z4808 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1942,Z5612,Z1942,Z1942⟩,⟨Z2776,Z6844,Z2776,Z2776⟩⟩,⟨⟨Z535,(R (R Z4002 u8 8) u72 72),(R Z7685 u88 88),Z535⟩,⟨Z1382,(R (R Z4890 u8 8) u72 72),Z1382,Z1382⟩,⟨(R u44 Z2152 44),(R Z6044 u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2956,(R Z7116 u88 88),Z2956,Z2956⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4288 u20 20) u106 106),(R Z7792 u99 99),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1492 93),(R Z5021 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6344 u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3310,(R Z7332 u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,(R Z7477 u80 80),(R u65 Z66 65)⟩,⟨Z1065,(R (R Z4737 u8 8) u72 72),Z1065,Z1065⟩,⟨Z1786,(R (R Z5393 u20 20) u103 103),Z1786,Z1786⟩,⟨(R u113 Z2614 113),Z6696,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3811,(R Z7567 u88 88),(R Z296 u72 72)⟩,⟨(R u93 Z1286 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,(R (R Z5725 u103 103) u106 106),Z1975,Z1975⟩,⟨Z2810,Z6876,Z2810,Z2810⟩⟩,⟨⟨Z556,(R (R (R Z4023 u8 8) u72 72) u106 106),Z7706,Z556⟩,⟨Z1406,Z4935,Z1406,Z1406⟩,⟨(R u44 Z2243 44),Z6116,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7146,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z796,Z4362,Z7840,Z796⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5052,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R Z2482 u108 108),Z6408,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3339,(R (R Z7369 u64 64) u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,Z7493,(R u1 Z104 1)⟩,⟨Z1114,(R (R Z4772 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u44 Z1829 44),Z5467,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2676 u124 124),Z6775,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),Z3866,Z7627,(R Z352 u103 103)⟩,⟨Z1335,(R (R Z4847 u8 8) u72 72),Z1335,Z1335⟩,⟨Z2032,Z5774,Z2032,Z2032⟩,⟨Z2852,Z7029,Z2852,Z2852⟩⟩,⟨⟨(R u44 Z572 44),(R Z4057 u20 20),(R Z7737 u99 99),(R u44 Z572 44)⟩,⟨(R u60 Z1429 60),Z4960,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z6200 u99 99),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨(R u60 Z3056 60),(R (R Z7201 u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z907 u20 20),Z4454,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1580 93),(R Z5261 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),(R Z6480 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3385,(R Z7400 u80 80),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R (R Z7431 u80 80) u88 88),(R u65 Z21 65)⟩,⟨Z970,Z4556,Z970,Z970⟩,⟨(R Z1655 u80 80),(R Z5338 u20 20),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2531 49),Z6560,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z187,Z3689,Z7517,Z187⟩,⟨Z1161,(R (R (R Z4794 u8 8) u20 20) u72 72),Z1161,Z1161⟩,⟨(R u45 Z1873 45),(R Z5562 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2754,(R Z6825 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u78 Z497 78),(R (R Z3983 u8 8) u72 72),(R (R Z7658 u88 88) u99 99),(R u78 Z497 78)⟩,⟨Z1359,(R (R Z4872 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2083,(R Z5984 u88 88),Z2083,Z2083⟩,⟨(R Z2916 u61 61),Z7085,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4254 u20 20),(R Z7774 u99 99),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1469 29),Z4998,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),(R Z6296 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3199,(R Z7311 u99 99),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R (R Z7453 u80 80) u99 99),(R u1 Z38 1)⟩,⟨Z1029,(R Z4636 u103 103),Z1029,Z1029⟩,⟨Z1735,(R (R Z5374 u20 20) u103 103),Z1735,Z1735⟩,⟨(R u49 Z2578 49),Z6656,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,Z7541,(R u65 Z239 65)⟩,⟨Z1203,(R (R Z4814 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1948,Z5645,Z1948,Z1948⟩,⟨Z2782,(R Z6850 u99 99),Z2782,Z2782⟩⟩,⟨⟨Z541,(R (R Z4007 u8 8) u72 72),Z7689,Z541⟩,⟨Z1388,(R (R Z4899 u8 8) u72 72),Z1388,Z1388⟩,⟨(R u44 Z2197 44),Z6060,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2965,Z7124,Z2965,Z2965⟩⟩,⟨⟨Z748,Z4314,Z7803,Z748⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5030 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2395 45),(R Z6356 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7342 u64 64) u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R Z7481 u80 80),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R (R Z4741 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1791,(R Z5404 u20 20),Z1791,Z1791⟩,⟨(R u60 Z2633 60),(R Z6708 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z318,Z3821,(R Z7579 u99 99),Z318⟩,⟨(R u93 Z1299 93),(R (R Z4832 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1987,(R Z5736 u106 106),Z1987,Z1987⟩,⟨(R Z2835 u127 127),(R (R Z6934 u80 80) u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z560,(R (R Z4028 u8 8) u72 72),Z7720,Z560⟩,⟨Z1410,(R Z4941 u20 20),Z1410,Z1410⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6132,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u63 Z3012 63),Z7161,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4378,Z7846,(R (R Z803 u8 8) u14 14)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5201 u20 20) u106 106),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6428,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3353,(R Z7376 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,Z7498,(R u65 Z125 65)⟩,⟨Z1127,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1127,Z1127⟩,⟨(R u44 Z1833 44),Z5511,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2680 u124 124),(R Z6782 u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R Z7633 u88 88),(R u65 Z434 65)⟩,⟨Z1342,(R (R (R Z4852 u8 8) u72 72) u106 106),Z1342,Z1342⟩,⟨Z2044,(R Z5797 u106 106),Z2044,Z2044⟩,⟨(R Z2861 u64 64),(R Z7059 u99 99),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z576,Z4074,Z7742,Z576⟩,⟨Z1441,Z4968,Z1441,Z1441⟩,⟨(R u45 Z2305 45),Z6220,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7227 u88 88),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z922,Z4476,Z922,Z922⟩,⟨(R u93 Z1591 93),(R Z5270 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3410,(R Z7405 u80 80),Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R Z7438 u80 80),(R u65 Z25 65)⟩,⟨Z981,Z4566,Z981,Z981⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5345 u20 20) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6580 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z191,Z3707,(R Z7522 u99 99),Z191⟩,⟨Z1173,(R (R Z4800 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u109 Z1906 109),Z5587,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2763,Z6829,Z2763,Z2763⟩⟩,⟨⟨Z512,(R (R Z3991 u8 8) u72 72),(R Z7676 u88 88),Z512⟩,⟨Z1368,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1368,Z1368⟩,⟨(R u109 Z2122 109),Z6000,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z7090,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4273 u20 20),(R Z7784 u99 99),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),(R Z5004 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),(R Z6312 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7316,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,(R (R Z7459 u80 80) u99 99),(R u1 Z42 1)⟩,⟨(R Z1036 u88 88),Z4674,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1751,(R Z5378 u20 20),Z1751,Z1751⟩,⟨(R u49 Z2588 49),(R Z6672 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3774,(R Z7545 u64 64),(R (R Z269 u8 8) u14 14)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R (R Z4818 u8 8) u72 72) u103 103),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1961,Z5666,Z1961,Z1961⟩,⟨Z2786,(R (R Z6855 u64 64) u99 99),Z2786,Z2786⟩⟩,⟨⟨Z545,(R (R Z4012 u8 8) u72 72),(R Z7696 u64 64),Z545⟩,⟨Z1393,Z4926,Z1393,Z1393⟩,⟨Z2215,Z6080,Z2215,Z2215⟩,⟨(R Z2994 u124 124),(R Z7128 u99 99),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4331,Z7813,(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1505 29),(R Z5037 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6372,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3320,Z7351,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3594,(R (R Z7485 u64 64) u80 80),(R u1 Z90 1)⟩,⟨Z1095,(R (R Z4745 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1821,Z5432,Z1821,Z1821⟩,⟨Z2660,(R Z6749 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R Z325 u8 8),Z3827,Z7594,(R Z325 u8 8)⟩,⟨Z1316,(R (R Z4838 u8 8) u72 72),Z1316,Z1316⟩,⟨Z1995,Z5759,Z1995,Z1995⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6950 u99 99),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z564,(R (R Z4034 u8 8) u72 72),Z7725,Z564⟩,⟨Z1414,(R Z4946 u20 20),Z1414,Z1414⟩,⟨(R u44 Z2253 44),Z6152,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7168,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4402,(R Z7850 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),Z5209,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2494 49),Z6444,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3366,(R Z7391 u64 64),Z3366,Z3366⟩⟩⟩,⟨⟨⟨Z141,Z3644,(R (R Z7503 u88 88) u99 99),Z141⟩,⟨Z1140,(R (R Z4780 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1837,(R Z5524 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R Z6794 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3879,(R (R Z7642 u64 64) u88 88),(R Z455 u77 77)⟩,⟨Z1347,(R (R Z4857 u8 8) u72 72),Z1347,Z1347⟩,⟨(R Z2054 u8 8),(R Z5824 u103 103),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2868,(R Z7069 u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u44 Z580 44),(R Z4190 u20 20),Z7754,(R u44 Z580 44)⟩,⟨Z1447,Z4974,Z1447,Z1447⟩,⟨(R u109 Z2314 109),Z6240,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7259 u99 99),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z931,Z4498,Z931,Z931⟩,⟨Z1611,(R Z5296 u106 106),Z1611,Z1611⟩,⟨(R u113 Z2518 113),Z6512,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3427,(R Z7409 u80 80),Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40251 ok40251)
