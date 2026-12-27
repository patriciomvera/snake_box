import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s32039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 57349) (lf 57349)) (node (lf 57728186064937) (lf 864786796436258862) (lf 57728186064937) (lf 57728186064937)) (node (lf 963880284776317062) (lf 85221278056456) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 127552879132686) (lf 15906676901) (lf 15906676901))) (node (node (lf 2751602697) (lf 13087506472) (lf 2751602697) (lf 2751602697)) (node (lf 35737416605737) (lf 7822284265248361283614) (lf 35737416605737) (lf 35737416605737)) (node (lf 61028331806735) (lf 747682760361295894) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135037413527748780) (lf 96768029491236) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 114358941237384) (lf 963877534855512118) (lf 114358941237384) (lf 114358941237384)) (node (lf 135802505339063) (lf 14362001448) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 1071964473856475204) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088513050138345532) (lf 135255903092846) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269899) (lf 7527046280379342618640) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 7822338320538517733428) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 6789194527430081380360) (lf 1826911) (lf 1826911)) (node (lf 3326245) (lf 1153049061915164752) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 1135012669683630144) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512069) (lf 1107970729612066824) (lf 13490512069) (lf 13490512069)) (node (lf 16577798375) (lf 101165002326036) (lf 16577798375) (lf 16577798375))) (node (node (lf 909820593553129611) (lf 138551552606332) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1466419) (lf 9298113863140357341214) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 13959299099) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 130853024677926) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136283283) (lf 13691805772) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655861) (lf 9297978762848117375020) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 140751448268880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999085758) (lf 9003056033251550101540) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 303139) (lf 864770298527350800) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 112162400469046) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556818524) (lf 8707800026287440527368) (lf 193520556818524) (lf 193520556818524)) (lf 3424565))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060943) (lf 1135024764311535702) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399305) (lf 134150821412876) (lf 14027399305) (lf 14027399305)) (node (lf 128108541542600) (lf 8707908119275567382548) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96216999387275) (lf 112163272884264) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593222676) (lf 95662746484776) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 1044925283906158628) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 130854232637496) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5838921751) (lf 15033172035) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719541) (lf 138550008840236) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007711) (lf 6789068426640514777096) (lf 1007711) (lf 1007711)) (node (lf 3449251) (lf 9003074048749571244070) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682161262724) (lf 810734804814692382) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 680003) (lf 117660629778496) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 11006148620) (lf 1892581) (lf 1892581)) (lf 3522881))) (node (node (node (lf 2617434119) (lf 878288798419763216) (lf 2617434119) (lf 2617434119)) (node (lf 105015105872015) (lf 9297933719155262193694) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 1107970730014720014) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 8707601875600417259542) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175854089) (lf 13087637548) (lf 26939175854089) (lf 26939175854089)) (node (lf 34638441930791) (lf 1008911876090232872) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544308434414017740820) (lf 882802294390292528) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577650871) (lf 135253218738246) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870386419851398) (lf 711647908646338576) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564843) (lf 7822338317239982850094) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 130851011411976) (lf 6510321741) (lf 6510321741)) (node (lf 3457297) (lf 7674737355146901635140) (lf 3457297) (lf 3457297))) (node (node (lf 31338833174565) (lf 116558702215208) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713432342661) (lf 123158993305676) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1044936275599491084) (lf 1876069) (lf 1876069)) (lf 3408207)))) (node (node (node (node (lf 90119) (lf 3539291) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 11678220334) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 10402988040) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 6125057700878335901710) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110510650499207) (lf 107214464581684) (lf 110510650499207) (lf 110510650499207)) (node (lf 11215841098488869093392) (lf 7527172388865490616350) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232104501263) (lf 891797948437413910) (lf 52232104501263) (lf 52232104501263)) (node (lf 1648378493627318350) (lf 114360215797796) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 114361021636744) (lf 963877535526600768) (lf 114361021636744) (lf 114361021636744)) (node (lf 135801968418983) (lf 6715398563727063498796) (lf 135801968418983) (lf 135801968418983)) (node (lf 12617996332616565440534) (lf 936857584546742342) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141304224653533) (lf 17181884534) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1302559) (lf 783705505234534416) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 12080234548) (lf 12953575599) (lf 12953575599)) (node (lf 6376054863) (lf 8560117987306438590472) (lf 6376054863) (lf 6376054863)) (node (lf 3309863) (lf 1153056758496673872) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 112160655654988) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035271) (lf 85222217662476) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 134150351650836) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797121270329483268) (lf 107212987547678) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12148170899) (lf 783720896249823272) (lf 12148170899) (lf 12148170899)) (node (lf 101553310987325458780586000) (lf 15838961772) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7852679253) (lf 107763951239216) (lf 7852679253) (lf 7852679253))) (node (node (lf 117110136283269) (lf 1597518) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655849) (lf 918828887218683948) (lf 3825655849) (lf 3825655849)) (node (lf 15101239497) (lf 140753058881640) (lf 15101239497) (lf 15101239497)) (node (lf 17249050849) (lf 6789194543922755797030) (lf 17249050849) (lf 17249050849))) (node (node (lf 1400995) (lf 7822338300747308433424) (lf 1400995) (lf 1400995)) (node (lf 106115691389105) (lf 116560447045686) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321425) (lf 1153049057083326472) (lf 15101321425) (lf 15101321425)) (lf 3522871))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169894) (lf 774706000279437342) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663051) (lf 698140415144149006) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 91269531746326) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 96217938911371) (lf 1597480) (lf 96217938911371) (lf 96217938911371)) (node (lf 99517816152213) (lf 1135002771930857512) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 1107975678689460260) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513849524) (lf 108864805060676) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 47832447049751) (lf 16913031292) (lf 47832447049751) (lf 47832447049751)) (node (lf 12886417588) (lf 9297969756748374245422) (lf 12886417588) (lf 12886417588)) (node (lf 1810643) (lf 82472499068936) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 9002947953457562779696) (lf 3178761) (lf 3178761))) (node (node (lf 88858040197222780681601030) (lf 954849992890810398) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 918844280381472840) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 13153894412) (lf 1876131) (lf 1876131)) (lf 3227973))) (node (node (node (lf 10134560903) (lf 918841536031588368) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715651750) (lf 95668115193886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886871749) (lf 747682760227078164) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 6789194535126662774806) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361882121) (lf 107214061289518) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258023) (lf 954873077803057192) (lf 65424633258023) (lf 65424633258023)) (node (lf 14295916693) (lf 1062946279485440048) (lf 14295916693) (lf 14295916693)) (node (lf 7986815033) (lf 130855843250256) (lf 7986815033) (lf 7986815033))) (node (node (lf 3825393673) (lf 7526983229984559317008) (lf 3825393673) (lf 3825393673)) (node (lf 1400987) (lf 1008901980485697582) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 6125057697579801018376) (lf 8389369933) (lf 8389369933)) (node (lf 3424537) (lf 8560226106682844512324) (lf 3424537) (lf 3424537))) (node (node (lf 26940786663433) (lf 138548935098408) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840311429) (lf 14362001486) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258149) (lf 1071971067906097164) (lf 7047258149) (lf 7047258149)) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 1135006072613863476) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 828747552714588168) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 1153018271159943182) (lf 7047274567) (lf 7047274567))) (node (node (lf 900799099506311300) (lf 112163273539660) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751783057) (lf 112160789856286) (lf 106114751783057) (lf 106114751783057)) (node (lf 100949364644899552838074382) (lf 1098963531296833558) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943791) (lf 134151425392676) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 1135012667535679552) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 95669054717996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577650899) (lf 1098987171132375110) (lf 16577650899) (lf 16577650899)) (node (lf 140754468831452) (lf 9002758795676143108132) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 86441664369572064459407374) (lf 7822230214356251344912) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 9298167918430513791028) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 8560172030501967134728) (lf 1843423) (lf 1843423)) (node (lf 3457325) (lf 9003083094431732973676) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907620) (lf 1135019266753396812) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128106595147913) (lf 96767425511436) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 7305739396888977145876) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863553039) (lf 10603749406) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 954857684640038952) (lf 1482805) (lf 1482805)) (node (lf 114912724066449) (lf 16510050422) (lf 114912724066449) (lf 114912724066449)) (node (lf 8389566517) (lf 130853695766576) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087049461892) (lf 14228676692) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543157) (lf 963864884029276204) (lf 4362543157) (lf 4362543157)) (node (lf 15034138824) (lf 1108019659154571380) (lf 15034138824) (lf 15034138824)) (node (lf 141304157438144) (lf 8560118003799113007142) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 88255274378863047984037892) (lf 9664315408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624272048) (lf 109964048269376) (lf 106115624272048) (lf 106115624272048)) (node (lf 17248821457) (lf 1153056753664835592) (lf 17248821457) (lf 17248821457)) (lf 3506491))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 131403519221931) (lf 864777994169024542) (lf 131403519221931) (lf 131403519221931)) (node (lf 13758980235) (lf 792718756098211854) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 127553416003606) (lf 16040943787) (lf 16040943787))) (node (node (lf 783705509597364358) (lf 918828887084204067) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025301) (lf 98961281417256) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 891803996086911014) (lf 14430134419) (lf 14430134419)) (node (lf 7986896951) (lf 130855037943876) (lf 7986896951) (lf 7986896951))) (node (node (lf 100615985488007) (lf 783712106733486096) (lf 100615985488007) (lf 100615985488007)) (node (lf 499739) (lf 100067235512366) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 91268592222216) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 1153052358302613552) (lf 3326217) (lf 3326217))) (node (node (lf 100617059360903) (lf 94568469332008) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412128261) (lf 117661166649416) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892515) (lf 15838576652) (lf 1892515) (lf 1892515)) (lf 3211591))) (node (node (node (lf 11208351879) (lf 954870333050617872) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 7084369466302363254814) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 891797948303196180) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 9002839852772854530070) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035389090457605750796) (lf 878307492533633076) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93696104730989123407855638) (lf 954875276826345512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443482325) (lf 936849887965347896) (lf 16443482325) (lf 16443482325)) (node (lf 206715971502136) (lf 129757942218856) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 153935386165268) (lf 774698303698042896) (lf 153935386165268) (lf 153935386165268)) (node (lf 8389140541) (lf 123156980039726) (lf 8389140541) (lf 8389140541)) (node (lf 15101304989) (lf 9002749773083725561864) (lf 15101304989) (lf 15101304989)) (node (lf 3408159) (lf 1153049061109858372) (lf 3408159) (lf 3408159))) (node (node (lf 57727112241161) (lf 918828892453175340) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 123159530176596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 6051207674188580175886) (lf 7852564517) (lf 7852564517)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1135007172125491254) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 1044920334828765192) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 1153052356020912142) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 1277987) (lf 1006739467) (lf 1006739467)) (node (lf 97318457409680) (lf 1008893184392675358) (lf 97318457409680) (lf 97318457409680)) (node (lf 44535523155985) (lf 11812429872) (lf 44535523155985) (lf 44535523155985)) (node (lf 111830139851395719213236274) (lf 101166210285606) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1220629) (lf 112161125417036) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 98967589650476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650887) (lf 1062963871671484496) (lf 16577650887) (lf 16577650887)) (node (lf 17248936159) (lf 8707691955289546227748) (lf 17248936159) (lf 17248936159))) (node (node (lf 999886538786652302) (lf 7527091316375616405520) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564831) (lf 105565330604086) (lf 1564831) (lf 1564831)) (node (lf 1826975) (lf 8560181037701221892104) (lf 1826975) (lf 1826975)) (lf 3211569))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 138548935098446) (lf 1433647) (lf 1433647)) (node (lf 15638012101) (lf 114359611817996) (lf 15638012101) (lf 15638012101)) (node (lf 7047028777) (lf 9076626827968315326484) (lf 7047028777) (lf 7047028777))) (node (node (lf 81604190059559036492267526) (lf 94568939094056) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864357) (lf 819750793317302312) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912656949392) (lf 792723704772952100) (lf 114912656949392) (lf 114912656949392)) (node (lf 139104664576181) (lf 107764488110136) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2080563219) (lf 14362894422) (lf 2080563219) (lf 2080563219)) (node (lf 4362543145) (lf 116559775957036) (lf 4362543145) (lf 4362543145)) (node (lf 1007709) (lf 1044909887320064008) (lf 1007709) (lf 1007709)) (node (lf 3219847) (lf 8707800042780114944038) (lf 3219847) (lf 3219847))) (node (node (lf 125906229502117) (lf 123154966773776) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441873584) (lf 963875879145553984) (lf 140750441873584) (lf 140750441873584)) (node (lf 942181) (lf 140747420631052) (lf 942181) (lf 942181)) (lf 3408193))) (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221903) (lf 6715389548831227346974) (lf 131403519221903) (lf 131403519221903)) (node (lf 42336231399437) (lf 936833944174329870) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478797) (lf 17181098006) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1187857) (lf 954870334929666092) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319124) (lf 1008906378532012072) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327135043605) (lf 1071947981182058534) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 114362497499206) (lf 16577880279) (lf 16577880279))) (node (node (lf 819742003734659206) (lf 85771571281936) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1007679) (lf 105564793733166) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 108860778528776) (lf 1663131) (lf 1663131)) (node (lf 3293453) (lf 9076689898154307928120) (lf 3293453) (lf 3293453))) (node (node (lf 1035923583015338118) (lf 105563585773608) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115941660810297348) (lf 13690847308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 2097164) (lf 1990851) (lf 1990851)) (lf 3391821))) (node (node (node (lf 13356032135) (lf 13087408144) (lf 13356032135) (lf 13356032135)) (node (lf 26941189365777) (lf 100066161770526) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062970472097464516) (lf 140747420688404) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1135037413930598572) (lf 1153035863883120662) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114908697059465) (lf 12080930868) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957911) (lf 138546787237928) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443416725) (lf 891820488761327684) (lf 16443416725) (lf 16443416725)) (node (lf 2072701) (lf 130857722298476) (lf 2072701) (lf 2072701))) (node (node (lf 253979) (lf 900799095143464976) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 7896071253637961613364) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 8560036922513145774088) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 1153035867104346182) (lf 3178789) (lf 3178789))) (node (node (lf 31338833158153) (lf 11544002604) (lf 31338833158153) (lf 31338833158153)) (node (lf 98530627489893313900199942) (lf 138553498501216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241477) (lf 101164599672846) (lf 15638241477) (lf 15638241477)) (lf 3424599))))) (node (node (node (node (node (lf 90117) (lf 3440987) (lf 90117) (lf 90117)) (node (lf 57727649128457) (lf 918829991964803118) (lf 57727649128457) (lf 57727649128457)) (node (lf 1035937878814244998) (lf 698136016694919176) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 130851414065166) (lf 16443547845) (lf 16443547845))) (node (node (lf 4899086345) (lf 107213927710764) (lf 4899086345) (lf 4899086345)) (node (lf 26941055115281) (lf 7896071241543333707806) (lf 26941055115281) (lf 26941055115281)) (node (lf 61028197556295) (lf 792718756635082774) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 101166076067876) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248256136) (lf 1008913531129298998) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101717107859607) (lf 15033172008) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1098986071620747332) (lf 1761367) (lf 1761367)) (node (lf 114852565098911132447113276) (lf 17181818990) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10537353364) (lf 774698305979777040) (lf 10537353364) (lf 10537353364)) (node (lf 4228309023) (lf 112162266251316) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 8560081958509419560968) (lf 6510338135) (lf 6510338135)) (node (lf 3162407) (lf 8781713142954398154832) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 918844285615964232) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595147973) (lf 140747891343368) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 114359142055956) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217707533) (lf 878296495940796446) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691421747) (lf 117658348077086) (lf 3691421747) (lf 3691421747)) (node (lf 44535388905489) (lf 13959913552) (lf 44535388905489) (lf 44535388905489)) (node (lf 1108019665060905138) (lf 135251071254566) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 99516339626117) (lf 1135019264605519939) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655861) (lf 8265006130714777223212) (lf 3825655861) (lf 3825655861)) (node (lf 15101255893) (lf 1062977065811017832) (lf 15101255893) (lf 15101255893)) (node (lf 140753998954686) (lf 1153049058962374692) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 319523) (lf 105562780467216) (lf 319523) (lf 319523)) (node (lf 1441187619047702576) (lf 9298077847537477845046) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348688) (lf 1153035862943596552) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (node (lf 61027123585063) (lf 15033663584) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035209) (lf 135250333057036) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638249672) (lf 1153049057888632852) (lf 15638249672) (lf 15638249672))) (node (node (lf 87420906365063) (lf 13086867496) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973740197) (lf 954858784151683112) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 1062939682415673380) (lf 5839167571) (lf 5839167571)) (node (lf 134705544077493) (lf 134152767569976) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 30238650327059) (lf 15033983072) (lf 30238650327059) (lf 30238650327059)) (node (lf 105565532897460) (lf 6715425586424339398702) (lf 105565532897460) (lf 105565532897460)) (node (lf 778267) (lf 7305577260705321746440) (lf 778267) (lf 778267)) (node (lf 3482023) (lf 1153052357631524902) (lf 3482023) (lf 3482023))) (node (node (lf 8412526040113556504708) (lf 864778000343236638) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 9298122889031309770816) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 11140382732) (lf 1925349) (lf 1925349)) (lf 3547567))) (node (node (node (lf 4764917767) (lf 774708755769425936) (lf 4764917767) (lf 4764917767)) (node (lf 131404458746023) (lf 7084333437505344225310) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947084) (lf 698140415546802196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788191944845590604) (lf 8707610882799672016918) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 44531361898505) (lf 1135014320024813612) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772698647) (lf 12885426216) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509764628) (lf 891809493645049904) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 135805189939383) (lf 17181491270) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7896026205551422750854) (lf 6346391609265000529936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 112161863598126) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 134149546344456) (lf 8389402717) (lf 8389402717)) (node (lf 3522833) (lf 8560181070686570725444) (lf 3522833) (lf 3522833))) (node (node (lf 22542605918217) (lf 117658213859368) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111478853765) (lf 138552156323916) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 1062950674377408524) (lf 7315726437) (lf 7315726437)) (lf 3440975)))) (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 3154485291) (lf 1135002774078980142) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 738675560167014408) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 8781388847497343172622) (lf 1892455) (lf 1892455))) (node (node (lf 110510650499205) (lf 107214598799414) (lf 110510650499205) (lf 110510650499205)) (node (lf 11215908654132547092496) (lf 900806792127774750) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 61028197523471) (lf 936833944711200790) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648378493627318318) (lf 127554355527716) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1543675923) (lf 12885426211) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418967) (lf 7527055302971760164908) (lf 135801968418967) (lf 135801968418967)) (node (lf 12618104422856248672278) (lf 1044943975603830854) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609204256988) (lf 6789149506826970382372) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10551960965571011592206) (lf 95667175669776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 1135006070466002996) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 8707691939896383438856) (lf 6376054815) (lf 6376054815)) (node (lf 3326247) (lf 8781713156148537688168) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 954875281658249292) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 1269772) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 135249863294996) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 954870333990141982) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 900814488306286632) (lf 16308936883) (lf 16308936883)) (node (lf 12396576851988690042896) (lf 15973179502) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 68727329415253) (lf 114361021104176) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 810733704834072708) (lf 138546787237955) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655849) (lf 7896125292435443646508) (lf 3825655849) (lf 3825655849)) (node (lf 123159665344712) (lf 1071986464089030764) (lf 123159665344712) (lf 123159665344712)) (node (lf 17249050817) (lf 8560081975002093977638) (lf 17249050817) (lf 17249050817))) (node (node (lf 1466531) (lf 112159850332176) (lf 1466531) (lf 1466531)) (node (lf 141300197744825) (lf 117659958689846) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821471) (lf 9003074032256896827400) (lf 17248821471) (lf 17248821471)) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169870) (lf 783713199668396062) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302231115) (lf 10403037198) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 96767089967126) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 138551552344104) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322573477) (lf 864790088797028392) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309199059) (lf 792724804284579878) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 114362363281476) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985488019) (lf 711654512695427088) (lf 100615985488019) (lf 100615985488019)) (node (lf 516157) (lf 7527091332868290822190) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 7674521149379438624776) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 9076734929752535203888) (lf 3211529) (lf 3211529))) (node (node (lf 88859811084653856798556166) (lf 963857192145567774) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 112163608428616) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 13288128524) (lf 1925351) (lf 1925351)) (lf 3293509))) (node (node (node (lf 11208302727) (lf 79170072240144) (lf 11208302727) (lf 11208302727)) (node (lf 8781442908838841073806) (lf 7084360459103108497438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301381) (lf 792718756500865044) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639725) (lf 1153018271696814102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44533509398541) (lf 1008913530592428078) (lf 44533509398541) (lf 44533509398541)) (node (lf 65424633159703) (lf 13422362664) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 1071953478740197424) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852597305) (lf 134154378182736) (lf 7852597305) (lf 7852597305))) (node (node (lf 3825377289) (lf 711647911196475408) (lf 3825377289) (lf 3825377289)) (node (lf 104465551409306) (lf 11677581358) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101305045) (lf 6789140484234552836104) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 8707800059272789360708) (lf 3490073) (lf 3490073))) (node (node (lf 57727649128487) (lf 810742501396086828) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172896167502018) (lf 15033172046) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 1062977062656868364) (lf 7315693637) (lf 7315693637)) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 864791194482769974) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 882790748243132424) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 8707800029585975410702) (lf 7047274535) (lf 7047274535))) (node (node (lf 109960357789828) (lf 13087506510) (lf 109960357789828) (lf 109960357789828)) (node (lf 106114751766673) (lf 9298077834343338311710) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 1107970730551590934) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 135250937036836) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 918844288233209928) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 9297942734051098345516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134423) (lf 1107994370387132486) (lf 14430134423) (lf 14430134423)) (node (lf 139104597410012) (lf 1153012775078117412) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 105014031999119) (lf 98965710602256) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564855) (lf 138550545711156) (lf 1564855) (lf 1564855)) (node (lf 15101321375) (lf 8707745983091911983112) (lf 15101321375) (lf 15101321375)) (node (lf 3359023) (lf 1153052362329145452) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (node (lf 129754184655018) (lf 116558702215246) (lf 129754184655018) (lf 129754184655018)) (node (lf 14027399365) (lf 101165472088076) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266164902) (lf 7674674278363839266836) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43432789794827) (lf 13087522846) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638579237) (lf 1008900880973791272) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085556881) (lf 16509788278) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852433461) (lf 134152230699056) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957683957892) (lf 1135023662652096579) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 11543363628) (lf 4362543157) (lf 4362543157)) (node (lf 15034122440) (lf 9126903816) (lf 15034122440) (lf 15034122440)) (node (lf 3162371) (lf 8707691956389057855526) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 1134986279256702992) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231119024) (lf 918839882334961728) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564942032) (lf 9529573388) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522875))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 105015240155303) (lf 900806791724859422) (lf 105015240155303) (lf 105015240155303)) (node (lf 1053954476615417994) (lf 828747553117241358) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15772246187) (lf 129752439291926) (lf 15772246187) (lf 15772246187))) (node (node (lf 783713206245908618) (lf 918828892922937388) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702322458773) (lf 864791188308672552) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 936839992360697894) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986798647) (lf 134153572876356) (lf 7986798647) (lf 7986798647))) (node (node (lf 118208171532423) (lf 810733704497758224) (lf 118208171532423) (lf 118208171532423)) (node (lf 1007677) (lf 9297978763947629002798) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 96766150443016) (lf 1826971) (lf 1826971)) (node (lf 3178765) (lf 8560172056890246201400) (lf 3178765) (lf 3178765))) (node (node (lf 127005875364007) (lf 95667980976168) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943860034904130) (lf 123158724870216) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990891) (lf 15972810764) (lf 1990891) (lf 1990891)) (lf 3227975))) (node (node (node (lf 13355835527) (lf 963877532305375248) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 7527091324072197799966) (lf 1450033) (lf 1450033)) (node (lf 990906280989769924) (lf 936833944576983060) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 130307497500845) (lf 9076626829067826954262) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10035389090457605750792) (lf 98966985883700) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93696104703966975552176150) (lf 963882476215304232) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832803989) (lf 1044936279022436408) (lf 14832803989) (lf 14832803989)) (node (lf 1024123) (lf 130857453863016) (lf 1024123) (lf 1024123))) (node (node (lf 153935386165256) (lf 783705503087001616) (lf 153935386165256) (lf 153935386165256)) (node (lf 4094074925) (lf 138550143057966) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 1153011673687425032) (lf 14832804045) (lf 14832804045)) (node (lf 3440927) (lf 1153051260133146692) (lf 3440927) (lf 3440927))) (node (node (lf 31339370061861) (lf 94568469610540) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172895966150788) (lf 9298167936022699835476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 90169483231246) (lf 6778560549) (lf 6778560549)) (lf 3539285)))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 105563585888320) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 1062934733338279944) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 82473304375316) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 1335452) (lf 11476787339) (lf 11476787339)) (node (lf 864788446912544912) (lf 10603839518) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53331750412361) (lf 12349300792) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 107763280150566) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704687637) (lf 112163272900684) (lf 5704687637) (lf 5704687637)) (node (lf 9076653868811560468630) (lf 9297969755648862617644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430036119) (lf 1071971070926241872) (lf 14430036119) (lf 14430036119)) (node (lf 17248936127) (lf 8707745998485074772004) (lf 17248936127) (lf 17248936127))) (node (node (lf 999903581552459926) (lf 819734302253563920) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 900819986267308086) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 8707754990291166740488) (lf 1843297) (lf 1843297)) (lf 3244337))) (node (node (node (lf 4630618117) (lf 3539315) (lf 4630618117) (lf 4630618117)) (node (lf 34637904994343) (lf 14228357204) (lf 34637904994343) (lf 34637904994343)) (node (lf 13490495625) (lf 127553751547916) (lf 13490495625) (lf 13490495625)) (node (lf 13282128667113555558440) (lf 1153022669609173012) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81605370651179753903570950) (lf 107213926793256) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 64324987297813) (lf 864786790262095912) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329734800) (lf 828752501791981604) (lf 123159329734800) (lf 123159329734800)) (node (lf 134706483601589) (lf 108863999754296) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3691175955) (lf 1135024766928781398) (lf 3691175955) (lf 3691175955)) (node (lf 4362543145) (lf 117659287601196) (lf 4362543145) (lf 4362543145)) (node (lf 761883) (lf 1062924286097981448) (lf 761883) (lf 761883)) (node (lf 3293443) (lf 8707908129171172032550) (lf 3293443) (lf 3293443))) (node (node (lf 810742502000967812) (lf 138548129792016) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 565315) (lf 12885540928) (lf 565315) (lf 565315)) (node (lf 827427) (lf 738672804676943884) (lf 827427) (lf 827427)) (lf 3440961))) (node (node (node (lf 1543626759) (lf 3539325) (lf 1543626759) (lf 1543626759)) (node (lf 96218744414351) (lf 7084324430306089467934) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 1044920335231418382) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930564993069) (lf 7231862349700968775702) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9346855575561) (lf 963877534184423468) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098977826827436180) (lf 12214255656) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12544308438262509879364) (lf 1107976778201088038) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880247) (lf 127556637229126) (lf 16577880247) (lf 16577880247))) (node (node (lf 963857191810515078) (lf 954848892573876240) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 417835) (lf 7527172397661583638574) (lf 417835) (lf 417835)) (node (lf 999920077649821850) (lf 114358336749576) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3162383) (lf 8560226100085774745656) (lf 3162383) (lf 3162383))) (node (node (lf 1035927981061849222) (lf 109961632350248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 1135019264605536332) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 936838887815544844) (lf 1990819) (lf 1990819)) (lf 3457357))) (node (node (node (lf 7305658333200028598407) (lf 1134986279256612880) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416622121) (lf 9297978755151535980574) (lf 35737416622121) (lf 35737416622121)) (node (lf 1062970472298815684) (lf 140747421474836) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1067481769849749676) (lf 8707908120375079010326) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114910844559503) (lf 1135014320561684532) (lf 114910844559503) (lf 114910844559503)) (node (lf 135802102669491) (lf 1008922871206674472) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206597) (lf 936856485035114564) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020088513050675347548) (lf 134156257230956) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1286299) (lf 918813493921382416) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 105565196386356) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 8707610875103090622472) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 8707908146763358076998) (lf 3195173) (lf 3195173))) (node (node (lf 57728185999397) (lf 1135001674567352364) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217785703672605851654) (lf 91269867986982) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 107761669537806) (lf 15638241445) (lf 15638241445)) (lf 3473751))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 155653) (lf 155653)) (node (lf 57728185999369) (lf 963865988238589998) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486466154191170060422) (lf 698139315229851656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 135249460641806) (lf 16443547813) (lf 16443547813))) (node (node (lf 4899282953) (lf 95668451639342) (lf 4899282953) (lf 4899282953)) (node (lf 35737416605713) (lf 105563719991326) (lf 35737416605713) (lf 35737416605713)) (node (lf 43435743043599) (lf 828747553654112278) (lf 43435743043599) (lf 43435743043599)) (node (lf 61030076637231) (lf 107763145932836) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 114361021636750) (lf 12215148598) (lf 114361021636750) (lf 114361021636750)) (node (lf 135802102669479) (lf 1135030259721961512) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 1107993270875504708) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304224719085) (lf 135256305746036) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 120956816408724) (lf 94567664025616) (lf 120956816408724) (lf 120956816408724)) (node (lf 4228243487) (lf 9298077846437966217268) (lf 4228243487) (lf 4228243487)) (node (lf 6510338127) (lf 1153018270757289992) (lf 6510338127) (lf 6510338127)) (node (lf 3211559) (lf 1153051260938453072) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 109961632399432) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 110514274869385) (lf 85221680726028) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 127553281785876) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652990688889487364) (lf 878301993499017246) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7717953587) (lf 123155906297886) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395921) (lf 13959651408) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 17181229094) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670533) (lf 1335374) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543159) (lf 105564659515436) (lf 4362543159) (lf 4362543159)) (node (lf 14430150857) (lf 1071984265065775208) (lf 14430150857) (lf 14430150857)) (node (lf 140753462083774) (lf 9003074047650059616292) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 1351843) (lf 109960827043856) (lf 1351843) (lf 1351843)) (node (lf 1441187619047669808) (lf 954863182198456374) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 193520556818512) (lf 8707908112678497615880) (lf 193520556818512) (lf 193520556818512)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 1135030261869674592) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012041) (lf 17181138956) (lf 15638012041) (lf 15638012041)) (node (lf 15638233288) (lf 1153055654958497812) (lf 15638233288) (lf 15638233288))) (node (node (lf 96216999387271) (lf 123158389325864) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973740181) (lf 1008901980485435432) (lf 101716973740181) (lf 101716973740181)) (node (lf 7718215763) (lf 1071946881670430756) (lf 7718215763) (lf 7718215763)) (node (lf 1135041812513980628) (lf 135252279214136) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 47830836371475) (lf 16912769148) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416630964) (lf 7527082325669036064814) (lf 12416630964) (lf 12416630964)) (node (lf 104576584825608356753915930) (lf 7674512142180183867400) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3547567) (lf 8560118009296671146032) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 918821195871780894) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 123158187999296) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 11811553292) (lf 1990885) (lf 1990885)) (lf 3178821))) (node (node (node (lf 4765048839) (lf 774698305241579536) (lf 4765048839) (lf 4765048839)) (node (lf 131403384938639) (lf 783713201815928862) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 10403086356) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788191944845590572) (lf 9002758787979561713686) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 44533509398543) (lf 900815593925050414) (lf 44533509398543) (lf 44533509398543)) (node (lf 65424767508519) (lf 918844280247222312) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916741) (lf 936845489918836784) (lf 14295916741) (lf 14295916741)) (node (lf 1112522164304265398) (lf 127557308317776) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1543675913) (lf 6641539514444890226704) (lf 1543675913) (lf 1543675913)) (node (lf 1466539) (lf 9298077843139431333934) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 135249057988616) (lf 6241820749) (lf 6241820749)) (node (lf 3375385) (lf 9002902928456405270596) (lf 3375385) (lf 3375385))) (node (node (lf 57727112241189) (lf 123155772080168) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377247941) (lf 14227767374) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 936857579513495564) (lf 7852597349) (lf 7852597349)) (lf 3457359)))) (node (node (node (node (lf 155659) (lf 3375457) (lf 155659) (lf 155659)) (node (lf 11745468587) (lf 98966516121652) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 747682759421771784) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 1153011674090078222) (lf 7449944167) (lf 7449944167))) (node (node (lf 79174032212100) (lf 105563585798208) (lf 79174032212100) (lf 79174032212100)) (node (lf 106114751783085) (lf 109961766567966) (lf 106114751783085) (lf 106114751783085)) (node (lf 100948774286038799349235726) (lf 1044920335768289302) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503516619794991923246) (lf 129753378816036) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 783720898397323308) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856248573974) (lf 1062958374113345606) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140754468897004) (lf 8560036937906308562980) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 10551960982613777399830) (lf 9297942718657935556624) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581247) (lf 8265096207105371308084) (lf 1581247) (lf 1581247)) (node (lf 6375989279) (lf 7305793433487435923464) (lf 6375989279) (lf 6375989279)) (node (lf 3457321) (lf 1153051262549065832) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1089541) (lf 3195245) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 1008918477186793548) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012103) (lf 90170355646476) (lf 15638012103) (lf 15638012103)) (node (lf 16577781959) (lf 17181081620) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603766799) (lf 963877533244899358) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308953267) (lf 918828887084204072) (lf 16308953267) (lf 16308953267)) (node (lf 12396644407632368042000) (lf 16375832692) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 64329148440629) (lf 127555160834096) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 954848892909928580) (lf 14228414548) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 466999) (lf 112161729380396) (lf 466999) (lf 466999)) (node (lf 15034138836) (lf 1099009161364930670) (lf 15034138836) (lf 15034138836)) (node (lf 17248821441) (lf 8707655927592038826022) (lf 17248821441) (lf 17248821441))) (node (node (lf 1351717) (lf 9298077826646756917264) (lf 1351717) (lf 1351717)) (node (lf 141300197744817) (lf 123157516910646) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101305041) (lf 1153051256106614792) (lf 15101305041) (lf 15101305041)) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 97318524510375) (lf 810734797835272222) (lf 97318524510375) (lf 97318524510375)) (node (lf 5302214667) (lf 738675560569667598) (lf 5302214667) (lf 5302214667)) (node (lf 15906726059) (lf 101165136543766) (lf 15906726059) (lf 15906726059))) (node (node (lf 6420178585566483398790) (lf 783720904101576748) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973625493) (lf 900818886352863272) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 828753601303609382) (lf 14295916691) (lf 14295916691)) (node (lf 1135041811574325428) (lf 127556503011396) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118208171532435) (lf 85771570970640) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 819750794927980590) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 8707538817509052563464) (lf 1810587) (lf 1810587)) (node (lf 3227913) (lf 1153049059767681072) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120682653817520134) (lf 10604478494) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 963880277192065096) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 13959299084) (lf 1990887) (lf 1990887)) (lf 3342661))) (node (node (node (lf 13355786375) (lf 107212048023568) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959783715651726) (lf 810734799580200990) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323589) (lf 828747553519894548) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 7674674279463350894614) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44533509398537) (lf 11678277678) (lf 44533509398537) (lf 44533509398537)) (node (lf 93694038668630720082395158) (lf 1135017065582231592) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 882806692436803640) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716105818168) (lf 135253889826896) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1261038683465875464) (lf 86871082516496) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362575925) (lf 1135002771931119662) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 8560027915313891016712) (lf 15101305037) (lf 15101305037)) (node (lf 3522841) (lf 1153035866970128452) (lf 3522841) (lf 3522841))) (node (node (lf 31338833174537) (lf 819749700650844204) (lf 31338833174537) (lf 31338833174537)) (node (lf 7822338331541218279556) (lf 16912449614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 140753058463756) (lf 7315693605) (lf 7315693605)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 963870386285101110) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 891797947497889800) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 8707908115977032499214) (lf 7449927751) (lf 7449927751))) (node (node (lf 109960827576454) (lf 116561320050772) (lf 109960827576454) (lf 109960827576454)) (node (lf 864788446912544912) (lf 954849988058923038) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535523156041) (lf 11007123492) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407344877742) (lf 17181212708) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161207443) (lf 13423370312) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 7084360466799689891884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038151) (lf 140750777180230) (lf 14967038151) (lf 14967038151)) (node (lf 17249001711) (lf 1153018272636338212) (lf 17249001711) (lf 17249001711))) (node (node (lf 122606218043535) (lf 9297969740255699828752) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 864791189248278582) (lf 12819226783) (lf 12819226783)) (node (lf 1827031) (lf 1153029265873731592) (lf 1827031) (lf 1827031)) (lf 3457327))) (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (node (lf 129753983303844) (lf 117658213859406) (lf 129753983303844) (lf 129753983303844)) (node (lf 128107132035269) (lf 107762541953036) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 8560117993903508357140) (lf 1908841) (lf 1908841))) (node (node (lf 43432789794823) (lf 1134993975838007326) (lf 43432789794823) (lf 43432789794823)) (node (lf 33538930286629) (lf 11543085096) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085524113) (lf 2097307) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329169461) (lf 135251742343216) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087519248516) (lf 1135023667417153620) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3825639465) (lf 1135001672419491884) (lf 3825639465) (lf 3825639465)) (node (lf 778333) (lf 828737101985054728) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 8707745999584586399782) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044026257412) (lf 9298113855443775946768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922744) (lf 112163071557696) (lf 140750441922744) (lf 140750441922744)) (node (lf 843877) (lf 936826793187459084) (lf 843877) (lf 843877)) (lf 3350935))) (node (node (node (lf 1543577607) (lf 3441021) (lf 1543577607) (lf 1543577607)) (node (lf 97318524477583) (lf 1008893184392364062) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 882790748645785614) (lf 1679437) (lf 1679437)) (node (lf 1071986469458493610) (lf 130851950936086) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 783713206245908614) (lf 918841537910636588) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 828761849185206420) (lf 918834384642424872) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1744981) (lf 1044926383417786406) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 135253084520516) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782210711) (lf 819740903752515600) (lf 118209782210711) (lf 118209782210711)) (node (lf 516147) (lf 864786791201767470) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 101164197019656) (lf 1728715) (lf 1728715)) (node (lf 3195149) (lf 7674737348549831868472) (lf 3195149) (lf 3195149))) (node (node (lf 819750800901554310) (lf 98966515908648) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926090784102505085681668) (lf 138551887888456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925315) (lf 16375513100) (lf 1925315) (lf 1925315)) (lf 3293511))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 11208417415) (lf 11208417415)) (node (lf 26941189365801) (lf 819741998834958366) (lf 26941189365801) (lf 26941189365801)) (node (lf 1062963875027697860) (lf 1044920335634071572) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104127393965) (lf 9002902903167637831702) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10035389090457605734408) (lf 954862082686738484) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93696104730989123407757334) (lf 13690830888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443416773) (lf 1071957876786708536) (lf 16443416773) (lf 16443416773)) (node (lf 1007731) (lf 135255500439656) (lf 1007731) (lf 1007731))) (node (node (lf 153935386148872) (lf 819734300642836496) (lf 153935386148872) (lf 153935386148872)) (node (lf 8389107765) (lf 7084369478396991160372) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 6494001586253917896712) (lf 16980353237) (lf 16980353237)) (node (lf 3473695) (lf 8560226107782356140102) (lf 3473695) (lf 3473695))) (node (node (lf 26940786647049) (lf 963864888726962220) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 138552693194836) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 91268994875406) (lf 15906709733) (lf 15906709733)) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 963875883843240000) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 1071941932593037320) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 7674521155976508391444) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 1278019) (lf 13624270987) (lf 13624270987)) (node (lf 105564995960976) (lf 1134993975838097438) (lf 105564995960976) (lf 105564995960976)) (node (lf 44535523123217) (lf 13154607172) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662547) (lf 114360350015526) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626131) (lf 13691543628) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 7527091331768779194412) (lf 1515577) (lf 1515577)) (node (lf 16577650839) (lf 1098992668690514000) (lf 16577650839) (lf 16577650839)) (node (lf 16577847519) (lf 8781541981979301953572) (lf 16577847519) (lf 16577847519))) (node (node (lf 999903581552459918) (lf 100065222246416) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806208975238779568176) (lf 109963377180726) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348688) (lf 1153030365385375752) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309873))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 26941189316623) (lf 1135023664799907924) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595131529) (lf 129752774836236) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 8707800032884510294036) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81605370723237347941498886) (lf 95668450738216) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337380) (lf 900815587817930792) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329702032) (lf 882795697320525860) (lf 123159329702032) (lf 123159329702032)) (node (lf 139104664461525) (lf 114361557975096) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3691241495) (lf 15033172003) (lf 3691241495) (lf 3691241495)) (node (lf 532537) (lf 123156845821996) (lf 532537) (lf 532537)) (node (lf 778323) (lf 78074452492296) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 9003056034351061729318) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682631049378) (lf 86871887904798) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 581699) (lf 7896161332227578953792) (lf 581699) (lf 581699)) (node (lf 843843) (lf 936831191234035724) (lf 843843) (lf 843843)) (lf 3473729))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 7527046288075924013086) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 1062934733740933134) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792429645) (lf 7305649325995941199894) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 26939175854093) (lf 11543085091) (lf 26939175854093) (lf 26939175854093)) (node (lf 1098979476296204436) (lf 918839882200645672) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12544200348022960848916) (lf 140748629696550) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577781975) (lf 129755660517446) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870386419851410) (lf 10470162448) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 94905178124558540946620442) (lf 109962840309806) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 127552476479496) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 1153035866164822072) (lf 3244303) (lf 3244303))) (node (node (lf 8486322024707295297670) (lf 112160655638568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 116561923440716) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 1062939679260966924) (lf 1597603) (lf 1597603)) (lf 3490125))) (node (node (node (lf 1122313) (lf 1135014318145765392) (lf 1122313) (lf 1122313)) (node (lf 26941189333009) (lf 7527136360068471586846) (lf 26941189333009) (lf 26941189333009)) (node (lf 61028331806791) (lf 10403102742) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135037413930401964) (lf 1153049058022850582) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 114910844559497) (lf 878307492667850806) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015777091751) (lf 14227767336) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330671253) (lf 1044942876092203076) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088513050675347516) (lf 135255768875116) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1302683) (lf 79170072018960) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 900818886755680308) (lf 4362592303) (lf 4362592303)) (node (lf 16980353181) (lf 9002758780282980319240) (lf 16980353181) (lf 16980353181)) (node (lf 3227941) (lf 1153049061244076102) (lf 3227941) (lf 3227941))) (node (node (lf 57727112224777) (lf 810743600907714606) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821732469624815622) (lf 130852286586990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 108861181181966) (lf 16443613413) (lf 16443613413)) (lf 3539287))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 286725) (lf 286725)) (node (lf 89464347826477860678582280) (lf 1008901984512376878) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1035945575395639430) (lf 698140414741495816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 17181032462) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760605864921497911300) (lf 107214061928494) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416572945) (lf 9298023791147809767454) (lf 35737416572945) (lf 35737416572945)) (node (lf 61029271330887) (lf 882790749182656534) (lf 61029271330887) (lf 61029271330887)) (node (lf 61029808201775) (lf 108862657576996) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 936845489248256136) (lf 13087719478) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 135802102669463) (lf 16912449576) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 140750642962500) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224719069) (lf 17181868148) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14765236378) (lf 9297933711458680799248) (lf 14765236378) (lf 14765236378)) (node (lf 12953575607) (lf 954862082686828596) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 7674674271766769500168) (lf 6510338079) (lf 6510338079)) (node (lf 3227943) (lf 1153055658985029712) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3342697) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 13423050824) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399367) (lf 85222083428364) (lf 14027399367) (lf 14027399367)) (node (lf 16577847527) (lf 129752305074196) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017446539126980612) (lf 878307491057238046) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 138549069316126) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 15570526312) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389566579) (lf 101166881374256) (lf 8389566579) (lf 8389566579))) (node (node (lf 117110136348821) (lf 639043) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543159) (lf 7527172396562072010796) (lf 4362543159) (lf 4362543159)) (node (lf 15101255881) (lf 1108013062084804712) (lf 15101255881) (lf 15101255881)) (node (lf 135255903944894) (lf 1153052357497307172) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1368227) (lf 918813494055895056) (lf 1368227) (lf 1368227)) (node (lf 1441187618913452080) (lf 12214452278) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 193520556802128) (lf 9003056017858387312648) (lf 193520556802128) (lf 193520556802128)) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 91276186993368266130636814) (lf 16912711804) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560226109437932765320) (lf 698139315632504846) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 90170020102166) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938927759) (lf 1335336) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025331) (lf 11677319208) (lf 134702591025331) (lf 134702591025331)) (node (lf 5704933395) (lf 1098968479434702884) (lf 5704933395) (lf 5704933395)) (node (lf 1135041812513980596) (lf 17181376568) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47832446984211) (lf 16912449603) (lf 47832446984211) (lf 47832446984211)) (node (lf 12886417590) (lf 98967723868206) (lf 12886417590) (lf 12886417590)) (node (lf 1827037) (lf 8559955857719852957704) (lf 1827037) (lf 1827037)) (node (lf 3383707) (lf 8560226095687728234544) (lf 3383707) (lf 3383707))) (node (node (lf 30239724216359) (lf 86871888216094) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 138551351017536) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 12348489740) (lf 1876163) (lf 1876163)) (lf 3195205))) (node (node (node (lf 9597689991) (lf 878296495001272336) (lf 9597689991) (lf 9597689991)) (node (lf 7010555477762724118670) (lf 8264925058224903012382) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323595) (lf 738675560972320788) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429720636300764741676) (lf 1153012774138593302) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 26939175837705) (lf 95668451000366) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424767508503) (lf 109956397858856) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443416787) (lf 1044931880975925296) (lf 16443416787) (lf 16443416787)) (node (lf 7986913385) (lf 129756331606096) (lf 7986913385) (lf 7986913385))) (node (node (lf 3825393685) (lf 7084261372214724771856) (lf 3825393685) (lf 3825393685)) (node (lf 1466523) (lf 954858784151945262) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 17180983304) (lf 8389369941) (lf 8389369941)) (node (lf 3408153) (lf 1153030369411907652) (lf 3408153) (lf 3408153))) (node (node (lf 31339370061863) (lf 1277992) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747289221) (lf 1135023662652096590) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 1044949469739221004) (lf 7047258181) (lf 7047258181)) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 12080873524) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 792718755695558664) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 1153012773601722382) (lf 7986815079) (lf 7986815079))) (node (node (lf 900799099506311300) (lf 109964250284104) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318524526737) (lf 918821190637289502) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364644900102929465358) (lf 1071941933532561430) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1648378493358686254) (lf 130852890460196) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 8264925065921484406828) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134471) (lf 1071965573368102982) (lf 14430134471) (lf 14430134471)) (node (lf 140754468896988) (lf 8707610890496253411364) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 10551960982613777399822) (lf 810727102998806544) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 123157382692916) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 7674728314962298044424) (lf 15101321431) (lf 15101321431)) (node (lf 3391789) (lf 1153056760107286632) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3244397) (lf 872488965) (lf 872488965)) (node (lf 96768634470564) (lf 13691486284) (lf 96768634470564) (lf 96768634470564)) (node (lf 13490512009) (lf 91269867290636) (lf 13490512009) (lf 13490512009)) (node (lf 16577781927) (lf 6789140490831622602772) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 10940039198) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929043885775664726162) (lf 94563234840616) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 16509747227) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566549) (lf 129754184122416) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087519248530) (lf 14227767363) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737953542185) (lf 9298077842039919706156) (lf 35737953542185) (lf 35737953542185)) (node (lf 14363033800) (lf 1108016360619688046) (lf 14363033800) (lf 14363033800)) (node (lf 141304224555201) (lf 1153018272770555942) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 29140078370853) (lf 954842291477528592) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197695665) (lf 138550679928886) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821469) (lf 1153055654153191432) (lf 17248821469) (lf 17248821469)) (lf 3473723))) (node (node (node (lf 882795696851320965) (lf 3375485) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 97318524510351) (lf 819741997224230942) (lf 97318524510351) (lf 97318524510351)) (node (lf 15772262603) (lf 747682759824424974) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 114359276273686) (lf 16040943819) (lf 16040943819))) (node (node (lf 711647915559436422) (lf 878297596391964716) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025317) (lf 918833285130780712) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 882796796832153638) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 129755526299716) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 774704907478728720) (lf 118209782145171) (lf 118209782145171)) (node (lf 499755) (lf 8264961095818015064110) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 90169080578056) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 9003074054247129382960) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120685952352403462) (lf 1134993977985957918) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042086981) (lf 13422411848) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 15570108428) (lf 1892547) (lf 1892547)) (lf 3162439))) (node (node (node (lf 10134610055) (lf 954842291477438480) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715618958) (lf 98966650126366) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 882790749048438804) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 8560117995003019984918) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10035389073414974177288) (lf 1135002771931029550) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730989123407855654) (lf 112155421147176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832804037) (lf 891813891691561016) (lf 14832804037) (lf 14832804037)) (node (lf 206716105719864) (lf 17181573200) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 153933104447496) (lf 9297870661063897497616) (lf 153933104447496) (lf 153933104447496)) (node (lf 4362575917) (lf 116559910174766) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 8707601867903835865096) (lf 16980386013) (lf 16980386013)) (node (lf 3359007) (lf 8707908145663846449220) (lf 3359007) (lf 3359007))) (node (node (lf 57728185999399) (lf 864785696924631084) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 117661971955796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 82472901722126) (lf 7852564549) (lf 7852564549)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 12215091254) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 936833943771676680) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 1153051256509267982) (lf 7449927719) (lf 7449927719))) (node (node (lf 109960827576452) (lf 117660831678550) (lf 109960827576452) (lf 109960827576452)) (node (lf 105564995961004) (lf 963857187447881758) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750412365) (lf 11141341222) (lf 53331750412365) (lf 53331750412365)) (node (lf 1990771) (lf 96768163708966) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 1135017070347386952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 7822230229749414133804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967038103) (lf 1044949473161969744) (lf 14967038103) (lf 14967038103)) (node (lf 17249001695) (lf 8560118002699601379364) (lf 17249001695) (lf 17249001695))) (node (node (lf 855771350710796430) (lf 7084369458605781860368) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564847) (lf 7896071254737473241142) (lf 1564847) (lf 1564847)) (node (lf 14967038111) (lf 7674737322161552801800) (lf 14967038111) (lf 14967038111)) (lf 3178801))) (node (node (node (lf 1409392645) (lf 3342703) (lf 1409392645) (lf 1409392645)) (node (lf 129754184655012) (lf 1278030) (lf 129754184655012) (lf 129754184655012)) (node (lf 114912455598217) (lf 108862053597196) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274537) (lf 9002839851673342902292) (lf 7047274537) (lf 7047274537))) (node (node (lf 43433863667727) (lf 1135014319085289502) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638464533) (lf 810743593928343592) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 747687708499165220) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576213) (lf 17181311024) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (node (lf 466997) (lf 8265096202707324796972) (lf 466997) (lf 466997)) (node (lf 761939) (lf 891787497707765768) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 8560226090190170095654) (lf 3195139) (lf 3195139))) (node (node (lf 99517413499013) (lf 117657408552976) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922736) (lf 9298077853035035983936) (lf 140750441922736) (lf 140750441922736)) (node (lf 876645) (lf 140747017928716) (lf 876645) (lf 876645)) (lf 3375425))) (node (node (node (lf 2617319431) (lf 3473789) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221927) (lf 10603528222) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551710789) (lf 891797947900542990) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 135249997512726) (lf 1941613) (lf 1941613))) (node (node (lf 783713206178758790) (lf 107213927071788) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098979476296319140) (lf 100060793061416) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 64327135158341) (lf 1062940781927301158) (lf 64327135158341) (lf 64327135158341)) (node (lf 13798700558169410289718) (lf 17181474884) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782145159) (lf 864776900026302480) (lf 118209782145159) (lf 118209782145159)) (node (lf 516139) (lf 8265006131814288850990) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 107761266884616) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 8560181064089500958776) (lf 3244301) (lf 3244301))) (node (node (lf 1035927981531652258) (lf 100066027552808) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681079912863791333380) (lf 954875276826361932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 16509747212) (lf 1925283) (lf 1925283)) (lf 3342663))) (node (node (node (lf 13355901063) (lf 9664225296) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622125) (lf 8264961087021922041886) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472298815690) (lf 1071941933398343700) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1135037413930598604) (lf 8707800033984021921814) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 97316511015049) (lf 954870335466537012) (lf 97316511015049) (lf 97316511015049)) (node (lf 101717107957927) (lf 639016) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295802005) (lf 1107986673805738040) (lf 14295802005) (lf 14295802005)) (node (lf 1007723) (lf 17181769832) (lf 1007723) (lf 1007723))) (node (node (lf 1269787) (lf 864770297587630096) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 100067638165556) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 6789149491433807593480) (lf 14832803997) (lf 14832803997)) (node (lf 3522847) (lf 8707800060372300988486) (lf 3522847) (lf 3522847))) (node (node (lf 57727649128485) (lf 1008900885000749100) (lf 57727649128485) (lf 57727649128485)) (node (lf 47834058006599) (lf 123159664394326) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 96766553096206) (lf 16443580645) (lf 16443580645)) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 12886179904) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614661) (lf 1098963530357309448) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 96766955749396) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 1597596) (lf 13624500363) (lf 13624500363)) (node (lf 105564995944592) (lf 116558836432926) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750412305) (lf 13288824902) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 127554489745446) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670547) (lf 13690830915) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772813353) (lf 100067101294636) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 1107999867945271376) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999085790) (lf 8707908128071660404772) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 8191210140077751713934) (lf 7527136352371890192400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 918834384776822838) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348688) (lf 8560226073697495678984) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391797))) (node (node (node (lf 4630683653) (lf 3309943) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060967) (lf 14362574934) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638077641) (lf 130852286480396) (lf 15638077641) (lf 15638077641)) (node (lf 15638249700) (lf 1153035863748902932) (lf 15638249700) (lf 15638249700))) (node (node (lf 87420906365067) (lf 109955995164712) (lf 87420906365067) (lf 87420906365067)) (node (lf 93091568025198314593337364) (lf 918829986595848232) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008921229187940496) (lf 891802896575283236) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664461493) (lf 127555697705016) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838725143) (lf 15033720928) (lf 5838725143) (lf 5838725143)) (node (lf 466985) (lf 9298167914032467279916) (lf 466985) (lf 466985)) (node (lf 778315) (lf 81372987424776) (lf 778315) (lf 778315)) (node (lf 3416479) (lf 1153049059096592422) (lf 3416479) (lf 3416479))) (node (node (lf 1026915284114751620) (lf 774706007795662878) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 614467) (lf 116561118134336) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 1062931982679457804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506497))) (node (node (node (lf 4764852231) (lf 107212853870608) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971407) (lf 94568603549726) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162573) (lf 1071941932995690510) (lf 59928820162573) (lf 59928820162573)) (node (lf 59930162339885) (lf 8560027923010472411158) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 44531361898509) (lf 11544059948) (lf 44531361898509) (lf 44531361898509)) (node (lf 1499191) (lf 963875879145439272) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879316) (lf 828759098861748272) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781943) (lf 130855172161606) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 1134992877669023760) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564851) (lf 918829986730311726) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 129751499767816) (lf 6510321749) (lf 6510321749)) (node (lf 3326223) (lf 8707908139066776682552) (lf 3326223) (lf 3326223))) (node (node (lf 26940786663461) (lf 10469621800) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840344261) (lf 9298113888429124780108) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 936839987327189004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359055))) (node (node (node (lf 40134925950981) (lf 107212988186654) (lf 40134925950981) (lf 40134925950981)) (node (lf 35737416622097) (lf 864777995108745246) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535523106831) (lf 738675561106538518) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298226494919463764140) (lf 91270471270436) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96766755192968) (lf 954863182198366262) (lf 96766755192968) (lf 96766755192968)) (node (lf 105015777091735) (lf 1008923970718318632) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470204565) (lf 1062957274601717828) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050675216444) (lf 17181802604) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269907) (lf 9664004112) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 918833285265195060) (lf 4362592287) (lf 4362592287)) (node (lf 9298167940976408625308) (lf 1153012773199069192) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3309861) (lf 8707908152260916215888) (lf 3309861) (lf 3309861))) (node (node (lf 31339370061833) (lf 819750800162471982) (lf 31339370061833) (lf 31339370061833)) (node (lf 1035945575462789314) (lf 135250333098102) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 114358739402766) (lf 15906676933) (lf 15906676933)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p32039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a521fdc3bd07f542f61de806507f942ee153836aa1730b6c1a450b786d208ba85ac1a70c56177a859c0d50e9142c608a851309a51a7e209869ea15f10f431e50ad8c5601ac0ec4991a15a26543578990a15b1ac435989b48ef7021c3bd90ab909a1d2a3cdc83d0f3542a6272855aa14f18ec0e58f5781aa20823cbc84b0f2d1a7e34f8f57010d429684c87e69eb30ef41fd80870f9f1f3c7abc84b0e913d2e00e8023019d3d2642a87f1908e1fc25e9cf490dce3d2a5cec3c30876011c1f846a18bbe1a842ad469f877a068c3c187cf039a1b541fe44eb8bfa1c1433b869f0cf21c5427584f50d9a1b142e68b9d045a2f4c34a4f53887218f25e9c28f04ae096438d8ca3185632546538c971896079406f897e973b0da411782cf0e3632c464d86e9194d1c6e30f863e8dfb012c096469f8bfa1c1433b86791fbe1c6438a871b212a1bf41148fcf06d61a7c36286c709e20b1c1538fbb0bbe1a4c30f862b0c523d643968293173a14944f3833f1d7a3b145e986d5175a2e9c24f899c97a72fdc4db849f17d12e765ce89e706563d4c5ae8bcf17a626940e3849f1d393d4e31c8f571eb6102c7a94b9d95b62eb45ce8ba7093618e47724f598e62148c2948f5921470cf4850c32d17313d6650b8a3f144e28dc1fb86d51eb14246007877910961cca37ec5fd0e0a19dc84a86791fbe1a9432b909106ca083411586950b9a1b1436384f90dfa0b52428c37d073d21165d8863915c51bf637e89e68e832154376873f8e82211237ec31d21421cc429490a30de2210c39f8851148e287c1b886fca14718e451350a1863a1cb41a08a43213e214439f88430dda1bc431c8a27142e149436a8a3ea13f291c84ec5630df5426e1dd83d6a133212c3e75097a12e426474f81df1d1542660fb81eb1cfd425e7408ead03ca3a5a84ac54d0ab211ca848c71b0bfa1c1433c9091045d424e0d081b0a12317f41b5869f05961b1a39cc7c70e72423e411863a8dfb1bcc37e4977867a25da846c1651c41422e0b28e568df71bcc37d50898c3e18f2843cbd1151a05245ce508598ca30240b28c7ca1070eec2f3841707ad42063ab877c8d3b3ec434a44eb8e0a17f4234846f0e32156c34e84eb0d8941fe34e855a856f0adc2f4803d036541f6106809b019941ee83d80eb01ba37fa83dcdb301ca373283cc6c10e1d41de086812ca0eb0e640cd50738b320e643925063a0c61682838c57307ba11ca837c5950dc21c8a836c721060a09ba835c179070604f40c6506982f20e1405b818ea05f0df481750678d7a1adc2ef506586ee198438050638746418640a88170f7d066e0be819aa0bf0e342c8872d0e46189c2b787110c9604d282cc59120b14176106828d04d9416e2af859ca0b31cb482bc38d0e4941562c58179027e062c829c50b1fca1dca828c5790e2104d638787110d3617f42ef412f825e005409a4097834a011430282cf0381025604b80110129413e02583ec8e6f003c39c8736a09b193c229440780ee101a825c28d07611da64238768880f0f1428f862d080d41261cb8726a08f17e41f550458bf61902821c5e9036141060d39040a02f0f1480b50418606076a81fc3930e4140f627c852c89f713ac27d855aa077069c31281d8a07317dc31f5037855a0daa81ac57308ed40ce1538312a063012c098502f86e20e8a816c02302b540ae086815ea03b0f1480e5029884e403a813c3c3034a013401550258992156a811c20d045d20ce425883298bf317c2ad50218c0e01341f747cb90161f2a80fc84d0ef5407628d84270801406e21490198c46403a80bc51b084e101280ac10f06d51e0602482d302611cf639e878081430604050501384a609341b55011878a1002807c3c50805401e3188268a0070f1480347458eee168c3a288188edf400c3b7500d8e861dd2805c1dd0c5640263178726a00f18c42015005834e07720c3c571030d400e42e880ca003049408f802a9fff0f142034ffd9fce168a7fdc3c50c62101a7fcc4c90a013fde3e48757907a1d5a7fac72b17693fce5f0872d17691f7e42e87de905f20f44174ff18d361b127f7c56d08e51e8e3a287a29fdb15bc3884feb909a1f1a7f4c63103b5002e00580010bd6199c1eb87f5905e20f43e447e590ba1fd23a1c7430fc91e3e429878e9fcf3e844074fe58e821fe23f1c7a7108e1f8a7eec17b1fb93f8e3e5880b0efd3f862bc84789fbf15ec7cc4fdd8afa061a7edc7c7109a208a7ecc17d0302033a7ebc6b106ea1bfa7eac64b0cf13f4e10682688c8b188431e46438c8617043224fd18102354a138c31b06ca09c27e7c1a91f9b06ac1b54fcb841a08ca7e4c4510ab53f1e33a87129f8b07947494fc380de033a3a3c7470f4a0bc27e0cfaf07413efe7d7839e833b032c0ce4fbd822a066a3cfc8530f3d3eee1e383c90ab53ee626184de9f6f130c2854fb585863ec27d9c2a71f6308341b54faf9f421ee27d6c7470fea142a7d5c61f1f5317dc31e4fa78c060fc240dc77901ab212c3c140d381a6006c06a47c18e8a1f0239ac735103616fa3cac8390f291e4e42e87929f4b04340154fa382fa06727d0c85310a13e7e3db8f9d90ba1dba7cdc5bf1042212c40d4f9982f6061a1d3c5850b4506160bd8184874b0e9c1a583a48b4f05e42c3837f031916962d385350b493e5e192837b07493e5632a83690ab5) (ReplayFast.packedGroup 6 0x1f6642987d88f5f21743d747a590ba1e923f5c83d0fd51d564268754801f212c007469990761a62324c8290c9116fe40f85be8a8b20242a247ff900a15123d7c7ff0a891eb6400854486bb1ebc1ae47338f5a0d72007c733001d1cee39d800ea2031c142fe9100a397174c33c51c98c3a019423f83faa38f18a41ff517580be45d2893c065224d0c661e28318a1cf0f1487341dd834e0772856c1a7215906c62f681b0a1630f2485850c180ca4302826c3c7209941a62c69068856f07ec15b504f8786413a825c3892095407603b901ca08f0f0c823501780ee405a0c3c17b030d045e0bf8116842f06a410b41d9834e07620ebc1a703ad114e1e38452830705ec0c141c3834a070a0e0c1a5038106f60d281bc837f06940df41d5834e07521f6c3c307d90fce1e183f2880b0f1420242af83560aba269c3c909a506ee0d281ba833305f40cc419f82fa067a0cbc17d032d0fbe1e183ee87d70f0c1f5451f8c5a147a892c07522490c360d4830ca2ab01c48aa506f872641ba810c3c320413f1e2bc8fc69c13017c0328e08a38b00ac2e781d8880301a41e2842f0a3610028e1c0bf005516de2db868ca38318c4217900ea37f1094807480781ee0232131c54506ba098c40351bd81ee0252853c1eb214d46ee03691b98c52403a801c42f00da400a8dbc42f078a146418c51b58c9619da8d9d10f07f53ece2c985308f630e3c7d94263902e1ec20edc06b034e42b4315825d04c6076a8d8c06b22691e2e3da878aa2c307bc8b051af88a211da0edc1db235b0bdc1b543d78076028c1eb50a7834608fc85351ab808e10ec1af47f98a8a1fe428551a9811a469e00980d0a20b441431d51a5834e0c1431781d6a347069c0ed81d905ee404a89ac1a72269439631690e4a343203c3f7c8530fdd13f603c8ffa89db13f427643d987760f620e6c1a3039945860d1861322c1467e2f3863a861b1934186519d86060d1a8cdc0db010d434e03a81a7061e434a7f4c1a71fd1440e0d19102900715143fcc7f9108e200a7f4c3031fd14666309911ea32f01cc7ff51958bce44f6306863a8d371a6c301913ca26b18bc89a50d7a1ae1d423a7c74f0512202c3ce50f180ee43c2274c4e90ab5147e1e280770a3e10128c9c62308070f140368402a323191c346482d909a20b23adc84b0eb520d641e8834a31f087c2f5846122b11e0e3c18288a31b035c11c8288a317008c06b51898086024a8c3c4f50a5d44862fc9120a30b102431e51838b2216ca890c4f722414606312863c8f5721743d5835ca2ff17e47a9517d8b9618fa88fc1a303d2447a332c6470cc945ee1d7829c8f2f18843cb5179891645948ba51778bea44e28bac61509160fea8b9c5d30d2945c61719126a2df0f143118431080545b60d38fe8a2d717dc38d43f187860fc28b4c24522cf0fec8b2c0bd0eba1f4a8b1c5c30d2944ee22286428f2f44ec37247838f2e1e0a8b0c2e30399457e28e830702b94576127836aa2b70b141b551598c8e199a878c623078a10b48785157899a156a8aac2552075454e2e785d10055454617c836aa29f08e4068514da05a033a8a5c3bd05d643e4893910ba2161f528a4c51d02bd20fe2ca8724861b093c114809b042d0c26184830d06d52076426881d0b7d1b5e30c83bd21f2141c3ea86d7101620fa8a3c5f50c7d4516310863ea287069c0ed51418c46108c870513f8872190a89ec4ff05a21b2a89dc5c50c7d44e6325867aa26f0e5c1b55135860a076a899c3bb006a0f62898c64b0d2944861e19120a25f17d489450ab842a0daa3e3d0ab0f8d44b60d1861b05d60732895c623078a10b4201512180964482894c6250c7d449e0d1861d039944963129040a2470e642cc8722a24310e41f8511f847a072a88ec23901ad446e12b903aa233208431d5117873244562cc819aa2270044010860309ea0fc2888c4f70259209e3a887b5104e18ea887cfeb0fa14436372862720b1442e4058788a213154423851078a2e144c2ad5105a1322082881c23f0395440633c85d30d8943fe34885dea1fb01e480150fb8c0613d45ce4fa787863e9a875c2eb21d5376e019802f1bb543e630c850707f943de405874e86bf01a404943198c5a01b42024317862e0d7c18c42b783420ada87ac6c505561a02875c1a321d543ce0d1823d039602e43c3875d907a1d72878c51b080943be00a801102b143b6008815aa1d7184c03081cc87ff0f141ff50e9888a0252873c07308053fa603c8fe8a1cb14641ff50e3886a43862fc863c96370dc41b6836f163505861c9872282bb058400e815c9ac7358c8708e8b03f23afa870c1fd040a3a0a6b1cd5d1aaa07ec6a746cd9a7e358c15d8d4e8d93043409546818d9a1714364467d8d02170c33e50df888216ca112c6f30ad2028c8328661044a1e4642b88390f214376105824a89db13b42ad50db8d361b1a180c30105f60daa0eec391072a077286cc10d02b528b60518a2ca1af1ed441341b1834200e411081b0a1ab04340984fbd82fa3ef42ad50d38c5e077282ec38920b94346068820f0469433e1e1856b0ada0fca866c38d076d1ece1ae87c30f651e9e42387a6a1970f0c30183f30aee13fc0c24f478aee0612265c4cb0d452f4e5e98f46a19306a4107802aa18f1b9c68e4f5980b23d62862c3890761430e00f85dea18318741fd50bf8c56)) (q (ReplayFast.packedGroup 6 0x4a4e2c88722a52301cc8dc4b9b821225ea3ffc4d9173511367f58057034600d42f3873707b2426c2268565091e1d0c3ff485d80e22172947c5cd22e549de3039276a4cf0124933528d8b2e3e8a945c5fb0e354a26303804d244d4a1e0ec87b12285410603a9040a50b012430282d303811d76210875ca50716c407f84baa50317a491d527f8c0e01341f9527d8c22105401985e924e549ee11392798ca2085a89ec5e92279423e2f4860d211e48ea8cdc02f00a6466a426c51b0842213293bc04d07e149d6017860d01d249ce4138086a4e31194235926f8a2a143c2ad526d89ee413a78ec60d08fa3c728eec04b23b949ae23187db0ffd49a610d8288a207185c88152678bf6498e16681c085730ae493152658be6426a926c6232499495630b802f01b64952931c5f1036547462f991d0a4c317ec31f525d8c2a497292fc4350c81497601780e908fa3d6292dc44f0ca949661538314a4af185c0e55255848a494e0439251a166072a927c43f0c85493621490e6a49703ec06852498c461902923d1a30b8207040df82c3044e404c1b582fd03a9491631881d8a487089c1b5524180d6024a91fc4110c7548f63c2901f24792b9622e8ae48e731ce484d523d866e06ca91dc0390436424a91cc5b1097948de30281c0a46b07ac11e8abca46701140359228a46317ec0df522f8c6246fa916c7cd0e7a06ca915d08f101148a631285fb244f450c0ec81c10f6206fa912c607038104e609c800ea44703f404a522181fa487e2208094a43b181c0df521b80d2023290cc0450375485e2f4908fa03e423a90ac06b0119484e036916ea29f115425c4f578c263d5a7fbc45d1be23fdc053447b8c2607c40e543ab8e620eac393447588ea152c23d4a8b81aa453c89380231515402e30e8065047e11f4805514f8c3a019406a914f0395470e3159004a10704348e190d890bb099442e4fdb9fb637c26f9c611104620847f59099210612641fd44e989e613a205dc0bb1be5473e01d845d239d47ee2d087ad101d473e25587e90fce3fac84c91cea2cb017c8ba824122c947e615382d4a36318bc0ec4e87855a132a347c2150bbd02ee8fd80bb1d123a1c347844508fe017c20491b11d2618641fd87d11fd647e4745468f9d0e017c744847f23f602ec2228e8300d6102474586110dd20fec7498e950fa618bc38a88351d1e1a3c11c81d8a42317dc894520fa21e45d2906c4ff07e5482e1208988a413172c33b520787160eda902c61f2261480e8f18df0a40317ac04c803b043e029c7fb909aa3ff17d438d51fb9be602ec22291faa3fb166c29651fb9d0e39fc74580bb08123a248e487d11fd647e621d8e851be237028fbc45b21053a1e05d842f1d0d47d684191f3a3c612aa852d0c1214a12a28f6c23904320a628f0c39306d547663d88346a2c30ebc14f511b8ade1c2a882c2f902bd419603091609f6718a47ff4f579eae452a78ed10507f536ee1cc8bcd8b323e8a545c2df02bd02ee6f980bb00d641947d98bcd012a213474481051c8e446c78e8a8a979b3a247d99065017636ec035884d179a3a1a879c121022d37c601d90f29b7701ac4268093008e36ea5e6ce8908fe2a2a5cdc5ef07b12a2e5e68141027e2e6c8ec8a8a97a305041fe40bb81763ecc6f8906517a214c48f08a8c97a304fc5e8475d89ee0fc205dd1db1d1247b473f8e8920ca476c04a80d923e63a1c02d91c90fa61d7405d9065027e2f3205dc0bb013237028f9cfb31c8d47c611e81caa3df011c2fc83eea0cb190c83251ed88fe3a1a832d1db20ca3a228f5c2a705ad47a61548116a3cf15ec0c245bb8f9216ec84d51e58b6a426a8d9d10f07f9397e2aa84729cbb16640cc4e5b80d63f5a6ddcdbb1cbe397472d861108fe017c01d91b321e5478e3f587c8a3c3164c0cc51df821600dc04c87369e3b120423f8f1ca3bb13fc7d351db80da40428ecc391032d475e22880a0a3ab32fc2ad4271871e09c28e9c73b0f11474622e909aa39f426c2da83fa9f6701a41af801502b6057c1c88fb31f454736411919e9fb73f6c8cf4f579eae467a8ccd19f0bce00fc4118feb07b145c630883faa297017411e86130395447e3148404a217430487fd10b224d43e62fa863ca1e7117484150a780be187411e900ba0164302836c5ff07dd419674584111d0d417e2c98fa2a08715c40c24e0b88fe11f4705500b8fae1e2c0e54fd784ae217631581d890a7166c298484d8c62101234fc61b0d3d212e31390fe908f0174879483d872641b241dc613214d0f5e1dd83d68daf018c36b422586ee0892275c64b09d520e60d3900a900f019c403482980a6466240fc057223d205e032914a902b0ef487c480b80ca45c2404c1a12085201637990649003417c82c418f82f2063a381c6f30e0506d60d081b4836706840d943d387760f4a1eac3bb07a90f6e1dd83da832305e40c8418d82f206320c5c1790315073e0d181ce8393068c0e443fd877a0ff20e5c1a3039506761ca819c8f871bcc7eb46ff8de61bfa1fcc3bd07f11c0637987008f531f0c3d447778f861dda3b6c7c30ed91d8e3e187628fbb205c40a47b5902e1f723b5c8170ed51d7e3da875e8ea31ed43a8473b90161cea3eac80b0fa91d6640587588c9320e432447db90721f6a3c6c8390f191d8641c87608f43211c3d047ad90a61eb2399c8530e65) (ReplayFast.packedGroup 6 0x33a460d8369046615640bf83630a9a060423c83c30056069c134925f268e233c66193431879330e10d821f19854d1e9a38241047a33629a3c5590aa615342ab8c4f047e317a92fc18102fa035a674cc1b06d208cc2ac817f06c615340c0817d19d230c46758cb92692088423c83c30056069c1348ccb119e091406b8c5098370da4119855902fe15340c08c1b19d230c49a38cb904424d2423b8479078600ac0d38ccb0ba2172445c81e524be339a9a4ccb9044205fc0c088d308be11846728ce1078600ac0d385c919960fbc21b8c0f03c622e29a3c36904664d029a2cccf047a31529a1cc2f184a30b411e821d119d4d060bf81812685306e60d8369046605fc0c09341043a087c9a18c2ca4a706040be80d71fb208e406c9252a68706fc0d285c700554d061b4823302fe060446f933f91c200aa46ac37f0741234e0bf818111a623540155339a672117c22d8c34a67330e42308cfa9a4705f446b88d5114602dc62a84611849343662e843d19ff33fc0ef81f5181933fe65b81e91815317662e81f703d632da62eccc103be335260dc17f030230f460d802b034a330c10d83690466237a60dc3690466306c66b8c3d030205f41e183c519fe343401d861d00ca4ce4661821b0be6077c849877901aa47c40e5911d18b9346607c80cc983715640bf854d0302069c01583c30b8e11e499f8c3d183606fc6614c1b878633fc2e3862b0436235422e8d192682348c9a181f50c82110c60d5343843622ea9a0c1f711754cfe9a0933ea45707dc9155341843a238299fc5c7267e087c470533f837e30b2467c17f0302233c466802aa67b0874616533b834e05fc0c0933d04063004022933aa67b06040bf860d034e466499dc02b2673171c0df533781b23f628ccc18102fe409c61a804500923004613841b23321364620860502d64ccc6195335827e062a83cc57520f14a26318807925114cce16781bca663193c2ad532f8aee02742ad532d829a054c015532b8a42132429953298d721afc2ef46a98da21aa43764f9b8506020407a465f8cbe196c7cd53278722165c0aa819aa64b17342e086caa6470e440a88196a64302bc24f818f263f1dbc2d240f18b4a03c498ec76310314c6e0c78f758ede16827b4cf691b3e103c7ba48558ace1ad442a87029f373e6c31d53198afa1c4298bc57d03093ff66b78f1f03e23c3a137c5950e4509ae137836104d520162b08ffd10094c561cb8724a62715bc2c887290b654bee2b792faa6231e4c123530f8c5e075a986c5630f854c2e1c6872b076d4c26105827904494c1e03881d490ab130c3f8c7f110a94c161c6872b07694c0e395870ea603165482b52ff87120a441d852fd8c0206fa97dc72f0e214be615e91838e5a460a97bc60103794bd630286010e254bce33085690e054bc62b48804a5df0d5415f44638896118a976c5910e4d4bae32b87128fe31fc426f52dd8d624b72974c2a705b14b9e2a88476a5cb11cc971c5ff07e13efe7df86fea5c30a8c35a87a0a58f159c37692c70dfd4b7e7d78700a5bb0a8c3d0c3750f411e9e3d38772a5b718ac0eb48498f82212296cc60103811e8615f87a110aa1bfa96bc28d25910bbe0e382eea5ab112c24752d3820a0424117806725894b462b387c2a01b4034247431f872a0c7a967c62d07fd0af615e82930fc54b367d087c2a55f43bc1af52a98a7a136a15ec72d057945ce2b386af0dfd0af695492cb057a4164291838d0b221c8c886d10d0c4e45ca093c12703090af62d682bc9a072dbc1e68b5c97ab198452342bd896a0af42974511871a0ed215ec4b509664aa415e92cb259a4abc681858f17aa2ebc5b98bf5079a41641c687230dba144434a85c30c9e2c1c0eb83eb0ab6071c6674d039a06061c51d4d03857a12d425992cb259a4abc35781871a060f345134d038b1e41641c687230dba1b6428886950b86193c36283eb1a06156a957c58f259612cc25a8bcb17c62f7482c838d0e461b7435783b70db21a5407e85c30c862bd495786c5010a369a966c70f0e221afc96642bd89660af42b7872f0e1e1c442fe92cd8cf617542eb8800a5970a44964c389076d139e273855aa55b050417842bd830e12cc15e8a2e863f031c82f42bd830e4aa45078a17030e0c7c52386610ad20dcc15183230d621c0c42a87a1057e0af408c81af2086279a3f1c38d0e5a0eda18fd2a9163e1cb458c8ab5063e0a8c82c838d0b221c8c34186cf0fc60d141dc47e389662cb4599844b25522c7c24980fb0522417c5888a5f070a071c2c692ad05de1f8c24752c78e7e2152954c387255216c41db52c5808a024a3dac7b510b14b0e30281bca583215439f86f0a57f114c2ad47db90ae1f6c23152bd845e4aee1088676a573012c83652b78bfa1b1c2e98676a56b0e1c1a083b0a56713e434052b1809206ea954c38701f6417c954818713994aa639692a8a55f2f2c31c8af4a5530a4407d92a91c0d4ab658880b716654aae2fd81bca553061c50480b7146d4a9e03b9010a54b1d843ba52a38be648ea950c045037d3e960378fa4a53f18740e5529da476039c3bd518b821e0aba3c0c4f90f01058e037918b02c50d762f480330e961d2480f80d5101206cc23d837304160d7294dc03301ce1dec94052998b2e066a1aec61300ae11ec0e682a30702092c3ca835ca52f184c94ac5e90c75))) (q (q (ReplayFast.packedGroup 6 0xb404c88270d2e33f40268cc103ea06c43be875701491a5e073840f0d2d209e2f18203082a1844413919aa00b00b481480e7043e342c101917f0f0a1e6414482392402012c638925f18ae452c668816502d618ac8028c8926730c0c67752018ab2153423c901d19f145fe2f1855902fe154c2a6855703023fac80f81b123aa409c67c84610836426a814c6292051406e67e8ccf0406406a80ec4611659347634680e7043e01f446783690466347422f93391a2e01341018e8925021df43cd82890472497c08192009a3b15642a6847701ce087c03e83690466347280dc0570c26494a7d5c409083a4a446854d1d82122602346c21f0016233c0168369046605ec1b3868d035a17b40fa8fab2036407402c929d081e104c67d8d1d00960b6c63982bb13d540767d5861f01ce087c03e802d06d208cc8bf84092402040c948901ca40305ec4a7517f83ea17b491d877f21ee1df43ab80e7043e4a748cd8009014e117c99c8c591a12108c948501b8d1a07d42f6923b0efe43dc00588cf005a06040be901b22fe4a748cd805900ae315c4688cd0a2ff3eac30f8409203a103c2a6861f0ab245fc23c8d070b6212da80ec54d0e2607d42f6923b0efe1f2c10f802d06d208cc68885590a9a45fc23c8cf908c20f6c3578b2e9f5707d42f6923b0efa1d5c073821f005a40740538009253a10247d5501d83ea17b4016845f203a4804204843508464a7402c8d08a403115427a9046a1c7187c871501d88c217dc2f6861f267218f40fa840908524a7402c8cf89f2b426c3e380868d1b1a3410f807d06d208cc7ca8cff15693e56945800a93e306040be88d184ca035a346c00b0c3e039c10f92610d191a5e23092008d1b217403e924f06d208cc2ac854d08ee040c744845f1301002e467801700320da411985590aa60d8c2a683670aae3e543468269001627c40fa820303fe407434b8cc51a4a234467a501d86ce155c6168c3b186623462fd8625226a4cfa34bc54d0ab2233c2a985571f2a0da41b1868d04d2002c4f881f5040607fc80e847904da00b400b801904661a5c65388d108c24ce49268cf891a3087c80446978d2e33f42f5918f08c2103c415c8310f96426a34bc615077a087c3238625267632ec67685fb0bd6463c23085df1056234434b8734a67718941b38557224a44d499d85fb267f177c99986a2a677154c1fa85570a4232f463f8cc908c2141c595501d809a4cfa4f8c00b06d20d8c34682690a9a154c2ac85571f2a233c00b801906ce40744f883cb266e07dc0f98c19182218942fc91350bbe1a8c21c8fa893e34074600821f06d208cc2ac817b0a9a11e4609846113e140761b48233119e0d8c346826d0ab21534023804508f230f480e80f926722cb280ec18102fa0da41b1868d019e09b258bc4d905762c5a005c36906c61a341368239119e08cc0c0817d00164cec016901d268630040238045186a30f461685eb0512424c9a4d01f0f314d0e10f82890f3220b480f918f03624cde99b804d008e302a99bcc13008a32f280ec5590a9a30fc60e821f008e11e480e8d0080170da41b1868d04d208e4467802d001630f49a185ed21261df43cd828906d20d8c99b826c80170da41b1868d04d209b446782330ab205fc2a6818102fa409c23c800b26770364067400b809206040bf9027047200b40be800b26924cec9a5821f05121e64416918f18de05940b58c8719da0c0c877534b986a103c9a6533b830205fc81380870e961d347f5879b0512087c61a8c270bd61ffc84d8c4126724cec61d8625087e3ea29a4cc3f1a02087c80e400b830205fc813934900aa01640c0817f204e05f49a5800b02b605649a7830326a331c40b58ceea69f015428d800b8c8e30a4643821f08c2002a9a5c05500b231dc6878c8f02d63fa467a534980b210249a6934b2692343a9a6c409269230da9a5c21f05121e64416918f19f24d2631890e6a68730f46168cc501ce0a243cc882d231e32f499fc04b18ce330e0bf817d02d6059465d8c7f06060562346c68d198632528ccc587263534ae0258c669a33302c67f820303b218946604cc39a321a346618cff03ea07dc0ec86251831330e661868d195630f40d8877d0f364cf40c0817d01ae312a661cd190d1a32ac61e8c2d180207d41b48233030205f46618aa89a3330ac2a68559119e011c23c836904661a346558647187a06040be8d2b233217b40d8877d105e1e6c8c7866726724cf468c8c54a67b090406e8288a333011c65e901d88c22ab2695c047203a32f42308b0b047e34ac65b501d808e07dc0ef900908c233f481d8ccea01305ec4f84d2381ae317a346ccab0a9a15640c0817f204e11e44678049008a0da411986471a463004613868d185e076430586251876080c8cc468d83d21a32691c18102fa087c6918461161634ac06b93469a57154c1b1900903b1348e10f8c131a46333c0ec862519fa080c55a4d23847e07a4554468d830205f411f861700ae072c3c388350d1a035c612848b090230dc0b28c39203a30a2467c36904664d044674ce980b2335e0438c1ba1ae467a467cc1b06d208cc0bf8363030233a49a18c3d119e09a40d3933e919f30f40bf8181119e348c695823f19ae47160d391c49a47233c0c0817d01ae05fc0c09347034e00ac1e18d229987090406b8c24987b330c99e8c3ca687) (ReplayFast.packedGroup 6 0x18a4948911f1806040c28c868d10c611542ef83eb0cfe1adc351413986d206040bf860f13e2409c1178829081232640be8203083a10549b48c391bb63a2468481a104364a04948911f0ef2040c62c851b10ca258c04c80530272322a414c60f02fe060441489d3204e27c64f8841b083a33ea4f8cc17082e304a4e9c8290c1e32640c0817d13a6300460e8c0b182e086c0fb928101d61df43cd933d0512300c11c81090199274e0bf81810406106c20e841526d233ec61c8d1b1d1234241e1821b25021df43cd8289047e334c0d3884d0056322c025816518e520a630784091932260441489f1083610544e98c35186e11b495c936c93a72fec65588d10406274c65e8c0518a9274e46882032402012c4e98c67188e301610d928126924cf24e9c36906c62344136820302f6301410d8c4d0482274a602c0e7005e080c6028755203e4d64626809901493016073879902ca4cf41448c49109a4d1a5fdc0e7040615642a9854d0aae475467c8d0f04364a042ff920108da012c1f5877d18e213d43cd8d11051205943738239047e322468990d319a127c61b48829045e183c2048c9913020d9c6008c1d1816086c0fb92810efa1e6c99e8c0311a230542068c130bfe4804236804b07d6301427a8c1f05b60aec58c48298c1e102464c836902fe0d8c0c0902710523074609840d182a2344601826d04822b1c0f59245181920a60c0817f204e102464c82030836105467c882911a30da41b1818102fa035c80390e6905334041b4836304da31541208ac68c1f32640bf81811812080c468902713e200bc07388290c1e2fec02c808721ee209465591951939183e4148c091932183c101836906c606040be842726ca403c318826901ae03fa5fdc0e7005e06040bf9027040605f46878cf9232a179c41188251fd643dc1ec808709aa015c02a82d319a23224638815902d64ce2414c60f030205fc468902717f6335c6048c9913e2039c01789810c02080c67490291a0e182c3158cd100ae494c0438c570e9203544144d078bce192c01786950e2a344c683874b1fd6426c22a86e70cee1c146884d07805e466c0438c5700ae09946684ce9a052345266bd02919f12fee6048c9911a227c4073802f030205fc81382030c220164043874921324d4c2818bfb02fe05f468387151a0a20540ad8c8697f7302464c860f11a227c40738203005e18447ac8059010e1d2484c93530b121d2c7f584930bce0f6484d85650986115422c8bfb250632d25fdc68302ee06040be80ab01ae494c24782650fc22fec3d649f1993227c49b74cc78bfe4d52468c60f19323024101898111a200bc0738cc719d2109c5754cc78c22016493e808721ee209431d919f0bc2179465e8cc718df10cc2368c6189ea0faa468cc99040630b42f4803311a24d9c4f8c0d91fb24d8a468cc99040640a461f93650c1a036431d90d726d5183e64c8c0904064da44688cd726de30b42f4803326d643dc412863b0c16183c9ad8c6091a33264604901b11a215642a6818102fe406c8138473130218046048c9926d2080c637864b0cf608644f8874d0f3632644bf8289020634be11c925e98df3264604901b030205fc0d283c5005601248138d2f18de05949a18c86a03732646049369203633a49b88c94a03700bc101818102fa184402c8f5925363a2492e847f198a313492980d704ca32da674c2030ab2154c2a6855723aa4a6c847805700a6343c668885d18ad23460179369040618d42ac817f0a9a06040be902708e6111c6748cf919f618447ac925d08fe340462a88d1203533a60178ae51a1218446744d2f878a080c69788231fd64dcc6f881652686322a697d195233e182c307935b1a5d4dce0bf8181034a409c015804918e637c463749f1805e466c043805700aa4d0c64089f118914dc6101821b25024a6c3be805300aa1e6c14482392686497c624536b810e01549b5536f8406335c1e2817f03020694015804926db309c0b2936ba68630a266bc17f030230dc9b3861100b2409c61a803519ad4da607680e718714d9e6168c3724fb016493e53659fb2109c64c897926c703840738c24a6c304247ec535f80ca20ea8b2c09901ba122c8b2535d80be459a9adc5191ffd4d660fb9280a6af0f84015535588da44e2630c2031886332494d908f00ae014c6978cdb13e231829a9c05907f90b4e0bf817b009204b2099c2d3026542d632590b4a69f079465c534d8bfe45fa9a5c5cb0cf54d0e0bf817d0a36056a99fc1b7045d4cee10281fd19be498c65c52018bfe10cc8bfc46d07dd454e239867aa03b05fc0c09152a00b09146654b1786d20d8c0c0817d0c3e189413480d69303002c64c48cf81d611744c0400b801632a2346c09901ba029a005c3690466233c005868d18122c5c0238c9d0a9a15640238479043e407261ecc9f081a329a58bc02d1802011c0228043186a30f461690051876187c58b84451f512c5e6138c2d186a15341b3855718820b6c2808b16a00b17ac0fb88090efe407c3e5882323ee30e422091b9186e1034308863a8d1b1a346154d1d80b206040be80d704ca30bc34bc1e90c3a494a346c00b119e00b41b4823301ce1a3468e900500b21a5c4138c5b24be08e41328cd503d218740e592530f0a103c80f8cfd03620134660482780b2178c10184150c2249ca34bc0e7043e)) (q (ReplayFast.packedGroup 6 0x11746099027045e302c8bb821b183a11f459940a99302326409c901b0cfe207c0bf8181015230040f98c0b204e304c8ff82d28a0f102c01d84ab239e1fa40048755014d0b4e60a840b007603ac0c0817d183a11f430a916518da300c3f487e701ae3fac41982390b6e426a0f9cc990152300433f8c150272406c40f898106d2154c2ab81ad043608bc16981f319fe30448929135180e1484610850723fe2cc423e8c1c85a702a41b481ad045e300464c821b0cfe30541698c1d08fa2aba169c369035a08bc64c89810272406c33f881f0bea187c8bb8f53212902a64c08c990272406c33f881f0bea15640bf85530a9a155c0c0936905a610242098419186e33e481391d503ea086c05485b52112343a2dac18102fa4cf4144911d18ad02a601780a90f310b4e64c901b26d2260409c867f103e17d41698c370b6a07a48948c2e91b711f461f45b580b232640bf818111b630b48138cd7186a021c3a5874d1fd61fac84d8c6d0b6a30fc7ac89d388fe347461248db80b226042fa8369035a00cc11780870e961d243a68feb21321fac9328c3518da30fc8bb9281185e472430e925318490b4e80d8a2319320b4c0fa8369035a08bc0bf818111722ab445d8aab26ae4252169ca231932406c09c867f103e26042ac836902fe154c2a6855703020b4c11791d5173633fc4e981a7224a44d463f85211992141c46d8b2b198600ac69590949737016401793690bea49740438cc50e9245dc84c909525023fea169cc992036260409c867f103e17d42ac817f0a9a0604813847305a605ec4ee81e922523342169d01b144600bc64c936905a61f44054c755015125ee6808b9b18a90b4e2ac901b0a9a06040bf902708e6288c64c9369027219fc40f898105a607fc2ac901b0a9a11cc4c08c99027219fc40f85f512f631a60818b170c7d2e6e42e8cce85a701640c0817f204e00bc1698b9b225e31a486083fb23ca333a634c47d08fe47fc2ac83690aa60d8c2a68557030205f41348d229737499c02c87cd0ea2021c0f4912f02fe05f463481651902457c0ad8cdb0a0618649a942d380b206040bf9027005e33b45cd81e9199a31c43f482d30f921d5c3468c5310ba33d4636c47d09550b4e0c0817f204e33b40be909b07aa16d426a935305a6140c636815b02ca3212638cfeb0eaa426c34685b518a60fec42e847d19e92e6e0bd89dc944700bc64c901b26d2260409c867f103e17d42ac817f0a9a060410c821b14461d2c3a4874d1fd642643f58b9b231a409c2399177030205fc8139341009231dc255847d19de33e463893330ffe344263bcd0118ee33d43ff93331a5946362ac85530a9a155c8ea8cbb00b23fec892913518fe20546644ffb80b233fc9414b9b94461d2484c8c9904360864017901b130204e433f881f0bea07fc5cd918d24ba3fec6629177212a4a04941ccb7239218749298c4ca5030f0c30f817f0302069c01583e10c793fee2ac817f02f615340c08ffaa31b086c2ac817f02f615340c08cbf1ff7409c23989dc973732640ff901b26d219fc2ac817f0a9a060402c8cbf204e11cc5cd4a239932086c10c901b027219fc40f8a2300b2015c02a8cd1197e32249a0912500924d42511cc99043600bc80d9369027219fc40f808703d207fc5118cd1197e33bc89292671a3332240b28c709447326410d901b26d204e433f881f130205fc0c08d1909561f9c84c83fb0c2a288c81391ff1989346664c81e9043605fc0c0847d08fe288c8138cb7198a34641328c4c9447406c2ac854d08e6288a63bccc519ea499c63b4a2382f628ba40fc55902fe05ec2a681811876306468b8d0b26d2104c40f8ffb0436288a7fdcc3b1832345c6859369103e104c2ac817f02f615340c08ffb144733048138473088e288a895c7c707a93fee40f8059082600bc0c0817d03ea4974043929d1a4a1d2c2da87550d1a316c92980d704ca335240fc059082600bc0bf818102fa117467e9027198207d410d8087253a1d342da879b1eb211fc8c68c5a8cff04e440f912b183219fc0c0817f078a069c015804b18ea2134697467f993204e440f912b1876306480d8d1719fa06040bf83c5034e00ac016867f1982012463a8ffb0a3634be0b28c8c8cff1064697867ea4d3021c8599102a11f49a465e481fa256207a697cfe323a125c66698ccf196e117410d8b26903f0fd480d813919320da40bf81811876306468b8cd5005e039c0f48057211e349440f8cfd204e08bc660821b12e2040c7d5929d0b6a494a40fc05703d2039c017845d0832021c3a587491fd6035484d85b5103e072c6978c5aa11f015c0f480e7005e05fc0c0823f22061e1c3c4879b21ee0a24043821b083233048138cfca10303fc4b9501b8272493c6535007a26a1c9a6edc1ff19e531862198c609a2b18843934d07985e33646689165189d10a6214864099d309a492f4cd7805e00d461a4c67993a103c64f4c479316268c60fc2771309301630a8f5893a707d40ff8cba90cb42040534863806600bc61648298bea422233fc1f52545183e04c9166827326041b4817f0302183c41481390cfe409c1178cc68cff10248dc867f0836105466b467f982a10346094139930220a4325860f081232641b4817f06ce155c0c089f1078617fc813822f027230046058c17043600e40fb9281082203ac3be8c150eae) (q (ReplayFast.packedGroup 6 0x326409c85b710ba316406e80a5034e22e467d89810c9615642a6847306d205ec2ab822f0f323a240fb80a9155a010c3f48aab079a19ec55885fd0a011e767f1909a8e7b485c9ac4697814a04e40d388b90d2e1e7439e881f8822105c67c473d8f3a1a5c09c85b70c56076411c8c99185603ac34180a5034e22e40e2873d19f225ec3f3c61100be026423f91668e7b06040bf8139034e1cf40158c990b6e217461580eb0ab2153405288b908e6117408288688e7b1e7464c8697130204e405281a7117216dc8ff885d185603ac1b48045045e1f9c22e8df10f921f343f5873d09564d64626847f197d1e7664c8697130204e405281a7117216dc8ff8c2b01d60da40bf8181078a00ac022822f0f3a1f9c6f887cd0e7a4d6464a47e7808a05ec2da88bd0fd22aaa3cec4170b6a22f455a4697930204e42ac854d014a069c45c84730b6e47fc42e8c99185603ac1b4817f030233f422e8697078a00ac022822f1982086c804469798b622e467e817f0302342c205847f12362f244d3808b005516de6518c99014a04e434b879d034e22e41b4817f06c606040be87e7008a407401581d904da033c06c83c50b6d1f9e64c80a502721a5c3ce85590a9a069c45c847313020da411788850fce18c49228239103e03ac46188cf0116403a461ccfd197a22f4847934926b1207e61d8c35082e207a3f3c5590a9a11cc3f38b29155e22f422e8c2d03ee30ea45eccfd03ee32f23f3c7e7117a1174467808b164e102c20b8d0a917b33e423e8d00910b05fc0c0802b0b8e175433d479d843222143ce8798910b01149a0479d834e22e42da879d082e215661d821b19811e760d3879d238219fa40fc17b185a30ec0fb842f13b51e7645c85b502fe06041fa879d185a30ec61f87e70be607dc4618ae71e3a00ac02f808b1fb230923cec0eb043611746608cc5240631b23cccc3904363a222dac5b518691d3e31290f88d2f04e43129147130116de6518c2b193e32ac64e850788fa117428342d38236215209cc1390d2e04e42db80a505a6327c24ac42525210b4e64c80a519460b4c1b4822f092a15642a684731856327465384170f3119fe2ac85530a9a155c61b821b23a912563a7813986d20b4c1178ca3014a32644c0836304ce19fc09c9347240a317424a821b0f3a4d643bf87cb103e37c49a2481f808e02a23cecc5b047a335224accb7047a313209cc36306d2099c0bd88851946326433f80eb06c60da413385b705a608bc052817f030222e43ce8139081200ac24a8c5d1552086c65e8417198112562ac85530a9a155c24a9019103d22e60bf81810786011c015479d9946326433f80eb06c60da413385b705a608bc052855902fe05ec2a9854d0aae0604239813900561e7462e88b90862207e40f8cd0917331742ac85530a9a155c80c8971103f077c8ea479d8fd22af233fc36306d2099c2db82d31946029464c8c37185e309461681df01ca08f41e2817f0302125445e802a892b15642a6804708e625cc0458ac1157a125455f45b785a6328c64c836906c619fc13385b7185e309461681df08fe08f456045b786c60da433f82670ab216dc169822f1946029464c854d103e22e4239879d08ba2334469821b164e022c46748d381d632dc7048c4d0c3a11fc04c823d22cd23360bf81810056234c466891891730d8c1b48267103e05fc0c08047203a00ac2eb88b90d2a4d1a466c21b08fe313245cc8e51a1a22f240fc17f0302102c3ce8047203a00ac2eb8695268e2334473821b1c151e7665e8c55199e086c23f823d161919fe2db836905a608bc65180a5193226042ac854d0cfe1a5c3a7879d08e61e64208840b19f91e6662e80eb02f61e643f48ae519391fa6045894c8f3331743cc479d98ba011c3cccc95043602a23a7c98106d20b4c11780a50bea2c5c8bb90af21291a5e1b4836319d119fe1fa817f06ce06046178c2d03be1a5c84a8047005619fc61d843d224243ec4148c2718820b6c3f382bb11e519fe0ef861d00ca06040be84110cfe4a5a34bc17f03021a5c61a85ff008e00ac2eb867a8d2f1874032818102fa102c8058c3f22ee30ec8cf867f9042035488e81ca8b6f0da4169822f130215642a683c30b8e17548a945b5843632f2169cca3030205fc81385590a9a11cc0d280a5008a00ac09c8c99185606040bf81a5008a00ac8138c9d08ba102c48988c1192e07ac2228ca682730f1464f40a982fe060445c88bb0055029664c836906c606040be901b0cfe029460b8d0926d202a468d813904d2334c06b823f0206316424589888273326480d81390cfe207c31280a906d20d8c0ec936104d907ce6398165191502a64c08c990272406c33f91ff103d02960f985b70152326409c901b0cfe207c4c082d3092a02942da845d186e274c3f345b599f2016423e847f1a023154325861f0d2a099434b8cce814b02a40f985b705a6125464c901b26d2115409c867f103e26042ac836902fe154c2a685570302409c11791770fce1d3c8ea8d0f03ea086c2da87990f3a1d5487b8087001202923a7c5590aa615342ab818102fa016423e847f198a317c0fa821b01ae021c11c874e8fcf236c61b45b782fe0604431902719ad0b4e64c901b03e64da44c08c990272406c33f881f0bea31a44d841f38152115464c8139203619fc40f898106d205fc0c08c01182a) (ReplayFast.packedGroup 6 0xb460b93371806300460e845d090230644f891f48b7b180489441c991a6005c60381c9182216f48978c188393005c4698c07039244bc5cd41c9802e234c603912f0391301e60a8c0b181a078460848d39842005c2a9836311a6317c6268c0698bf15642a68601170208b4999804d08e64584387867c91a7154c1b188d3189b17d48ff891ba28a1c9a469c8d300222e046108017123621a2529c7eb0955246e038810091a7308400b817f06c615341b3818112363134116902726664254371867b0cfa172c325870f075e04045568a531ffe146c28c88d294a7111c6048a5318c2317c6554c619a1607c46684c5f882611f45e746e3a2fa1b8a626c91b1842005c0c0817d189a190c31f84390b96425433d828f18bb035c0804c4d802e21a47eb855306c6401a624c04b119d246e00b85f50c02301a434c91b10d23062603cc07181130866248c3518421804116924f194e07c41028c97193644d49998cb10dce32b2610cc211869312661a80111702308261ec62b04ae44c261ac017181130b6315913091a3326c1028ca68c8319044684c21a49e301a60acc1503f207b465b4c15999a078c65d4c07992a07f46534b9b99e607f465d41c9840a072248dc91b19aa078c660491b83e207f465b48d199e607c46664869981a07946054641840a07b466a45bd83f6081460541c9983207e466040178b7a005c8978c96802f005c64d81e703c207222dec0171936329c0fd8201039332540da8c98802f0da41b1854d0aae005c0e485bd00ce01ac036806904ce32046418c49191207ac0ef823d191a31fc8ff9267012e323c6038c63192214042458c8709b22d9a2dec0a5039306d400b817f02fa31f403481590606325489d88d0836b01145c04017839200440168047008a010c05280170b86172c2de82190cda19ac6158c95193a17cc9108ca308ba21a40da877f0f9649946f884090c82329a434cc6505620aec95b8cac8b7b072400880a50086011402392210ab21534239867d06ce155c6158c95193a3194651845d196a1c1416d85010b7a32b200bc1c9002e1564023854d00860044052922108e601141b38c2d075e19f41a4870505b51b8e2fa867a8c1f17d49244017839200440528045002e1b8c30783af25ae076460a460f812a102400880a5053a08e4615842f088a110464f8ca71fb2328c0318611189611fc06f860e8dc7005c0e480110dc602941d78cb48dc7170404a81c900220294023829d0dc619dc22090948dc707240218045026e154c1b1854d06ce0d241a382db0d82074c382831b21be1b8c2964017839200440528043008a011c2ac85530a9a03f4045829308e6005c2e0867710d21c142d9834920f214ca434c3672171005e0e48043008a0d9c00b85fd2171005e1b386772172005c00c9329069107262ac854d173621a440381c901260234610843b08e61a5c33d828f012610bc80e81d901261024898891a8d2f05fc0c08696985b153433e867b0bfa1c3a610c17f030217542eb802a9237246c65141c9984201ac0e48c15a1d2305248dc91b1856037c6254c2180d607240448643182b3254468cc9703ca329a434c1c910d201ac89d8c5d19ce4d3c66541c9973618045c081bf014a01ac0e48c0711a1304e3138694980f10f432141c9814a019c1b1836900d6099c054817b0392304c8ff8c07268e02244a84c13814a01ac46841c98ab2153423980a500ce01b40548ce518a230c46708ce308fe0722603c36925a602525cdd21f01fa0294044806b0c8623425c0c22d25f92cc611c8b30826713fc0994b3181aa072a595c0b90e912ca63018c60964f206c8494b17881e0fea572c17f0302069c03c802a8ef717cc020877b21252b0612c80d2955b0954556475b83c6021a2dec2bb09b22e020e4c45d0816269c0448bc8828701d418181d48173068c3ad80d50396072405c85bd0286003a55fd01d201d2af6039925e9563104c7d54aaf8022035a556c18102fa2aae03880d694a7345c0f88cd29447339423e8ce293b733ac0f48cd893a73e7c1d049818212034a4bdcce7082a338a4b9cae7157a02dc529497191b6120423f8d0e9237312c6158c9f1956325c04c847d0c2a017c8b4491980f24912489c41d0bd207f493a48f391e6244c06d80df182d244e60080e3187123ce6018c2501d23162472c3630aa61c9246dc5590aa615342ab8c5918be11f462b48d386360d1a468cc99194e07ac64b48cf82fe05ec88848cd919a332c1018cd4919b07a40f88ce6918705f44b0855906d2154c1b1854d0aae09b44be8973016e314462c8c5f268e11f403c8c56917b4d649a482889173104c92e48858e2a04d23c1c23f0f06440a440c62922610f3622c87ae8153029464c8c2b01ba039c6258067181102964c080a5015216dc1e6479d808217cc3ce92a28d2f171c2e4802a8b6f17fc023843722fd0f364408369014a1a5c022822f0b6e0f340548c99110a30ac64e821b26b21df43cd8441155630f48dc88d119564cf46254885808a3252440c0a510d31a5c02285b7193207dc64a469781521a5c05247e9987a32723ccc5d50b8e12c433d46978882024a2dbcca7079b02a405281398886190a054c9810b6e1a5c05491ff1a2d02a60528139034e1a5c64c817f030202a4022802b079a08046789135012e431c68f43cd82f62202054c6971872))))) (q (q (q (ReplayFast.packedGroup 6 0x3264211823f03e510a6668840f0826333c9008cd283e732a430b836707ea108c1b4836304d2051c03e84290b6a448405280a9086a040c03781f30826346221ac17d01a626244b888db09163422214cca90c2e0d9c1fa8147086a319a211cd0f081e104c68092011a350fd61b384091952183c0a343679952051c2fa836707ea188c21443f587ea327a1b3c74d002e185c64c83f5014a02a4255842300a2007c0108ca9028e17d403e8c37005e021c3a480d5110a01c466891031a1e192c30f8366910b02a41b4836318ae040c8ff8d0f12e209b4905474d814a051c03e8073020602940548017195247fc46144ab80a200846848ae500ee01cc4694423a12a11540a384232282029402880a907ea32640a38017195230dc414802f010e1d243a680d50fd612aa211d09508aa029402880a907ea32640a380171952108c61b802f010e1d243a680d50fd647fc255c0511a1e440c2558cd100e225c21fac14707ea00bc0188cd72242309a1b3c67706ce177a371c02121850d9e325836687eb32a40a391ff0dc6016400b80a9010e1d2406a8c991952051c2fa888522520fd2442c0a500e205f41b4836304d2034c03e843f02111b8e65481471052016400b80a9010e1d2406a8c990bea22148c083f587ea1b8c9a3929e910b016405480870e92035405280711956440c64b4863a1363f8c8494435886a4d3234fc5f523091a6e23e8c048c2f004405243678a9a0d9a2dac5b5081e106468445b599f2104c67d45058236254a236c47f1eb11136070808682ef046c0d94147802e32a405280a9002201442da861700e21a7c2368147185e334466c802f24ba021c66990f7104a48044c04147802e029430b80710d3e32a42da846d10c601bc0a38cd7005e00c46188c371852221461f8c2726be05a42f28c330d3631020a3c613014a014400880a9002e32a4043874921ee0354412847b028e08fc6718f59144648048cf8ce0828f029402880170c2602a4043874901aa073484c874b06d20d8c038826900de02ac008807d195205dc0be8d0f191e2ff41de8f5907fa1624282814701a604242499201089a3402431c0a500a202a46738c3b19aa3494017926888db029400888cd08da23cc685446d882a11b234fc5b5014a0044654869f119e2334431846d1a15233e30b8ca90c96029403780710b6a01440548017119e276c61b8cd1191200bc043874901aa11ec87582391826344a4edc0170152029402885b50c2e01c40378ca90c961a7c467801113b6221438a8c4493b718440558017005e021c7ac874b0e92035484c8c7d0c220ff42c483bd092632a43258683002e05dc40a850513b611ec8938239028e304c5ff844d240234124edccdb0e2a3372467cd0b18763354646802f0c3a205c0438d270e922cc4609469f9952192c052861700de01c42da801713b627c434f8d0b19aa323440b8c131a4d1a7e2da861713b6029402880110152005c34f878921ee021c66b802f0062233c613469f802e16d430b89f11952192c052806f00e244c4609869f19a232248758d128d3f029430b806f00e2014400880a90d3d27c605280c5015225fa4edcab11a2e1054684469f802e32a4442802f0d3e23cc66a8c8d102e349a34fc60b082a49f4043874921ee4264412863b233e17944ed8c8119161a7c64949db902a33246828d3102d213d467b82cf2649221661d8c29185e310c20a881686cf22142a9836306ce155c35187050e4511b620e8d090812106c2368cf892f7179c84d48cda16e0294008897b119a1054479c8630826345a466c4091a1630dc20e841b1a1233e46638bfa90c71054207920119f9185e00b80a900fa03fc4bf45b58152029403e801700e616d4081897e8b6b029403c88cd06c601cc1b4826700a2004400b8ca9110221542da8cd5196e332c6178617199d215620f934c8b6b029402885b519d634946628c3f1a02185e20d929a8b6b218c85b80a500a202a430b878921ee021c47982451552276c2da841b10a9276e673841b19c1185e30b910303960914628498199aa33648ca8cce91e7316c20d8c5491a731646458c3919a6234c0178099047a2caa469d19b185523360528073015201f400b88d319ce23cc08188cd118523ce61880a500e6314403c8ccb00a2005c65488f324aa233467548f38812106c2368ce091a702941b1807306d201e413380a900fa005c4669347210111b62369020919b0d8c052807306d201e41338881195116f63148694802f32a42de8017186a23cc30080a5002201ec0e082cd119a01d446982031a5e31d2469c017186a2334052807511a523ce4798ce703fa32e2479c20303ea3302469c0171906339c0fe8cb90c020294008933b02ca31aa03dc07b040a080c66f407b9bb6339a00bc07b002e3024052807500ee01bc8ff89db11e6234c67181e919a123ce62881e9189d234e052806f06c601d41b482670152122c46993472009234e07f89888dc7341c665407b814a005c1b4836302fa451c31186250c3e01ec134924f130116f665481c9802e15642a68c2111a607243008b81045a013423986e30c822ab42de46418c82306460681ef182116f661081c91702013400881ad11a6005c7eb85bd13e22e6c4798cf1040a345a5cdccf5040a3492479cb9b090223ca5cdcc5b040a314a479c8f302f604044ac49f191e6) (ReplayFast.packedGroup 6 0x3f6606c817d1fb20a9c1888cd920730a9c18986df06d6089c16b8b032072358a7eccb03175a2dc40e38fd8a11f0b241b5508185520daa83dd13121a1415603391a8a0a7036414e4cd980d23364046502783f639fa80ed21519b306dc66c501b836e048c16a5009986a2f12803c4d326614016034815e8c8319040dc863e9ff74b6c98787209fc709b4133862b1fb701ac8a14fd986563a627dac06b23853eae02182dc986b0e6c61a4cd5872e33527abc08116053d4e7e88b029e3b0e547d84e0b82aa0c52704c01103a937ce6b981e51b5130d66298c349bb70dec19283a099fb04f47254cd980860b5261acc3519fa3362698c7311d6d33661a38c3519fa3362697c2570625336666c8d2d8e623b1a41cc599073220e261ac73101b230d2695c3710dfd349e3708726991b03646464d258f6e0e9232ac5590ca9207640e82d499ab1a4c3488cd49a473eec09a4d1f872e1a4c1348d1d8c5e316268dc599107134661b0823499e703646794d17958a02b452a4d1386fe31a2688c5490aaa11e2687c1ab19ad34361cb8599118609647d14d0b8a8e4b9a684c21106d5331e1b88cc70745341e03380909a0b0e640558bcc9a0312741fb848c99ff0e140c74cfd8f621cc465a4cfb82fe0aa47d84cdf8196337a67cc731224533de261905498831abc96347b5a5e21ed46204cf59bf24c1c74c4cf381a62a646fc4cf180ea0762677cfa30136320a676c6c505b13216642836a99d70474091802a99d30dfc19e89d3103d31062b486611881339e1be837f14cd3396996819a907320e40388bcc997b17048b148cf828205c2125ccbd18ce1a0c59e8b7104162fac058824b0f2a1ef466c88ce99c70dac108869499c301bc8a6468f86ca0da43474cdf819200aa66ec19b1f7a057a621ccd10e62310a351c2ab0d45336e16b82d9009206fa3b5c76b0f7d33661928bac99af0aa40154cd59f623f3c15585de99a716542964cd198c22e3a627c6df189d333e1348cc504d933362278451042d332e2a6855908ed1a3e7e7868f06d5332613f8285161d32f61be8cbc998f1ee47d0869e998b01c48a14357850a0d5a661c1c704fa3a5a660c27d1bed32fe83d8dc51d56037c6fb4cbd86f62d3a65dc0e91b8932e601380d0996f0dac64bc2c3045d324e155836a992317142e086e4991f207416d4c8d81a62a647034c8b86d63f3c10885de96d3034c5b44c8980ea20e25b4cdf715332a645b480af14cd2a6605680b11531321e10780d0990b083c641c19b1f4601bc0684c81811a111a63fcf9f073931de161924298eb008c0af4c6198c22f12639c4bb1ddd31c60338e5c98df354c74b8c6d80d607521adc20d01ca3ed4117424986b60922630c731063a318463383a50f723e841b891731486049c5f84c6b8136085a634c0af0b1a063a633c285167931866298c61186931968918c1320e5318e0db823698c30d1c65a87b098bf08c462dc2c306d531662cc83990e4d315e166823698ab1a4c2ef4c53850e2c0a628c2c30469313e36d85de988b15dc7cc4c43867a3b1a620c0a308c712642314c3b8422496a61cc7c1074130de1bf818e986b0a7475b4c338d22496a1abc37125e2089442d83570f820e8a618c39106d530be19e83a098531a0c1244c2786720e9240ec36504691aae355881c984308dc11a820d0539307e0408172983b0a8416c4c1783ea4a7260ac40b1be5303620591ce91b715dc46d4c0b82f64cba602c5852641300e2af84de9803017c8bc4bff8c2248fa5fec4171fb52fee20b8f568be30e2c3a642bb8be20aea5cdc27f183d2c5e02c8b1685a70dd41694b318b164cd2595c1fd24f92b9601c91d08def044c88246f580ba47c2324c6f70c911a6637a8698957f01049324ab180ca4a7a556c6052665002e139800a8fff00fc3ff4aa986ee4bca093c577024d1d76025875c909b01dc4264a2383d6452a4f8c3c521c92056031881493b70e2c82f4981891618541209190833b05f40ce460f8c06183a4b9c3c515c925c6026921c92a715f438748f3887a47ba46dc6010382234e092818482c316440b048cf86de0a141ce48cd827a169a461c73120e5221619e83a490c7414c0c64829831e4a94079481f8b1604fc0c6474d85260eda34fc37122e513b602584ed25c511be33a905085eb11a4237855a85e70bd41aa82f28cff191c345461783ba066a23dc05708f5183e025920c8b6b10f48c944ab808217cc1ec42bb857606ca21ac47d218110a6889900e884717fc637436784322022144c06f01ad051e2f9842881cb0d9c072806d085e185c55f40e5828e302405284230c2e12ac21a801719520da41b1817d00d6019c13385b50c1e33446848c57229608f4072878712e61e6c40f82890bfe08640df867e8c1f019c6258017086a12ac21185b506c601ac1b4806704ce01a4028817d12e60ef400b8ca9081a104467d8cd3191617fc5ce81a3229613dc61c878523be31ca2dac36300d60da4033826702fa338c6728c51082225ca211c4ab086a108c654836906c616dc052806b00ce099c30785b51931183e0338c4a8b6b01ac3f49235192d12ae2118ca6886b0d9c00b80a5015202244bf44298082218a211c1470c8611146044367828e30220f9c0410be6424a0a3cca906ce051c0f983f58c4a1a7a0f9cca9028e0d9c20488291952185c1b383f50852)) (q (ReplayFast.packedGroup 6 0x5242c582f10f4e063262ac015003a0232621ccd91d7d045e679811695c30dbc11149e58d2231520b6c16d17590c4e008812c85b3336c3894225a0ee2b120cec2d900920b5a0cbc6c10aea1c4a08bc2250626045c6dd819715c2230c12c8d30832f0c4c112819d022e03644f28a43032e240c1d78f52920736ec1ca8903076d065e1ca8196833b2fe415880d9033a310c0ce8bc492070964839419d844a0c4c1ca817d07620674153915d1b7506761128313072a0ec40be85991b7606740cd824f04b20dac62c82a92291065e48180cb00d2065a61acac5008a0b52189cbf901b20c4c6308c3498cf049c2964c358626045c57080d9053e30d2189c22519860e3c153811706824ad4521817b024e404c18986cf167a0ddc6334cc3975a045c4f28a4302db3d5c0b64c6796063f645f849f78cc22f82414c5370a1505b65818aa517d604f44fb858d015e1dcc4148769093205b46618be0964717ec2fb82dc95c3319c5708b22998715ec08c81849933174c2e586e496d317f433c4ae185062b82582c5950e4d2b1616a8ea7037d29162e5867882a305440a5802a945b01d413349f7870631a24f2cb0305062cf214ac26d04ce18ac8a14225948a3f745228117044a2b1406c89e506820a5464c82a707260dac6e28a2d0af227dc389866918d6085c6fb80130036036c0468d5293ef045c1128ac501b227941a08295148a37141678e811d6e1c14757822113ed291608b8225158a03644f28341052a0ac45828d5319a229144818a5516d12796112834713ca045c06c8b3f8e560e3414c83b693cb045c56280d913ca2cde14d8d3094cf15cc8124a078026023a4f2c117044a2b1406c82991b8a279409381831fbe0b44166867d1d663a047578221167e1abc59b49e5871a036408b82250532299c5d68a0719862792863cd5d1aa207946a750b980220342582c0d919a22c12516ca2d13ed41f604d927898df15f40bd931918de192c83950538af241443348c6e9a2f2954047422594863f741124b578daa4ab2125c36f0745089612582250e612ace0e28c28844b08945fc47918ee61da40b842259486092c1cd811716e22acc68b820b044a3f7c7f9424b8a22045c5ab879101b20a6c829907322460e64521817b182619441b582a70495414e06c8b689d4f0b5430282d899931d8c07a47918a222f12381c7910e0530c61538c3096af33247538b56a0733e74598501da622213a66dc2d70c02336a804c37722e53f6619f8c40960b02045824fd1999a0daa753c27f04f22c8a705c06f02b137ce033808c82db0ca4040816c9bdf3ebc1d14d97854e382a6b4c45b157d348e1c58fa29a37165c0aa819e9a2f045c59e4d159aee35a40fd8d78961f42bc6aa8e9903e23afa562cac5156709e413e8ab2958b2b141418b0e99fb04dc0b84cf78b323eea67ac61f1a29218e2c5886298a7314c5e24117822e33ce7ee8a4290530e0c4144cd983ca3a62638c4bb1d5531be89190730b32189c6914c359d4e0cf419f8ae09833361479781e31e29304616188ea981f0e2c1da4a77803607521adc1ff040607a4798430f94ee1dca08bcc35022e0e345e24117986a2f141878117051a3f2c32b835a80f701ec60c8c0f040230425a7c40d1b2d2bee6bf8d8503d636a2187d04b022d0b9e1538310822f30d4173830f022e2f14533c1c5068231b40ea930700ea346c5338afb18de37dc0408d1695b3020c0b94a778ed205ca08bc117201129560348c7091d708ac1b54117861e0b9c08b8a5506822b645b88afb11d6019c6fb8d17015a330c53b4ad980d201bc66c4a5581b22954117823720fa2dc457d8c851bee47fc84b8d1694cf2b145a78a67010204f46a44a55868233cc06c81b7011a2dc4475c8eb15f62b6467e8a5499e703648778159011a008c0668cd996e223ac57d8d171bed045e08b8c978b322312475c27d1fa123160cd806f1f45045e0be82e7061e0d0446288eb022e32341b590c9023a060a646c1230305240e046854f8086060a08bc2e701b2045c2a78197190e08ba2a7ca07022e0b9c18783410a9e2bec74b8d531d02078c4f2454f81b2023400a822f02be165c677411791d605f4173830f068223140db82cd06d6432448181170a9e066a481c9031799321674b8df7048a3ac2481c19501b223ac0be8c8491d70b9c1878365192d2316475890319862312603cf490df52bfe034815892371c6c48d4afb84fa2c0a187cc3505ce0ec45e242e785ce0c3c82991a506820ebc96d87208c8337cc6bf430f85ce0c3c1a09052861f0c3c17380d9053a0ebc7528b71038e2eb2187c2e7186a036457083af196a31dc6468bcd22460c3c2cc806f03350c3e839862720f50b9e829864105ce2c0c15381a701b20ed418783150c5e1c540ec802100d62bec16b92111ac52bee15381b9044e08b4627865506d50c3e1538075061e40ec7eb87270aa60dac113901d1ac52a664688c0885cf19040e2930f260e075403a8afb05ce075c3128c6d19e62a6469e82051c010b9e68b8ad919ea37bc1738e0495f7346c320c0d921722bec15383130dbe0c4466c90390c82301a57dd0b9054e0c4c3678fd91a2e29543708aff13ca049c67b8afaa18718fc38d86210e4142e65818fd9175a0cac67950b7a16e07e40f68e7ea16f35440f08d4ea15f42bc0f781ed1ab942be74f82051aa1) (ReplayFast.packedGroup 6 0x4ae602f847f22e14a6e01d929aa56f112c2b287f8a4c701249314d31834634c2355c82d0d56198a956c7cf07f14a962f3841b22654a7e3738efc827704ec39b50d78c76435c93250ffa1fe42f2099c04d02654a7601780e9010d2f4606a909917a2449a94dc46121354a5e28d92a6903718740ef86f5103607ca941c21d21253ca60358f28851707dc10e81f326920a2a940c5ad24dd462e4dd866113550fee164918a8003102c22d85eb07f6000484d46678c8e0884333527d8ae6397e72f85009cff431c0fe81f11cfd3c2e1c78f0aa4f302bc24f917ca4eb164c1c5819aa4d304f483583210f21338e01a85eb07b11e1e7d88ce28d1b1bd434687570f0d1d6e019875aa4cb015c0f48086a17b187485e482b88c200ec415918ea4bf185439a525d9d063a640f18d54a297452c5c7525b967219845ee5255a4aa35bc6c581e11af5495692a81f903da3c3a92acf1903c63cca929c06b03b10c4e00e8312a48b49145755249852608da922c08312fd33961c58ce4a47f04f41c18f0c98a30d94628505b8e5e0eda695c7411a55115e35785690de6130c2c1905b101a203c3f78fa109b61bfc37d835108ae1eba91ac3a1244b41842d252218c460ffa90fc66924b5487633786bd0e25336e1b68cdaa01b02dc80652178e5641ba3f8d2d10d6a1fc290ac07120752fee0f58bfa9867085461942bb807a0aea908c36901ca195c119435d83e20d72545c06f151502e602d80b8a10701bc8414f3783ee077c79b51f58a3647d2906c3770dfd482e44a86af1141481e0568f52a4070dfc40f51ff80ea436267fc0ad19fd47d603b84049e2f3c5c2d14af18ac2157c5784c8f991e0fb28f0d1e10a0147c62d290610749132e15584caa2d311846e650f3822204b2756c57d0e253a5e22383c307be177a6bac09b06d50aa600a82a902422b12618c4cd21e529266a98ead03e23a5a35dc2ab0d75258e0be8c3086b70d6c6ba4287a2d229241438962a3df158c2af8934949329244b049a98ac2157c4d451e582f615f41b582c70e25362681083eb209e180c16e42d78bee17ec16b4d818bf20fc2515c5610abe28aa647c04d191d35e699487129aef324c3624cbb9b0232ea1adc35b1af207ac1008d769af30d6c6bc81e71b11434e2bd84708c5f0e1478646178c5e434c30b51e1a0420b728efc5870e8a062a81cd039101943ce15490f2a3ab180495051c3a34a470c1a351d39dca3bac3758ebc9887158c2b08a3092c7258c14091688d771aec26549ad8ac615844d644f198863a0a066c01300220332273c4f109cd147e62c83990a3e066a8e8c5630abe28f28e7c69f16c1470e1c987269eeb17fc1f5432b86560cec1938a4e9e8b02942ad4f3186de0dc44fd4db39b663cc46e680db1ab53cc606f80e31a653cae0368f29808a024278bc76f031936ce6ff8db301d234f2786c5871eea06324e2c0a313893c2e62787269adb0a9c8f04d6b8b06168268acd6d1e1635ac0f281fd1a293c2e6b6820503de34526b5cd6b03e23c2a6b6cd6d1e1a07840fc8d149e1b3cc40f18d889adb3c5c78681ed1ad9360e28e819a991f012c6474d819b0237340738d5a9b0303ac0768d3299773aac65d8d529aeb36047948f2b040a35d26c0cf451b0607bc6c04f4583e207b47a24d259f3a34928e0c5cd09a546a62fd823685cf01bc03882e694930a1452451939fd644ca5dbc5630ac22eda66bcfcf19ae0daa8c8c06d020d4636120823d1d4146167d783a4a30317342e086c49bdf0dc46f78d2a9f831a7c1b88fc0a2fb161c1bf818f8b461dbc0c7516994a2296c1418966a0f705ec2e98c6b19253d5e4e9818e9ea70e148cc432b94a20cac5384bdf8ac615842af8bde9d4f161c1bf931a99db3a9c6764df78fba169263ac36f06e2261a629c01b18e92fde1cc8df697e70e343a6482990521f0a5c8c23300924b62197c57520ce1c3a177c13f0f22207a0b6c11705de05b46298b03178a2a945c78beb06da0cbc1bf8c7f18d105b61c6816d076d0c3e958818282db0bbc1878a4304e605b2288c36b05ee099a187c2ef20de144418e8f57154a2fac5fb80af166204fc1874b8d865a05ca371c6e317e62e42371c6b11719007e00f86e30bbd382e8be8e0a85df0bbc9038c5305de3ada637c39902f63f3c63742ef81b245a489190730c4e0e642cc8a4302f603646078dbb118a3d4c8c082ef18ee41ea8c0d123181e0e642cc819b060e0d1285cc013217140160098011019d315662a9004a2ff0114046517d8046007406646a19f761a828b1c61f22c545e60f08e888dc71b8c01380cca2d33d4c14e5167855e0daa6fbc17d1bed457e2ca931485e30e0c17842ef9ea60a62124c1c7065609241774ce58b2e33928aec1f11e5d454e2bb88d2a29b0614942822ea2972c0c0d78b3c971b1abc5c65145a5864bdc386511d848a3cba888c36d057d4416024822ea1cb113c33c4fb986e21c02399c11b1f710dce10583730e6527de5fc89f716790096117864b0c0219da00fc025003e033286fc6d50dd941f6011801d01a12fce3598bf2a0a71ad42b3811b0f41123e2258499091d34c61de8d30a04b04fc0b84fd9815e2cc27a9d07304b236ea6fbcfcf20a5349e1c98d269a370e4468d4d3180ca474c5584cdb86660e8266cc36b19a3097c83e4cc38bf60702630c37b07411e9e026922485e3))) (q (q (ReplayFast.packedGroup 6 0x25241bb9346915747bc2d2880f1f42241c91f88ab114622dc357920c97a719040f181fd1e7d24e692e8e9492431bdc1b54721871a1c8206dd38b01b5230623f8e0281b717542e3867b01b6002c49088c10e22151c82b48c18baa171c33d88c0924317542e3867b01b61cac5e940db81b623a600590589153104420e8d8c90db122c45488e9015a21b247dc5670986046c3f8480390063eda44ac8951e0d23de0478db284630e2c0be85c7003208341188c5f0381232e63f9202902f3c8c0f58f128e73179c02081f70e711e660638c9e8e3b117422d8dd08017002c249871d270e227a38ec71912864ce400547199242227a06dd3391285002e00580db270a1c647f688ca8e33227c38e87990016036c9c293190e324dcc2c08595102d220e47b88fa902f24e44a14719a6321c623ccc00b01b64e142cc889f26e64d5c38cc8371dfd002e06d871d270a1c6400585af271e227a005c02119ee3eec0bd8ca9102e20dc00587291286169440c87c1121e22cc1bf824b1105036e9c285d50b8e19ec06d871926e6227a06dd38501b63bbc3cc89311229036e9c28dd519ee00840138cb51dde3eec9798dd90882033c6b38e0701b621e26eac5d50b8e4e2433d4c81a292066a465c5d50b8e19e42c888cb0ada16b45e9c8371dcd232e2ea85c70cf20f1c1e18fbb08f220dc65448c1906e3e1238ec71d113d20de41b8948902f0f1c1e184788e3b4e142ea85c7078e0f0c490871d102e434c9b986790b2a1c644a993910a59205e49088170a6624840bd85771f761654298481782f617542e78817118215dc7dd871925961a52460c38d102e232c46083b0919717542e782910d2923061e283c30e3a24844a185cf0b8e0e3440b817b0a5a16549ab863f088e076c00c9385037e3a242ec86c526c20edc38a8bd326ee3cdc45d481799021c76490817b0baa173c34a871d26e63eec9ab84bb096e10fc97f817b270a173c010881704ba0bf48a148178032171c0df82910aee205a45dc8bb1182201446548179baa425c465471d8baa173c34a817b270a171c00c85950b321c6438e938d04ae0a4499b81bf081211042e785c70c7e00a4010815b078a3bdc72c8f091dc63a9473f8816a71b1c6486653858baa173c44f817b12424e141c68695051a4e349c99394a71b0e342ea85cf0d2a0a340bd938d0aee4e567dd8719076d4e369c385d51242171c2968595271a24841c685330b8e32041498183046e498c1d85385913e4e1449085d50b9e1a547cc93938baa171c2bd857d097619dc1478fcaa72313e498b5385913e24849c78eeea6c317542e793849903173c2e383c5004200641e18c80a2d33b2c8b48ee6911317542e3867b032e2222640c63f190113a61e383c3079213a42739360a71f1c649ab8730a71b4d5c33b5387878e0f0c9c3538b8baa171c1e383c308e611d49c4c5790cf14e1e2bd8472a70b1a549c1c0c71b754dfe1b89062a69f480c7cf88d4927704fc72c4901827e24ea456d34f078a0f0c7658ed9081a3b92452c8ad120204fc45249399166243c49c89490ac64dfa8b3c21722cd24c61e189311dad4e064499069110d363e20a8d8ea6ff1d14901537d881214ca977c33d06da046c35992ef07414dee83083a0a6f3125c2d14cf782fa33da2cec59d259b4b3440753778b0a161c45453758162123a9b9c17b0af63eea9b8c341076930e61c6836a8f430ccc35883710f861e8442d835518714dbe014801926dd33661578cd8a6df31140988182a6db1ac477d536b8e560ee29b4c72b20f14d9e2ca8520a6cb1a5462c5149805200841839148a6c70f0c1e486c126c315d4280535b881e35727f0c3c7078619d47f04fbf86e23efa9abc17b0afa3eea47bc6af11ed4d561b88dda86230a9c1a0838706214d2e24b880492630f14771934b081a3bda26cc4d9126122561e18ed700520064096889509b238b244bc897027e21fa47bc6b111ed41068208520a4bb359c0f18ea4a16f42dc92e528d90f2127c4944cad819e4172490c17b195923861468fca906f248433088e08ebf0e2c94640bd813220dc3af80bca50717b49415337897212f42b69336a69b122c49448ad827a050445649358b2a156a47dc9350d6623ea9a1c58707063c5a905c293076146ce8d9897a9bab1be42ea85c70bb20f0c44f89310af619dc49086c50d5e3b4c77d84611ba9327e1ca8fa2911f1be464f888f113e32b62b89336911f05ec447817b0b8e1764294920b0d8a32b264fc3c526864d3464f840b26694d369a0934ca6a316bc2ad534da69a4cd29a1c3c326854d3e1e283c3269e3b242088ecca69f102c20b8edaa69b0f141e18ed708163b8a9a5c4090b9e171c31e4b4f88362d3a99ad33519464d04777534985224ad29a3d17312614d166fb8858a6873b5c64e93418b5e16ac7dd533b88be3b3a99cc929092e248299bc5911f754cd62d88cb525a716a42d68fba87b713641ed51ad8bce106c969913285fb0bf48d653338c961934136532f8b824d2a4f0c11b13c14c860359188a637014c071841d010d1e7622e879ca53717ac94d53118c72295a848c10b21214bf6250849b17b14bde2f481f717fd4bce2c884bca51301041ec4973809a25cc94450d783e2184c07690d6a5cf08fc23d52d38f8e4992928c1e901ce015c92892649e5710ac07e8f2aa58f017c23f80df1819) (ReplayFast.packedGroup 6 0x2792453c00b19bd22960058cd48d1f002c34748a38016313a450c00b2169227e005932c912f002c994489580164002449c00b2105212e005884a9123002c864488f8016419a400c00b100104d600581348bbf002c2ef402b801600aa445c4191ad122261de925e910f184c02b81f9110e0cb40e648878bd207e4019923c90fb015c1ae871890f311fc5e7487381f2341a438c06d237d11b6071846c90db012491448618c3a019460a929490bf10cc594918708d6119488347f18ace1fc2415c04707d90c568d8831503a920565c98b190cc22e0a3f4c5f50cf11f1e3128fda8eb72b943e3929c8e33015c3ad47178c224a52383c0ed16551b5e2f58041043a48aa350c0dd0b8d0e9e24f83a68c7b0cc49a745d9871a2c122eac36505a9173e7e589708b8f07dc10d88bc8b73026460045819c9a42346aa44e9866e0cf456544d993c22752250c00b0c0242d2001d35d00063d621e2c0352256021a1e1c01521d9056697e8bca80f7128424b8bce804f29240138d5d03d23a7a013c20303d6354200cc2850495002e00587191285002e013890f113e002c2cd801900f64a342d288190f820cf41e283711291002e00580190afa4d5c2c083c3101a204440c8f9d0ed21f0467b9317023205621e4c37f1809056619e83a502ea0384436400b8032217c0bd800b19ee3eec430928d0b2a16940ac887280170cf42cd80270016151c2bb857d10e221f41b88c410d9e1cc438f43c78ac64dfa1e2c8d511650f0e94685a484630834147826c82b31dbc90140298b2e1e62010c5910e3d006600c8021128600a44479335122e124c98940298042250c2e780190b8e18f41e283c3115a1fa496940218b9e00642e3863d0b3600849be8531004e0f141e189310fd21cc42ca84e88043245400cc5d50052009c4a181590e62110420485d900160f147748ed9003203dc9a68dfe80330f0c76585cf0b8e18fc77285e719460f1476c800b1dd2008400c8eab04624d7c382870911923a747758fbb0dce07dc91387171d2508c600583c31dd23b2c7558ee70bd620ac6e641598052002c1e28f031dc611044438eee80f7002c11840298baa0f1c0ac80291d8e01ec43c4029804e00a400c83c30e2e1cc49ab83c91d72326c7dd85750e0e04b476184d91c410f2601387310e2e0084350833d065a23f437089090a5a15d49b18cf71f764364453813f18f901ee2e785c70042006431f90af1ac607640df9227051e01ea0acc5d5078e10240ac82df00160f140148021078631641c987270b2a056c92c83c90d423ae475d8d551c9a205436b852d0fa216e426a91928d43009c19e833711e10f26014802102b635942ee8ec482b30f1c005802900420f246b28ec518b205642eec1691cad0f26005802900420f2462c815887930f1c2ee800b18b20f244528e4d087e1ba472843c9878a0f249b345dd8baa0f1c35085dd1cb2359c43fc1691d8d1a866ad8e4f02d23af22eec943004e1cc42ecd3391fc24e2a2eac4b5262612d429385290b8e176436285d50b2216cc2b888948bab4d04014802102fa05ec0ad888f10fe240463e43c7878a0f0c2e785c70c7e111c25884b5078e008400c8879196a359c77b81fd040607c474a8eb7248e3a921e3c027068e002c3988393078e151c2ba87270dc214b21e3c027068e0e4c44587310b9e0d2415382b1001600a401083c70e4e154c2ca815b0a5a3f7418d928711110f1e01383470bba17542e785c7078e1c5c18386e10d424d5c44b8c7c9117002c1cc88a2910f11f449448798812036400583c507863c0c76b8ee31ace00d402c80870d3643dc7778825087e465477b486d804e22cc61b890e846341cc01387310b324d5a06dc0ab1155009e01380db11d2250c2ae85630ac23e644488fe11141009e1c688e9128608c4005886d0b02161c433802710fd21b61c6823110f21cac013886d10fd009e06d8027052617542e38fdf07624dbc0c1867718ad21b643688e91286168c4068f9d071a08c4005923f112602ac44385950e4e1b84445489381b6002c82e9380910f225c8ef487981b62fcc013486d91d2250c99c8fdf113d08c61c580db004e0a4c1d8800b1145033e2cc8866804f21e444380cf01b63f7c2ea85c70042009c6dd8fdd01a219dc14682312095033e443800b01b6009c01080cf20ba23a44a1928d078a3f7c25d8dff1dd221b476c4887910e36ec005888702fa316444980211971224e06d800b0b9e008410688bb0612450a443c0db001600840138cad11d2250c43f888711260e146024837870e20da46cc3412065235e708911d1ea122ee1c4828d1fa522de7518f01048a3812455d18d1909220e09e934290cf1cac82b40db81b6227a41bc34124b1036e7ee8c4511d2036c669937281b720dc47484bb01b520de41b88e9128631140bd80db092617542e785c70052008400c80271fbe03ec07e8291037e18fc10b91c5030604c4296875f26ee22ec68a83a922b520de474894310ce036c7ef8837188a171c2ec86c50baa19e42498efb11564ad4441486790ce05ec00585d500521764013838b07624e0c2cc8c59042e41d41b5830703060b1415748678016219c1c583b1114716646408c5890cf3114474894301b6124c2d2880d101e3e747d088b710ce238c45188d922e60d2c63488d6916f23a44a180db092631142d2880f1f42)) (q (ReplayFast.packedGroup 6 0x375c023808f26b2019c3bc8e0501aa1bd2355c5e9223110f630e843d1dea187e39e8dd6887b375c0ef900b1e021e7476a843d0c3a1cf477a861f03be1e748708ed48d1b18740ef80f91bae381410d80390dea1a3440d878508aa3b5480f88f310123bd21e9c71921662782003c0071c560f4c7828aad25860b2c7628c350d1308146b243d38c1a179c1dd86a70dd616fc76281a31d463fa472b816520063592003d28525623c1416686eb1d89000622d86470c1a105c2f383bb08fa1a2400091f7157e0f4c3e88007007e3a4c3558e2b250a3c12344c47d0c8e1f1441986888feb396c7808ec503f63a4c02281b51dfa10ec2208ed51dda116c3758f05250a48dc1658e2b186a00fc10c91f70fea3a027dbc06b008a491a3adc75b1bad352e98b84f91a953ebe2b186b10e821f0a7d2c1990a8e3e627cfc3ef07e23e56235846521513e1616792368a57156c93785a90a553d6600a801102bd3d4602292409e8716c421f85309e6f187c822473d83ee1cf278ec37f19b53c5e1c7820d242208c681b82309e170e5c391463d86da18f20acc07b02b13c1e0be8f1c87b700fc1ed4e818bc645625a7c417169d278602b89e091b30e1c46c4e19888a4c82680c411257130ee2bc921c8d1f0d843474a1787f6285a336c66d187510ae21591ba99bb231466e435d80ae0d72288c38f0a2109261c08248991f3dd46474b57865a2d5a467c32d119d31a62c48d00982f00e460b451f8b32147a579c6430c112bc62ca9049163e326a567c59519361c8a433c8671fbe2b3c7834aef93ce3f746834add871a115a567cd070aba38445678ad5871a165422b4acf9602386457b486795e215844ee8aef10ce2b741bf812718d22b3c7ce8e8090cf341c2b08e1915e630141c1921715a9115e395845710cd3c1e4ec837f180a277a775c49f15ed00661bf80189d031edc66d4e19893e02bc81c85a49beb1cc4837400ba22a002c6dd4d078ac62c1a642d37b0b412c9e3948b26987319d411941ab84e6341c70c823d1e8506a60d481ab1871219601c88652125036e06d8c851c0608fc6fa4e7f80c2440c78090eb1de5339667288c69c67077c0fb8f3e9c3b3f147514e119fba226a473c8e7115d32e61c68cb89c1f164c0cd4d2b8ace1abc6954dc59fce35aa656c6571f71087e6568dd1043e370410e8dc499ab33541aa90529bab0a8c8294d8d8b0e41aa6bcd2eb01c935462c385630b41352e3948952909321243774d0f8b0e33fa683c68311ae090411f8e0e99ef237c4a28661123933ae2e885c90c7d33962e885c9034e069431f909699bf0e2c7e74cd79cfe431c74f81e31d15239e473887499ab4b447d78cda9803162c09f8c0091cf02b405788e699a702c46ff4cb9835205ec7e64c8b99160e92625cc4b1f9d32b610f8e8d04363aba10fc221043e3a0264acc95044232a2250c8a3207d09b61c7820d04da05ec1b582ad0941327e4d28c7f894e126c4d84c4fa31626125d7cbaf1a9639b40b58e1c975f2ebc6a281691c652ebe0b381651b0d228613688a104cd266e4cd849713312ea624b89b097430e2c2c988c524ea276c0be92fb0e5e416c1da830d1241274e4e9818c96ef164c4834b1f842a487a481c37d12050fee64f83fb1732061c5d68ba70b0a243c4078fa118fd2b6e25385a4920b04fc7864903a7062d422bbcf9f20d10fee1fd8a791f3215c42be857b0aee2eb45d78ba11752161c487880f1f424bc458f8baf175a0fec53c8587121e203c7d092d116ee1abc8b9909d06960e3432b8903133a30145d349038526060c62b83b08f6b18fc68a4457826a1c8a1fdc3fb133a061c5d68c4517520e2c627880f1f42115c7ee8bae88af24149688b771f3232342a381831f46066c005c0bf00150fee481872b188a2ea40c38bad189e203c7d08baf25a22ddc3da80d90abe0e2c0bd86af0b3236ec90686fb118a066c58f86571fbe32345d084a508ae2eac0a6889119260dac86883fb0305240e0c38bad189e203c7d08c4517520e2c1db8fdd175e4b445bb852d15b61d7c0408c8d100e359a3dacba7188a2ea41c587b51756166448188c503361cb43958bad175e127c22b815f174204348f347b5974e24143af80c911d23f747ef8baf17421ed458f828d041a44140c14c4f989e327e6228ba8989f313c7ef8ba0989f327c2af8c4e993f16145d34c9b8dba1b642ef4c8ba0c21682640c37125be0e8a469c57d11a5128610684a084630834118828f0943099c7e584a1045d31fe7ee869f175d31f62c8872d071a1c8a627c5a3092e2e9a3b5c1750ed60e8261bc5950e3d30562208d6698030dfc3c8c79103192f2e19e8371269d2c9e2c8856f0e4604d43924acba01a41a2524c4190eb527961818c6c839b00cc0f18057164e07323e7c61d26a61f3c93249e183d2440a4b8c03b07b1252601a841900ae3e524a1c21f014d24c64b891d508e904d631387110c9604d20bbc03d1fd6407c0bb9288889b014c226492980e6404248bc64b0c52177a48aceed1c0a038c6b2490f8abe1682484c37122e63ebc9aa49078ada12cc2d949018b0e3c5a356c5ef077607cc0d986ad0cbd23f6315825705fa075a372cd6d0dc9002e0058fa491e3002c78548e980163392471c00b191523260058d78917b002c68748b38016335a197c00b065d22b60058cea82a3002c0a848ab8016) (q (ReplayFast.packedGroup 6 0x38ac06883a9082a3b847f4908a81a338ac0d0803d1d46000c75a84231aca05947848e57075e467201ed13f1dea38ac0d182ff1d26079420f84231aca015c1ae80130022375c01e8f0505761de43bf80d521ee072c38c919b047203640688e04807b375c0d182ff1d2644fc77a81e5083e108c6b280571c5632c401e929d02ca3bb442f8e56807b13d489f8ef51c5600f43a5901f101206c410c8efd22023c221aec1a305fe3a4c89f8ef503ca107c2118d6500ae38ac01e8003195e32cc6eb85e31e0a180c27a83f1084210cc7708eed117211b41ae929c8bc7015c89f8ef503ca38ac15d877f21ee1c6494e80d91dda10cc2e7d2391e111456048846d1c09108e715803d00063ad4023843b21f646f48d58093117e3c147028e5700a2375c15d80992121107e17f8e9300063ad489f8ef5083e0ea66b280470751107e204913f1dea07940e280031d6a015c20a841d1dc23bb420f8013002240a46eb84230ef203540e58239249622da211ce2b057606c478284231df9107e42a8efd083e08846eb441f90aa3bf489f8ef503ca38ac01e81c5196220243bc877d01aa20bc0e582390a2a3c0445b8e81083e11542e083ee8a2b18a434a83ff0b8614547cf42ff80063ad489f8ef51c56013417f84090752359420a8ee1252e422a1d4c4090126488c0368eed08223b8217fc04d00063ad489f8ef505fe07c46b2843b237a024c9118e0500da3bb443c8ee085ff000c75a804d0c0e06fc65881c118ee0ea471582ff1aca10ec57542ff82ca0d1c17f8e568b6b245493944ef8c2618347518f0100f23f5a24aceed1a02381221bd0fd1d45000e21b8e93092a10ec0018e0500ce0134049419381a2064c6ba4495886e3a4c0018e05227e3bd47158cb11aca00c424a85cf1dc216d4204841d24ee408477684ef08ca49bc49445b59d46359477a85e3083e16d43148f008bc701cc6b28ea300ae3bd41018607034a09cc77690d701da17942f180871e0a3bf43a480d525ce11ec0848f01047213ac314864b1ffe034c1cc8ace8b9f359424a8ea3227e3bd41018e2b006210542e78eed2016435c78085e50bc63c1477e84eb1e11173e89f8ef51c5600c421b8e930b9e1a8477e45b58c2608fc9288dd6892b44fc77a8e2b0062125477e85b51dc21a86413868d81ce375a2dad13f1dea1a3478080031c0a38ac318841f0b6a3bb2346c00310ba381220fc41f21cd12560018e05092a3c04311c2651859173e0269200892b44fc77a84371d26013471584950b6b080c018841d01da1a6c0b28ee11cae05ac7f48ec4886f000c702913f1dea38ac2da86231dfa10dc37a8822886f359477a81f7086e16dc7704437811e3a8c77a81f70c62173c21b863104ca44c2311cd65011e3a8c77a81f7007a4a0c80f88230b6e3b8431885cf252a183442e8f008b9f102487345b7882a1c5a2dac08f1d463bd40fb80470d56407c41185b51dc2184497b92951dda102443945b580e248ba21bd13d1e01000e0018e93011e3a8c89f8ef50d1a08e41208f01215a3594070913f1dea000c7498e2b011e3a8c0b28b2b1cae21347704037a1fa3b82001ce2b000600dc6eb40038c0e013405582731962000c6b2843700d625cc9138ee10c563c0424582410b6a10248b28dd68b6b3ca408285b70b9e2daa21bc0031aca02ac89f8ef51d4608f451187850f121d543ea85b51dc2340477684370b6e408477e84551bae037404c89428b6b44fc77a8ea303d609cc438862904d62b1a001c607009a44fc77a8e2b19620384101816b02ca3b1472b80031d46288c3c490f7263649947768409082a3e7c7708515254d000e1818fe900ea07548a18ee10472182c31584150006122c7804495a4023bb2236c41308d910f628d8e56884b059471540919bae02ac0478caf196602446b28057083a03a4489887c8123023c75a806701ee10ec023809081731bac782408f887a3b8405c8d650c463b542da8ef50d42381424a8f01047e023c06c85c71bad023e3118ed50172359421e8ee1008e1094036808e8d4302e46b2843d1dc2188c76a85b51dea08f4346c6a11bad188e34686231dd91a360ef868d0f3a375a346c43d1dc202e46b2806d0812105c80c8ef48c47188c70280410172359421e8ee103be49342158ef50d1a20243bc80d51cfe10062008e568d1b086c6eb46239bae01742f980b91aca10f477081df04364a8c06e80990ef2219406a845d22063bb430fc42b1e0102e621e8ee10d1a3b5430f8ef50c461b5c20c8eed202e493472b8e0501c202e46eb46d78d1a3b542f980570e79187e3468ed50be6015c21e8ee10c26106c36b861f10763bf411c88811e011a360198057087a3b840ef868d1dea17a43c1910314463c0470292910812107c86b8eec8f071e1437ad01f0d574d646eb468d887a4504770461f83be184c20d847b01aa1aaa05cc041047a077c951809901721de221ec1df00ca187c21e868d1aca104c2078eed1daa375c10d80e721c61e0c780468d887a187c37a8ed508161a3237ac43d0812187c30e81df008e43ec8908f051c560aec3bc80d50dea381440dc067012510f630f881b1aca10f4346ceed0d1a43a240dc61f0c3a01940198dd7182e039c92885ed07a608e477e92051e011cf660b8dd68c3f3bd439e861d0c3d1cf677a861d03be102420a8411081a35947768ed50d1a) (ReplayFast.packedGroup 6 0xde9078f00806700cc89d8d648067000c76a803308320142019c0331d46015c0018ed5006e0244749403781be395c01b8ec524ce109206fd0f11dc2037c74985fb00663a8c02b80031daa493c6eb8eed01d21c6c09d8f0081bf00cc751805700063b54048c1e3249e037a028d24f1dd900de0198ea300063b5401a8caf196602447498051006e1e143c48feb0faa05ac0b48e2b1cae043487887811dc23c1485e90c10bde162484d91330896159426b8802806f00cc75181ed00ae000c76a8035006e1f143e690990ea2021c0b480d90326395c8788ee1217a140c5454037806e024474980331d4607b402b80031daa00d4658880b1562449c72b823905be03ac3eb875102d6021c71580d9009204343c08f050bde44cc26a81310592058c0c9c0911d2600cc75181ed00ae01f448a8133087e3cda0b1c06f0326382a075c0331d4607b489382df156208e44058e57217a430428180eb1dfa481445b8c5902c503ae2c480031daa00d46578cb30bd6338c84d84c3256d02460198ea303da015c0018ed5006a32bc65985f300a202443a587491fd6407c06a9099157e12ac0f981b30572159415982b501d63bb40d0924d1dc22ac489390bd2182082c17084c30b12112c13141a19e0a17dc10c80031daa2afc22a80d5006604cc89c8efd02734a6c6eb41339d463c0445b925681d7000c76a80331d46015c3ad409180663a8c02b80031daa01440b58e2b03da00d404380d90122037e3ad8eec8123000c76a85f3087e01d40d982b905623c147d484f9264901d63bf87cb229e2afa028c00300a23b52033c5b101b212f2028c40f006f3b8487885dc806700dc6b280331c5605ac0b28ec5224a395a01bc0031daa00cc715803f196248cc0358e93207608e46eb80371c0a026409c8eed08ba037c0288eb51cb63c0403380a704423bf43a78409086216e4770406788ba17cc3ac875710621f243338ae507ea3bf2028c273020a43a201bcdd700063b5465892331d2617cc0358625006638ac8aa885d1d6a3c0401b8eed088643e477e8461231e20c43e58fa907b63c1201bc21b00063b54075850722de3b82019c1a1006e395c0198e9324ce05a47624033806e395c9278eed00fa05a4762803303ea3ad48aa8e0500ce3c24080917a806700cc9278eed006e395c02a80031daa106401a850300a238148aa885d1d6a3c04076869b09fa3b82028c0031daa106401a862501c6021c3a58feb1116451c77e40378066140c3128075006e3ffc7704037996201d44368e93224a3b143128cf1006e000c76a924f1dda01645248dd68067493c0018ed50066499c7498eed0266485481d89191c0a01440358ee108fe359420783f90fa23fac4458090826704cc0d0ce191ac904ee23e8c0c826700cc9338e930c4a32c40998e05198a096c17e413380063b547768419224a395c02a807d0be6010405580e300ce3ad408381f5089a1dec3a58219043a3fac77e909b12fa115424091771e01019e07180031daa106412b8f010902019c048d12f1df9019e22d91f31ad100ce3218033085a3b82019ce191aca3b14312803319e21772019ce191aca016420480031daa32c4019807122aa21b475a8e930be61cf2019cec51c32359401b8409087e00ca01bccb103f207fc7498eb5009248c4661825305923ec2019ce051aca01640018ed5006a3bb448a847f255a021a001c00300ce00dc019843b1ac900ce001803300cf448477a403382663bb401980671d2500ce0488ea303423b8430881fd006611b4702807103621c1c75a4133886600da048c03702760f7c09980030122498c7494091812243dc41281f10c2600dc2049294827707c401b800309ee1084219927f1dc23bb409d8e92812300dc204807d05fe3a4c38c84331dda024448a42ff8266072c001413383e200dc76288871d2604cc17f8dd68267000c3a480d520ca1bac72b8f05021a183c7ef813285ff015c204929d08663bb2033c0030c0e498c76285dd0006012c27b806724fd06c6001804b196206c410281fd1d8a491c74941b183623f5c78041b183423b8401b84331dda22e46eb41a1884200da05cc2031fae3ad201bc003006e3a4c27b927680cf3f7c83b403780ce35940d08ea30172105401b40b983423a8c0d380b900064774782804b09ee413c1f892e315d217042e185330ada1abc3598aed11922b320d0c2ff00ce3594001804b196213dc82783f10b82068420a841d1dc23bb493884048343000c02584f725c63bf482780671aca015c30980b919620d740d0846508d604446eb852b03623b843bc8bd1021a395a1aecd6500ae184c01980b90006477478285e51dda02442da42ff8006012c00e84f7209e3f7c09641a1809613dc827812d08d63e6209dc61300661452033c1a10172000c025932106be46247518e5700a2019c036808f1c0a3b8475a83bd24463bb46eb84111a0211fc04c80390fa204ec88540b9800602e476281cb1d2607f40f28d6526423a8a0e5c60724c502e610281fb03de3594749803d9ea23a8a001c0031d8a44fc77a80b900063b1471590fb02d63592001c0031d6a44fc77a803d01a318442778ee0807b000c75a8e2b196200f475181cb1aca0344749804d05fe491a068c03d1d46072c6b2913f1dea07f406842ff80ea422a0e5c04708764902068c0031d6a00f4751913f1dea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140c01e8079095e14b40b586eb1c5613e478240b9875e45841a491d9053902460198ef5000e35940018ed5006a25ec22a8079800e35940328ee100b200040018ed5006a01ac04380d901d612ea035c0331dea0194770861100063b540008c1a80cb109c01e405180a23a8c00080071aca000c76a803500d6209487b844d1c0a01c401e803300ca3bb422380ed0c620242032c0031daa01ac4118feb02723bf424980511d4600040038d6500063b5401a806b104a43dc2268e0500663bd44118feb12f64a944109099007a32bc65986231e0218340328565006a016458b9353010e121c24184c301ce49aa035c0511d4600040198ef500063b548ca8f010c56001c6b28035007a179c31d86111dc2109c03c8eed01da01ac043874b012f3fac0744091810e01ae02a843d1ffd01460018ed5000e359401a803d00663bd42f390d71dda0144032c4271dc101460038d650d1a00cc77a80071aca000c76a80350bce435c7768f090b6246b43e784d5006f140c2964007807a00cc77a80070c2200da003c00100063b540198ef5000e03547764007888200f2000c0011dfa01440038d6480a3019475180331dea32c4101820503fa3ad476280511d25001e0008efd00ca3a8c01e80071e0200cc77a80031daa01ac74981f703f63ad4762842f08823b84776847d1bae2b9496387c51c0a426412a917113ca018c72b406b80023bf40328ea300d600f40038f0100663bd465881b50c0201148ea8eb51bae0704913822b040218c47628ee118220bf48b28c6d04c23812032c0331dea07c40f281eb1aca3a4c0da8eb4800f00cc77a80071d6a019475181f103ca35940da8e9280cb001c75a80331dea32c403280511cb63a4c0fe8d64800f00cc77a8cb1040607ac1008d651d46076c762400180663bd40038eb5040607ac1008d651d463b1401e8cb103b63c040008037885e3b82000c03d00021104776400180663bd400180011da9001e01e80031daa00cc77a80071d4607c40f28d651d2601142178441100e3b847768e05258e375a003c03d00063b540198ef5000e3a4c0fe8d651cb610bc2208f011dc200047764007807a01940018ed500663bd42f38cb1006e3f5c780860d0c8e3edc6b28dd7253611843e287c90f96426441791590cc608640038ee1012e2c5a032c0331dea3b143fa8688806f00cc77a80031daa32c400d801100e201ac03c8e051aca3b841028ec500ca089c6eb88fd006e4a6a032c1bb037e0b0c2e085c32026075c10b82fc80a318041168b81037a004c00882c32346404c2e5821705fa075201ec06500663bd401e8d6500063b540288feb254a135478485b10a65019601e8d6500063b540198ef5006a01447f5897b1dda11746eb4051807a35940198ef500063b5465887850fa2014475a8065040a07c40fe86371d8a3a8c74990fd1dc22c5c04b8f010172024400d92db24f60bf204bccb122ea11f47028eed04aa03ec03891a7248d01960328f08812300cc77a823904ae11ec75140678066034477a406590461d2c0018ed500663bd42f3863b0c2218347708f0100063b5401e8d65006a00cc77a92911c0a014c98d808700ce3bb2028c8230fa21d2c0018ed5007a359401a80331dea179c1019195089a3c0470292911dc201643088bff07fa3bb428180eb0a6100f60018ed500663bd42f380511d4601947708611007a02443e8882317fe46547768f0110ba3c2470285b100be0ff428185308123000c76a80511d4601ac8c48e2b007e00f40198ef50bce20b47f5901f07b21ffc26a8f0501223b1404b81771d25024603580031daa00cc77a85e719620adc7498f09008a18140df9227043218ac8c08f010df21c143328efc807b019477080331dea000c76a803d1d2607dc75a8dd7237a488c048403d80a200f2048ce05258e3bb203ac1f7012601147494065886e01460288e93008a0194770806d012501960018ed500a23a4c0198ef500ca07ac75a81b51dfa375c94d87c5213202548de80fd092901960288e9300063b540198ef5195e32cc03a8efd036a3ad40488ee101be38146eb85e71446019430987890faa0ff43c28feb214e1214244823d0076026406e897112f634c44238565098605143fc40df81be3bb407c85ce81d716c478440df80663bd430980031daa03565fe8dd68123014474980751dfa06d475a80d50122381206ac0031daa00cc77a85e717f60174776883b0c3d02460288e9300ea3bf40da8eb500663bd40018ed50bce4a44780883b00c2100203ac0331dea184c0018ed50bce18ec4118feb027101460198ef50c26000c76a81e5239a014477080031daa01040198ef503ca3fac80f897b1012115410c8075104203540488efd265e037c77680e99be2375a06fc1c50856439c702805d026502460198ef503ca000c76a85e70082407c0d988091fd612ac4bd808f1d6a184c0d1807d077647dc32f84610d5a3bb426282a50d3203f43b180f5134901d60198ef50c26000c8cf8ed480a301940478eb500063b5402080331dea079403e8caf1966014477680fd12f202448b890bd01be1e145588239053201d41b340df8b1201042f38feb203e25ec25588090896159426183d719921512048c04103ca1f443eb901f0f1620248f68ab080a3023c75a80031daa01040198ef503ca21844bc80f71bae38146f8910f1a01) (ReplayFast.packedGroup 6 0x1b92270c585152d136e08c8f4689af158c9668d50807b1ac401e41ad8cae1c140d644cf867a47c2262c72b18dd12ae1a4831689430cf46424495a2e63f9c48744898c4e304c3c382a7193106b616d81ad15c112063168480890f08741d4448583723082241c6e1106d04e62ba81390e1512067ff840700e6397223dc2ad035111ae2ba870e88af0e4c36d872687b3133c351415398b213242cc81531cb9067e2cb81a1033d0efe1b68dda877b087414c8c37072e16f21ddc7150269002e1cc800a875316542648399034231640cf81538a42149494840e381c622740a989471fba2272170c8130b49054e0a9893682ef16149a5415388ae054c2b186f3077d054e22b82e1116205dc0a983a91e8e21ba0bbc595073223146dd8153075221bc2648c0b02ed0ea66dd80ab02a60ea43f68fdf0fbe21ac1ec847a82a7445c0aa8153029a36ec05f842308d6158c0c186f907760ef408c804b02461a0424086af0a363d92240c8ff11ea0cdc96e42e188ae0b84622892e85c30ea43f7880f05c11136226911685c30b842d243c187321b846cb43bf87820efc0bc858723f511f6268814d023a47a223dc3bd077e11b62c2848c889b147489144319f4a108e06180bf00550f5e061932281c7038c09f844d11610de62b18dc50f850d8e33a8fc709fe11d2170c49f124d038e22b83bd0782160c2848fe5102216942d085630ac2108c44e80e305c23f7445a892306b221ec24f892a86b310c46dd42e19fba24ca159c575056505be2cc801681c70ef41e085830a123f9440887fd0eda1ddc0bc8363031a0d64170855d0ac622740c6838506f2062c07183d7030a04640b8831d260a0ec4477829110f5038e0c2811902de038c2d2446b82ee3d1a218c0c30861108e26a8503084614b222bc4231281113609b911686bb046c1ae43d787ae244221ec29325690ea61dd83c107510b861e083bd05c10d76359835c886f36ec948851e886302fc0bb91e688571b047e3442587fe40442e0801107dd108e0c3889c85c30b843fb8508883f149c5d04405851e3c5a1b1c58b24061dcc7f2836288030cf41fcc37111a90fd619e8fc087b71abc6f743d9924e247c24c887687af3f7444643a98d5e159c26d43678726086a1b1c3c1077a04fc284435f81020cd40ba435d89c214dc271432f865e02c40568a9a865f2dac0578a68839b0bac0e642ff8666335213ec0af263e062a123c381038e09f412342e1877e0f043d642dfa5a21fc442c853d0fba243a05cc56f0e25024604880b88593164c075c1510335010602080ea85731cc47774017871a15e400b42b79b0a07b479742b598b20e4c58283c2825704ac6228130802f005c22b42b3802e2b72152c01715a90a6600b8ace84c7005c578400b802e002a130c017094108ae00b8916843b005c64d4135802e04d210dc017164d07ce00b88f083b7005c47441d7802e23220eac0171d2d06d600b832e8363005c4564151802e05420d4c0171155069e00b88a6834b005c45141a1802e227a0c9c017112d05de00b8894828b005c449413b802e212a09cc017111d04ce00b880081eb005c2ef402b802e00aa076c8eb037d03ae25585f324590186030912c81d3112c63440df83ea35fa06ec1e91ae503562b1858509361672047c7c1185d005e00b8ce480f315ac297407581ee36ea032cffd003f007c79d81e31b49007e0fe81e51af5005e4638017003e023c06f401f802e01e44634017803e01d414985c90bae384433c88df052223b449285d10d2a069407e80f701aa037400b80e909023e4c1108f26802f007c07e8075052617242eb88c71c2219e41d680df00ca156400b847719ed03a670b82211c19037e06f807481bb007c07b807501ba36dc61280df875a3f3a06ec5d70ba2007c03a82910d2a23b414988df0b92384433c80fd01ee035449280b7090222bc61f8cde81ab069c0d28e8901aa08846da8de9048a377a06acf831e720914709407591363f744638075030e226a068c577205d01d62e885c90c7e1cc403a40b98e3a372204bc09910c902468b4871d2675023e0d381a519d621a203ac1a7034a01d203cc5d10b9206940d3863f00cd01d674a806b9dee0794752406797a6190478981f11e4501962a68fce80a3158c1d3401f9c22251400f837100c9007e708894504e6014449f801f121a226c2b8818502323f7c48e85690f4223e4093892d067a461434f401f9c22175c2e885c90bb606a40be836300ce0a3400f88e71895019e2eb85c9034a19e446f8c95185501460288065921a32e444d40519c2225142b1887504e601441d187bf0fba0e9c49240518736166c1be837f11da3434457403d86663efa019c5631901001e96d930f0e3d000e0db88bc8003000c76a80331dea0004204840d082e106c7708eed1aca001c01e8eb521fa3cac70e403d800e00cc77a80031daa000420d8d65081a3b84036840900e9001e0198ef500063b54000841b1aca105c776840d1dc210ac780806d0812179c9118eb51bae4b14749923b011e086c3be8ea30f3618c499e90e71c0900060198003000e3bb476a8ef50002025c41140018066000c0288eb500ce3b54000919f1de9001e0288eb500063b540038d65006a000465880651dc20164035808701b23c2401e80b91d8900f60038d6500ca3b840198ef50c2202443e2909926a6)) (q (ReplayFast.packedGroup 6 0x1a52345ca0b0f8627f233fc4410a6519de17190fe8ce33cbc7a681e51e2919161978e0689e313c432281ef204d191674581e11d3d18de0b48d3e83b70e2c2cb817d0336076c04e91068c333b9475e81ef1d39173e2e09208897f0e2410688e107924ccc33b44a782fe4052242d2bd046d10ce5618ac925a22ada0f3c1e71afd0ff656385db14ad0f261198601045d0ae62b1856116c9058e3b48cfc815b1df477b40598572268c05680590792058c65a85950cfe4c52056c2b91346016415c844d01a602b4703416380b2166c15c863718e5016615c89a302c6016415c83c90b361cc43ce81970c6e19c429284bf1945058e15c89a30b2a016411c82b90792140c2cd87310f3a18dc25d81630812328c3388ee7090a22941fe44278fa620d434541638b360ae425384bd0e62165402c83c90782328c765867102c6229482486450a323b9476c840d1761058e0dc86bf15e5016615c89a30b36165439882b90792016426486c1032e15d47e3866b0c6e149425f8ca30ab6114c009801b013a23da02cc59b0e620ae41e485030b9e115433a8fc70d7e058c06980ad0752000429980590dea37fa02cc4090882109c219843f1a7a37f46fd8e0100b2186401a91b28b9f0ae42cd869d0c6e16944068f9d0b9e270c6878a008deb127c5dd40ad8dea02b453f44a7894e2ec237ac0af0162298a33fc8a5041a06e433982348ce316543358671114a087482443fda0923ba428e85191c9e3b64031861507fa1f4c41a867e8b9f05f42e742b98d3a0ae44ae45cf8b2a1cc41cc8dbb222e2314641907d2172144c448809d0ab61c242e741638b2a4c9c0b18dba8cdb166c25d861f1ddd0f061f58603191d0ea638a866c85730f041e483a90856149415c43a987820f241d486f50d82065c33586710b2a087482483d903510ea62cd83a901a61a3425d871e8753165c0be83c109920f246dd873b032e15d433586712172156c10e809d07511cee2cd8731224641cc36e829d0e7516fe1bd837d1699058e1cc817d222e23140b182cb21a10f0634e8777078228ec2af927913990f062df83c90b360f04106817d1b761a8c06580c9000608bc11a82590cea230a1e0c7770b0a0f2434e87891476243c40c87c1074a0c7419383c1142d16fe3bb869d145649e44e687770d3a28ac1d383c902fa20643e085bf072a0834649859b093e1ab43d0c4cf04e6347c2f7c5ef046516fe1e4869d0f120e9418e87a112c60e442df8d1a8f430c9c50b479d9f8e1afc35c879a8f1309fc50441d78af2075a336c66d043912362c2844b092e12321e4c69d12ba1a7450f869d0792198e24f8a3687931a7433183c906da0ccc91287888f3706a4131478991aa27321e4ca0d07922702331c6630a4a1ddc3c4869d1476157c1d388190f820efc9938a168f131a7450747838d06123a3bbc69d146d198e34e895d0d3a198c24f84a71449198e3b184c90d3a198c3bb85870b36286c0578c050b4a0e141c1880d1402284c7ce85951a4e1b840c584bd0d2604dc6ff90e70a41198e34e877706fe169460288190cc628323bbc69d0eee27323bfc55f14751df62068ee2815b02b45aa47778b3612f43b687768e6f146439b4777a64e1cd215cc76d0b3612f415c476d893e31fc5e747638b3614ca36bd32706861b5c763475b825e1414716475994d62a0416f8a868eab3b64772840d082a3b2c0238d5a8e97011c83647458e8a1d263a4840d26b51d2676d841b1ab11d167648ecd082a355a282c50512b51cf62c3858512d51cee60991310e0f084411946a3841a44da34ecc450e0e1a747ef8fdd0b361cc44b686a30d5a41bc09e899a8d3b1cec88b42af8db21a741578d0904391cee09b87070e763f7c7ee86a39352166c398896d20de3c341bf86a28e77166c28e91231fba1cc234ec5c10b8a170c157869c831f161c0c7473798b24a4472e47358dae0d0c75e471f865e37fa383cfdd0e0d1c663278717813a114a36bc33d065a1b5a385cc130e491ba63748ee4829f055c0a7802a8e0f3f7c37ac59b0d1a1ab2375c59b1be91b9642e869e8daf0cdc5ba46ad8e6231ca355c32d15a51a8e4b3899f132e268424b93428d4326cc4c782df135d1a7e153831a8d37158c2af89b489db11cc27684768d330b2c1b544df8d5e137a346c49f094a2f62344c4410866013a333cf69169e363c7b042df82360b7a098c60720fa04c22a5d3310cd902862a580a08263469c09846658046134495f46638f82336a2a4c5491f31197e1b088c5112119062cb83951f46066c0a681a68c6f127c2528bb28c634b6c98785d88c474c2c4e7461f975226aa307c22f046e17d495d460d8642375206fc0df1e25181e00e8011026118162be9303051a08342be914c8b7b16f441045f7893e16922f9c6b30236300a2f7c6710cd603d22f1c0271601177e2e291ca8baf0f8423a45bf85ce321a270c58709c116e62dc85be85c342dc2eb8b0e81e703cc3b082e08bbb0ddc24a45db8b0e1d1468745d78bf6246a2e8cfdf147d173e14e82328b9331443c340e381c6197a007c0e3001d16fe07185be8b7b038c39a45b981c61cea2dac0e30e6d15de2bb8a3e8b3b0e2410691512095024604891688aef061c28a4565a09e410a2a2c5b11dad14ae14284ce8a3f33ec3d8815e8a2b28fc283cc450a5913fe1ee853089df0cdc7d744e39926) (ReplayFast.packedGroup 6 0x1fb452b4725841e0844229415796b201640ab8bb314fa4c7c834415780b21584392412382f60e4c37085951a4e0a9c6b68123023a1e1c448862b02ae1a7a392c5bf0b4620347ce8a850cdb41a45dd45bf8b0a161c53f453f820e3ba47da8e9c85ef3e84656408f900a4bc4330853f0fb5016602c87250cda023c5b282b916be16142d1880f10323e843e093551696054c8e7408f80b21c94336837d0fea2f8a02cc0590cda1c943e9808f05ee2c345b6835725e2262442d80a10f824c9c2df87f885ef15842c29379101a20643ef87c105ee1cf440287f68e7b2c4c39e8b52811f016433687250fa60df404787f50f3a2cd2047c5610b0a023c9bc837106de2c6c406881901421f7c3e0898705ee09fc7cb8b20806709dc330803280b319b439280590fa51fe666d8b4326aa2d223fbd3551611023e1be85610b0a023c9bc47d38fa62dac1be8a390feb0dc43f8c33d24691f4e2b0858526f220343ef82f710321f043e98a0b26aa27fa3e9c5610b0a4de440c87c10fa51fb613d8c268fa70df419e83a106e2291a3cec277099d092e1be82770495023e04788188eb73f74517473d86de376a39dc27713f11c967ee8a090cda3f74267870984f6279a383c0a10dad0a6e050829a80b305f42cd80588cdb2eec5da8707176e19b217bc5971a4e346c34182f68cdb16142cd873120e64de4341866c8e0f3f7450f46a1838e3cca336c80d0fbe34142ce447da14205c202cc2af00b110c60d0819a855f445c0a68597073202849938731055d02862cb847d191a10c40d0842301410bde055859c85370a6c30f829b0152268c62384ce85371a3405482f705360ff65ac827916490bde172829b8b360a6c63840a19f460d840508f9885cb2e6c1428b1083872c8c31f41c18386012498b40a980b2070405492d6806300c441340a985ca01640e0828d218a0e2405483fd24220bda1fec20d0b3612ec30f8ca3196d0b961fe866d00b20704146859b0b2a484429282e482a70554370815287fb01641fe81c08cdb016439580a90d4201640e0866d051a43141a0869b08710bde1c4828d218a0d041068c5f05ee19cc45285d88d4301640e0828d0cda083499f86408cdb02a402c872b0c371a6c35085850b42203c7d0861a8cbf2594986896e88874c1c38443b58e0e009a15bc619075e1e720f3c2b703fe079a0e0c3b5038202a402c8595071a1c94137864f196a299c33643b5838202a402c8443076915261c39370888716548378006876b1d8c65a897f0cda3f7c3ad8443071a433463b83b488873a5449c844500d510e64ce923f12d907060e08919015201642cd85950e5618c469386e10c5633c49958317106e14943408549088507063e984390382149439d443980b21cac054869b087241543af873d0b4220347ce865e8f3b3b9474e81eb1d5510e63e981c10e76165402c838d01520eb4013878919ea10e430f914708e9070605480590fa60e342ca83af0f3a0b840e0843b088a13c430c822d08ea187a3e9c0a912fd1e763218095161d1cee3218095004d1c2668d8a770e75197e4d8898b20d225b230dc9930f8626ea221c505025e264471441cd8c360732054c05901524b5c2214645840607a479f45c99b4639e40b28e3e835706ac46b42af8e460abc392444380b202a422193008b3b161496a444388860164069838b0b2e05f483e80a904de41bc39186dd0c960abc1c5817d0b920ed22abc6e71f0d14462cd932b026e2402221c05901521d7c322426f982609ba18bc5950e2a1482136c28d04d9076e384866b257d02a602c81db051a02a402c81db051a110c2ca8d270712083418b444380b2076c14680a9051a0e24825820d196e0ff61a2904a862f40dc1e481a885ef0e2438a86dd199d0b96825828d041a0c042ce851105fa4cac94888ba83b7016418b81db01a641f485c817d0b2e0e2c3be865f196e0ec20edc31700b20ff41c383b1256a1d7c172859b09763f7c24981db0b2a1cac69386e10aae0eb448c82f7060618ac29084430d291c1e8bf90968aaf341c38385a51fce1c7a1fec0590ebe0b9418b849303b61cac31883ad1a0e0ff2221c5571a110eb6220843f004d0c5e17281db00b21f4c0e0c3ad075e1e742ca86e11a4e0c5c7eb8e5b0c5600440ab869524b2170c21f81c0862f1b842ca82e1062e055c221479d875e18c43ce47d385ca166c25d8fdf13cd1eb637088d8838307046b14443888645fc278479d888210fc587432f9496363455c42e583b6102402c832f01a6165c1c5905503364c9c65d9307075e0b842818eeb1d7a3a7428d851d1db2000417290fe865f01643e9879d0f5a1d7c24f832e8fab151c884432f865e33045b547ad80b21d7c1d7832f067e37e23ceccbf075e36cc3d685951a4e176463686dd0f3a498430c47ad9cb61eb23e9ceeb00b2076c65f83af1b663af42048503065a1cac292842f088a3b648e990ff2302494c74e469da2621a723e7c6751f8e4a1411b47cb8b2a349a3d6c61925161e7674e91791d791e266ad8eab03d23a720edc59b097a02540ed8cba8efb0e2c9938777868a0ec239dcd1b1c12067a38fd30d13d11c1e55b85db149913ce43389bc83b701642cd83af075a12f43b68ebd0e0e034c85c8597118a02346ad81db0a6613cc0b58e228e0f166c02c84bd0eda1d7c38f46f58b4a4c74077469d8e0e))) (q (q (ReplayFast.packedGroup 6 0x144412380a304f215842ed80f1015602c43af823c848f14440548b4113f215842d2880d101e20443c987a51f421da439f868b0716165c6228d230156066c993813711ba2ce41fd91730d5e0e04196834f069a1bec3788ad90d52091c176865d0cb2184c2de863a8d1715842ed8a5e8a2314444dd857fa68a4bc2288c0a91309110e4dd92f1130910ce1978dd8875b43540c1432f814626fa11ed309153908ee4068683047900060198001047610cc1fe8a690716165c3af819b014231140a6818320620cbc14980fb0cfa0242197c033000210cc11d851114d10006000803307fa10cc11d8a690716165c0cd875f017e05f42cd83ac847710cc1fe803304760a4c33e832f08860e2c2cb875f017e066c07d81a10122012c0c14443852616944078fa107c72a9c9788a5e865f0ff401982930cfa10cc000859b139a05f41c585970ebe02fc0cd80fb034202441f1832e847700cc11d84430a2302843be4443806608ec219800107fa0e342928aa7076216944078fa10ac24bc454f8a5f261a1abc53786fb0306195c62b423d8fbe167211dc23d086600041fe80330b3616541c6823b02fa1d7c05f819b075b1494197c57f0a3a441c82685d884770e342d283b714ae18c41d68789047508f6219800107fa158401993270f961694406880f256a1f7c7d0832f0d061674055876d047910ce22185610b0e168c4078fa107fa00cc3aa829308661444978923f161110ce1fe80330eaa0a4c22185610b0e168c4078fa100021f2c370906f0f5a0ebc345830f0cfa149421987f51d7a3b9c19a88148feb03f421f8d628eab110c3aa870c8f1311143c4470d8ac21c323aac4430f961a0c2b085870b4620343ef800116d6167405580ff08820412221c3fd0066110c14985870ac2168c4068f9d20d21fd459944438ac20e140c7800100661fe43aa8eab0482110a3aac7f90ac2161c2d181890c621d523fcc561070a063c3fc87cb047b02ac7558107047a42b474e47f98ac20e140c780ab0ed91fd64078fa125e22fb23b6c44101fd1d561d688008dd320dc5c4453f97da4bc45994511a47e2d4a221c0ab0a7e3aaa197ca6d0f862a72000c7f50b360004622853284871db422940018b4a20343ef80330b360e342ca87630c8600040a98443096e1d7c21b819b056e02ac05f851d034231643aa86830b3a2b9a000c6430066090c38a832f075e00043fc86e91d790cbe12186430b4a0ff401987f90a2218c411dc561056e3a747558a57065e08ec11e818e865f20347ce832e900320347ce8a5720d22bda288c7150c8616944078fa10ac21eb43458511056e3a747558a57047608f48cc45118b2a158448c851113991eb61c683410f5a49643ffc62b19e11fe62cd84b6848700cc2cd87cb0c621fe425b85611dd23a741228243031e27323fcc59b00661f2c31886430b4a20347ce832f096e0ada29fc23d0a7d1fde6a98e1f02ca392a345c5610d151fd62cd84b71ddd14461c285108fb7028c4f9476d8ca60daa386d23f16a118063958bf287fb00cc137c5950e560e3439186d9054a153482b8627056609bc89885c30ca21c34365836b058e4c12076c60101d90f462b0937880c7018c1e842e587fa0364172459d892e167239bc76d193d1a3628d87368c3f1a3430f475b870e42ea164c391059116de0fe85b68e7b02a42bb4707a09608341c4828d242232da2dcc37f13a50f4630e8bd085370cb486f415986fa0dfc534405986f6240a019c059006605620c6c5630e0d055e2c28a9117c60cf41bf856307a100ce14d8bd905360634019837f16c628bc83480b723323e740ab87b7024e336c5c14033853600cc548429b80b2063401984970b721cf42c3856105360dc45b685a110321f043f68af885370dfc2c3829a8e7b125c5328a9d06fa0dc419e83a11f821ee454a8fa1138e4c340938a6c87a30dc464242afa47e2e9a14dc561094100f61b784a080670f4401982af00b2063439e8b5f17b6269c1be856304fe00f4514829b16fd1cf6054849f0b0a26b463a875b09410abe0198bd907a200cc0be818d0b3616143ad873d01420abc58d852517be128239ec5850e7a1d6e1a5837d06f62d945a5849502a62d8239ecc430b0a28c4383c37109410f463ad80338b72016424b84a5031a0f440548989136600cc4c1460d87f62fb45c4860d17c90f462dc859b07a21cc438345b99fba0f4602c83cf892e28da15cd23f07f509ee05b9198831b01645da84971775055e2b0855f17b9048e1e883cf0b7101660ab80590b0e048c0c682b90b4620347ce88cd06fe1fd42cd8df516a506360ab8059024609ec1bf818d0ac6310c5ef87f106da049c5c2427b8ac206360ab805906fe161c2d188190f8245f405b81230fda1fd457c4123831a09ec0ab805906fe1fc42d2836f06da20345858b4514063e74466931702462d2a13dc157031a133c13d8af4831b1cf40ab80590b0e15842d1880d1f3a23342ca8b511a4e1b841c9837f0b0e15842d188190f82336c4068f9d031a04dc5a3869f24b218ac34a9131141219448f2473d82ae01642c385610b4620643e087ed04962ad402c81570ac245f405b837f0b0e168c40c87c119b620347ce88cd146e4c5c5d381231711016602c8a9100b21cf453447d38fea2982019c37d00651cf60ab80590e7a1e762c28a9a8e7b15842d188190f82) (ReplayFast.packedGroup 6 0xc1c0a88d0918b21a542e08cf5090a01142f1452b8a5611b22a3c94b00322542295c9cd0ac20064504446d88da1384137446d901a3e744e58a0520d228d2231c37b16ad110e3d28b56884f160c1be84a0880b2eac91f8aa287a30f445f443fda0f214b204dc141013501ee03d89fa8743050436a850a87132a0c4418b9686bb0e2c7cc81830a8e2314815819a854b10145924177945a147a0abc497177100f6044810280330e14482400182ee006400080a9054a187c26785a510321f0401e8ddb06de2cb201ec999050a2c72000c001005200f47ee801902ee0a941ae8a910b0e055a1aec37b06fe29ca152c03d1fba023c375415782ae06345ed40f381020a0c0794177811e00645da413b8b0a1282077c0590741026e040832902e5023e000808f003200a40548b2d17b216145178c45013617745ee408f80322a4400c80ef0152023c01e40ef8002006401e81311522023e2c3809b165a0ddc24a8c4517b900f65178019803200f430f401980323f741ae40198b36000400c803d0152023c25d8597072a36ec6e6819b264e02ac077836f0fe20dec0bb40ef8b4a203428e87df20920a944f940e3819e0964985408f807a00642b080010472140c993813b06ba13141c483fb01c6397405589a301462eec2c283d1101a203c40987df0fb21d84247846301de191c04740e38ac204dc4d180a3177616141e8880f102620443ec87610ed21cfc2318f9b0cae3ab448586a5065a2b6437686f10da61b440714389898a02a4592435d807a02a400c80010472140c6dd80ab06ba19f42cd84bb1dce313c32d866101462fb437a808f8106023a1aec0a90b2e0e540cd89850b4a1474599880d209216143ef87828277166c00c803d097602a41ae80ab0276373411d80a312b20e244ab423b8ac2253c4f789f304760e9a1c4c5a5047708ec067413b8cfa04ec0c789fa86bb36ec00c413b8b4a203c7d092f100f6257a047c44b0b0a169440687df08da123c37a8615084e4d4a03dc0a317aa374201ec0190b2e1e6400040198276006401e807b011d09ee52f8661154d023e25280a914be14ac542407b807a006409d80a9094a297c051808f154e01ec4e6403d803204ec4b64019827602a401e83890ac2161c25285a310321f0440687df04f61f2c341835d166600645dd4389807a04ec05485610b0e12942d1880d0fbe09ec3e592170d060d74599880517d90d76057859c807b04ec30f8561027602a41ae8587130a00f44d1435d8b0e15842d180a9101e3e8413d9217088508f61c790ba807b0dfc01e417792aa028c4f6413b8afe0e2440c87c10bb60ff42bf835d047a00047ee83970b2a183426782730b361cc48af87230db204ec0bb820d0791183624b8a9a82ef05dc9aa8a9d092e05dc1bd833d18c20dbc3e9417794b229ec0bb8a748bb715fc11e8a848b7b049408f85a781820314015457f8ac2161c2d0835d07fa161c4068f9d20d60fea118c38f02f6083411843fd86ba3f741fe4511841a0a3c8a9822f25b23f2a1fec23d0dd50d761ae89cd0b0e09bc2c3827a86bb0d744e643898f3a09ba1aec001071e08f42cd858720de1b843e587310d221a4c137880d06ba3e741538193143e169c09b869f04ae09741b5854d1af10d7640c87c1143e0dfc66d8a0e869f16144e3432b868e0cac76342b986923b1c145c33f09d108f611e807b000208f414581311536297c0bb8aa6851708f4145856105710a2e1a7858700020a441c4823d07620c741cd80d9256a0bb41878c4500f6158433e86810b42203c40887ef0e7e2e4c5fa86b306ba3a4475986f105163bea1a7c001047a0d3c2c3827b1aa104c6148820d0e0e04c21a7c2910df24ad41768c450d020d3c6a8880f1f424bc458c434f8df219f416f925b26d90bb614892b5041a04c213dc80d1f3a41ac50b423d847a00041488623047a158413d923f142d0a96341859c84f7485c523426f8ac21682123c341209508f60008247052208f4406880f1f3a3e84978930d137e27ac2c3906b256a27b2123c23d101e3e849868707141d08f62b085a11aa21e720c7ca3702ee27e2098c22f1722060a019c27521b90006000803316c501ee2be82a4806701ec2b1855d000208f4019409b847a15f45f1407b8066000403d80a9031e187c2cd84bb048e165c1c5817d04de28bc7ee8d23188a2cbc33e8c83264e3734773818301362e8c1108131211e456c1968e8284df00cc000807b0152063c30f859b0976091c2cb838b02fa1be433e8a2f1a46311464193271b9a3b9c0c1809b0262423c8ad8e891d7a08841968b1c848f034c5478cd312d1063e03d8001070a187c0c785db016e269a03dc00116c60004019807b0aba158c11ec2a517c501ee019800100f608f4123859707160e6c5f18ff501e1091e000803304de2a4a11ecbd9152216142d0880f1f424c345c180a1145d01ee1c2818900f609ec5ed8595242e0acc11e407b870a09ec6a8923f1e1a203c5cf81371f421b8403d423d951e2f5c5cf855f247d01ee41b930d16fd0006000861f0002125c5b583fd000200cc24b856100f62fb451b823d1536149499380a10c1908f63178d51247e04dc4078ba71f421b8498686e881e3360c391400187fa03c411e800101462dcc047c561011d000611e80f100020ff42bf898c847b03c400080a9162103c601983fd0002)) (q (ReplayFast.packedGroup 6 0x1c0437f8c590cba1a9435386cf1112208414d8a1701360cb431d86ee853709b41a091ea836b01140da82f9150a158425285830b3e20347ce8fd9177506d62b082f9094a160c2cf880d1f3a00042cd81b505be1cac1c680d909760a6c1948d2112a64c642fe867b0c9a192c1b58721207a326471f82fb02ce3d72194c72b071a036425d829b1a4239e44a9931902ba17f433d864d0c960dac185872085f300042bb42df836a15840008577094a160c2cf880f1f420f8c2b084a50b06167c4078fa1101a3e747ec853e853710cc6ec8fd90fb506d62d180d90ac21cf425285830b3e20347ce89cd166202bc51b4045800206d402282f9143d09be2b085830b42203c7d089ef25e22882067c80f1f422c949788bc6808b06d4022800104de033c000859b18ce00044ae859902fa0e349c18dbb222e231405f829b1eb222cc63582b599a20d7214dcdbb017e19f488b93830b3205f4153834112c64ad40a88c6b19a203ec0ce82b50b86194c04884fb1fe109be0da804500020a6c16f859b04dd0b7e16f85610b0616844078fa113f20ca4978849714710ca64028a46853706d4022829b0e5641e4152429b8002166c63384e107a2203c7d089f525e229020dac5a3008a158400081b5136e255c2c185a1101a203c3f78fa1129e4bc44af872b05361664159812f0a0a256c63d8db918f2130c1e684dc8537158400089b70b061684407894f1f424bc44af872b129604fc91f93051cb2255418183c3243625348a28938836b01140da8a1f0ac20004067829b147d033e2cc8399118a445c6dd817d019e4c146688920836b287c0008329147e0eb4504829126d60d1451f85830ac2168439583ad14120a449b5880d1f3a27342cd8b31015620f43488693036a14b21d6c56100322732194c001147e0bb62b0829b8b061684118c80f02af3e84523930d141d051688b8dbb1eb205140c14045808a08c417685610002055c4cb923f12ce05f41cc8599222e23140e1cc530a3e320a0bbc2270ba9055e0ab8599073215840008177051e20e41a38bc10b061684406881117321e943b4873f0282070c55d838105360eb423e41c3865205cc03e82e082ef055c1cc817d0002070c10680c702ee39720e1c00102ae16641cc8839178215842c185a110221cfc3b4880d0f4a0d1c5cc814103862aec1c088cf05360eb65ab81190d4a30720e1c32902e605c403e81190385055e2b0800102ba055c1a383b3028248fc1d643b394e22b4c09f833f1c990eb65288329068e3932176c0010b36319c17642f98b36319a176c38d05da10140be82f9041a0a341c4ccb720950d6e244912285f3000417684050ac226dc2c185a110221cfc3b4880d0f4a26740a0835b224625fc367832905e60be40b9435b907216641c6835b075e25fc88b8c5505c10d6e41c835a86bb326462c435b86ba25fa0e1c35b19ea070a1aec599071a0d7446283b486bb33d48a391a90c7d0be60f886ee85db0e342b0800105260d742c185a110221da4176817d0b324e0c41c91170762231409b831d0dee05cc684807d05f2009c4f342f98b3233d43cb936485db0d74149800102ba0bb4985904b0ac2160c2d088110ed2166c17c8141247e18341c442f98ac2160c2d0880d1f3a0be453c42ed800205742b0835d0b061684408876905260e341768a7902820eb473583b3063a05cc7fd8a5703d2399a1d6c35d0ac2160c2d082ed14f20504000815d10221da4149859b0c1a0e2452b832902e639a473682031e8639ba1c4c31d02e6295c7278e4b040612dc21f8e5086bb000451f426f8e560ff2118c045000208c450f856104de2e6491f8a8484df445c6228f590759055e2b08157071108c6022823104de04c41ae859c880b158421c435d851a0d149b5426f84de0d74146930b09090d76146930b270611b2137c001136e4e0c270813104de20347ce8a1520d6272a118c0010a56000402282310ac2166c1ae84850a8e16642bf435d85260e343bb42ed8ac2006438642318ac228fc1ae8404808b0114118824713461ec414792108463011411882df824e0a9600091fc846308c450f426d92c6083c1c982a702fa34240dc81b7034a054462c86e51cb908c602282a707260d0411882a502f6482c80d836b041e176c136896c854b011421e895c84db158400c898a84630114000843d136d01162b08001008a0a9413682df0b0616844068f9d13463f7411885110156031c598875885bf00044db8b791fba2f0c28882df177909b6176826d136e02ac2c185a1101a203c7ce8fa1166212fc262859d988a186a25fc6050cbd0a960228001097e28744ab85610b0616844068f9d054a02ac0638b3113850a9610c82a4897f01140008a3f097e4e0c2ce44bf851a4c2c236c5610b0616844068f9d051a273417ccb31015612fa022c0010a560be4022846d066e2dea2edc151222d11b618e8393000211b4905859c88db0cdc2b08a09003229ba022c001008a11b217cc0010a560be22d1c0010a57166c28342f9800214ac02282f912ae16762cc859b090a15fe159852c890b264c1bc895e85f314ac2b085830b4220343ef880f1f4220443b48a1f0b320e4c2f882930e5636ec88b83b1015604dc181830702e6316403e869d0d0633d42ce80270e3e2b42022c9b7143a16640be83930be20a4c3958dbb222e0ec405f82f90606) (q (ReplayFast.packedGroup 6 0x26e04d8b470276026c4c5413b813611f41cd807b099e127c5b5409b8276026c7ee8a0e84ff1b54695413b813609fc4ca83710ac60df409d898e84ff026c13f83a710321f0481783a2874f026c13f837d0746158c6b583a70aed0e8e1d18b8a874f0e9c5c583db15b62e1c2928b7c891f158c508409b813605f41cc859902ae445c6dd8c8312c60274629848da20e15e4000447d815205f424643c78b0a28da1d1c49f099d026e1d183c708fa02a42bb858306fa063405485770b06049c34d809b046111f623e837d092e09dc2478982892f158c1ed8127135e123e2c2818c88fb31d41be89b30b0a1284093869a878f25741d1c3a304fe0df42cd848f0a2a160c1e3827f0b06133c118849f0abe11f2247cfdf00010e8e13f837d02fa0e8c054848c87473cc42cd83a30f7e1f7424785150b0617dc0c68a38891f05f40008597073236ec641809d14ce47441d38a3907ea28ca246c3990b320a6e14d911689133cc48e8906288fb2f9c0938a388603010c07f42b582fa1bdc15a836a85730dfc46542238d621bb442088430fca3e8441441f98e06088a00ac0151fbe290a0f0d1310b823f520ded1632111007e00f8d711e4207c478841bb81f636ea00fc01f03ca07f46be401f9e7a078c6d3401599e60ae414982910cfa27dc00a8b03003e486407b80fd037a06ec479914b13ee19f46ee8e891e3611745f041bda432396c63687cb229602ea0ddc1bb037a07ec0f08f3a837b3c7c0f78f0e83773d7c78c81e51e65007e15c8293003e4aac00a8cf30cfa27dc14892550c4a33c49558cf313ee19f48a58f191ade05a4730401f802a33cc15c829313ee19f41488b03003e06f40dd85c1002207640f6c47d03da07bc1028d7a83db3cec0f68da4803f007c18081f903f63692180cd8b03fa3d7a00fcf191e3e08146b7401599e60ae414989f70cfa452c00a92ab1d19005667982b905260a441d7914b160627dc33e8015243203dc07e80bb20de0d1200acca9071a005400f8065037a06ec2e085c300261a5410b83010e41007e8d282fd0e42194485f401599523fec00f8ffd037a06ec2e285c3002600548b3448580de40b414442b999e61cc415c447d9ebe362c0f88f3288db004c0088c5c88d7004c5574463811602240154177903a05dc34c4457821a1bf2221d30718da040221fd27f01210eb62a68553075a2392183cf75060d10f6392855a85af0d0415382d70c7e44a431088d8887338e471a86e71c6d10ce19f8ec088631c5426581a8884f3a3c8448e8a880b0d343a34139827211ac334866f0d6e06a413043fd8af21b0409483e71cbd075e2bc871303ae1afc34981f283270e5c35f8192827330cc23581390d7a1a4c13043e38b3219a433783cd03e6448c0d487051d0d0f66947845687a311d423b83e708a200aa131c2630cd219bc3cd821d0d720f62131c5790e2630cc0eb86bf0d26098a0c9c6b9077606a48198b1f03a6064a1e7ce8703510eee2bc83bb163e06921e6c6690cde06921dfc33d18010ed625891b90a410ece1b5825d06350eb61dd8722838315f497a81c0873f0d9415588a087130e4c81992590ffe1c9a1aec56f0e5e16ca1a9c4c309bd0a06140833b073d0d462cb843086530694393430b854e0b6a183d27f04690bee80790e7232108f61a4823d068d0bce0bd86a285db1b540a085831f2e08c43db85371f590ad615a821685cb06d429b923e85471edc151844285bf1b547d742b399ba1c641ae8452854b445c6dd814b191a108a022c5a3008909f61c9872715660c6a137c49f04f901160228a2e84770c1c88b4231867a322a0e1c5750d820b620dac3830daa218a067c4e306ca1e1a051c32505e5026e13f89ba80f70b9462340458b4601ec02289f9079e133c14089e680f70004022807b0aee026c2b085830b4220343d280a302fa033c5048f070f620a842318a16819f160c50483cf02fa15842d088190f82283c1df8a17041a0e6481b87a0814715dc2b085830b4220347ce92031399026e2b085830b4220643e087ed13cd01ee0228001148e0e6c2cd87310aee15842c185a1101a3e7490189cd02fa0e6483991230c4e01ec504820d09c60bb203dc56106e2109a022c0450146026c03d8fdd094a033c2d240a3800201ec02280d90aee026c0da84a50b3636ec055826f09763734051823a80f700042cd8507036a1664000859b0afe026c022867d00f5063e60986950c56236203dc18f00f5055e2cc839919dd026e2b08045094a036439e85830b3e203404d81570b3606d43ef84bb1fba16641cc817d094a0364000859b222e23146528ca10a5a15d411881c30e6908c66dd80ab222e08c450d429b81d2320a118c0d90e7a160c2cc839902fa1584225848f23f61a0c2608c590ab60c2c392836a82af026c022859b094a036435640e9841e35b4629409b836a026c2cc82b30549026e000859b0a0e06d40be809b008a0364146820d0e7a0e641c48561094a160c118859e813700042cd8507008a06d42b080d90e7a160c51b844b01360d2c1a9834d06a247ec2618a090ac2036439e84a50b06167c40687a50fbe203c1cc817d26ea055c51d868316ae316450b86df0db60a9c14d86c311c502c61a091f88137158406c873d094a160c2cf88110e7e1da44078fa1101a1f7c50493750162291c44c81570d061a14343848d01d2) (ReplayFast.packedGroup 6 0xac411e82cf04b63a5475281df0081032e891825f0d26138a064c0450b3605142cc87310002140c0be82b1003236ec0648347047a085412f81d70cde07ca064d117019603241ca817d0a3e3f7c0c98f5902be0aa40c741938af20a9c0c982d8831f22f4112418586ca0aac0d48268828b445c0008503056200641ca817d028a36ec06480cb049e06120a2c2b1003236ec0638144830b22cc3ad8f58828b0ac400c8dbb01963f7c0ca80010a060e540be859b07624ad481586f718aa057c8558185031e0abc0a286a30d860b3c5b4891b043e009c4e8418f8ae61b040748fbc830b0ad400040cf8b32348a000c2b100324e0c17c85770e7a00041588019030a0a6c0c780cf0a4a1cdc77780c90a4a067c0d68437012a190c1578667056e2baa0d6c4c902fa15cc49a844f0359033e05580cf058a2574161808e858b198c4ae429b80020a6c0c742c381e627e214dc2b10032166c25e829b222d0abe1328d1d1989023e2d2880f1f4227a404789d0853703241ca817d0342147462c825f04b20dac1d882c505861a220c7c75f000106160b7800081e30f7483884751ffe113c2e0867880f70a3c106933e809f01dc0274001856200642bb859b00021cc42cb839501e10006158801904c6000200cc29b00f603b4021804505ca00642b182ed070e0d0415792e9030a1b040938a46830b063c2ae818523a10bb617280190ac60ad49b4812704fe2862172c2b5024e2732165ce591c9a0ebc725418f871a15e439583ad0e22063c1e68720858f2ec424d8bba856b140c8fe42af82320e142c18503003204fc29b879110c60c74367925923fe40ca14dc29b0ba2011214dc07b053603b40008fdf056a0e1416380b70ac63c3409b8483055d0b1e2b18f52856b00042ca8017148d0a6e021800104973f7c4e6418d8212206c082407b81da0ad403d824b05360e142c3818d148d0a6e0768bc70ac60a6a125c2b501da01ec1638a37049602dc51785611d4d092e51b9069016e3e7475387b70abe092c51d842b13f10b1e03d8a1e85370e1414d42b5808601ec4e642a5951a126c54d429ba33202dc5dd4277950a09dc52f41b5921e2efa0a4c149036909fe09f82e484f30c541884043808603b210bc599073236ec25881b787460f84626844683630a4c3be419d896214c20a2c599073215cc0748cdc8277324462c409b80f6283a021c07b0086283a03dcfdf0089013e2408fb318b1010e1cc809b00f6013c021813b05264ad41d8911707321664462815f022a40ac18e8f59028a17c4395817d0b3601148fe85730ab603a47c2924908ce195c35284eb18b21b3c37688431f42427a09dc04f0086166c09d8731008a055e7e386c10a59010e6dd80bf0b320e640be8001089a055c1a88017052606dc631822f0ce60d941d48c59251e010c533812908ce13ac16d40438b361b1416d8043021205de2588532809f36ec05f91170b320e640be804f008a05dc00b81b1054e0d043ad92b502a23f440ce8389042e06ec18685c3206a3fc20d8cdbb017e0e642cc88c5222e3d6415a800b117a2b120bbc04f143e3f746dd80bf0732166446281b0809f36ec05f83990b3205f4000835102ee09e42b98a67099204a41f38fd10a020b2c163804f00ea0ec213cc0010b32005c0cf80a11b7602ac52389f9142e28ec4f3820b06ee0e0413a81c7203a45ca0bbc0a1143d055e2cd800102ee0a92074c55501d104361d08a16811f0ddc8b98a3a80f701ec2cc839902fa023c054829a81d315cc27f8500811f03a42cc839902fa2cfc6dd911702ae320c3ad809d18a6023c533810d12b9063e0c786510eb5043652389f904f227e41bb820b142e043451d40e98b320e640be8dbb019e445c462815720fa1d6c0af407b8b320e640be859b1b76445c4628157190641f4074809d00f62cdc6b6848d02bd04ee1cc817d06b641ca074c0a901d104361c086f3065a125462091730a861b3c427885b0f6631643c982e91851033e7ef808e813701142cc80cf01360e6c0be859b141e3f748f383590af6445c398813b021a41cc8918627251e401c34a413b8736166c398813a841f0c9c13f41ad87ce0f94243413b87361b5a067c0cf01db01147ef8a08819f026c02280cf02763f7c19e80ed0cea3f1c0cb86a50e12133c1d2849314761ee423a855f0fde0f2c954823081db0cf42bc8fdf0b320e640be873b099e0e9424987bb0ed206b41538d6d07b2445c66681370296156c0b884d3023211dc1fe86c101da0b6a0d6ca1705da28fa09dcfdf0736033c0bb873b17ee15e41cc837d02fa0cf4267888509261edc3dc87bb0f7e1e3c3b487dd027628ec48785410a8616144f9836f04161eac150836b222e333409b8171023206b423b413b8b320e640be81971876299c10785250cd21144094868d043a04ea067c3db1fbe0e6c2cd873120e6448c313839902fa033c1be873b074e06342c18a3e87b70e6c2cd82a58e621132107c57907b506c615281b10b320e6446291171eb222f46dd812720f60ad467641779f8e1b0410786bf17ee16641cc819f07520d1c0bb8c58841f19d47ee87cf222e06ec22b847482ef19d47e3817d103a05dc0db8c390d3a083c314813a87b71b040cb84c905ea3fe21d3ca410b0612241ac8a46874712c42eb8422833f0e6468d87cb0dc20554372413b833e068429084d10845))))) (q (q (q (ReplayFast.packedGroup 6 0x6402280350152166c00087b1048e32d40ab8730806b0e5c67d828f008248443514001856200642cd8035007e1cc4013839719f601140008cb50d46010439e80a902ba396409f832a80830834147808d00f608cc1e48071005500fe01382b10e0e006201ac02705620064022859b085607ca013c045004e00d401f82b1003201043218ef7052232d47ef89e700ba359c07e818f12623b1c74a834700d60a9c809405d996a08140f881fd1d8e3a9474a8253033d01060208027006a3f7c75b86431dee279c0f581f71d4a3d4474a40418562006401f8027006a000496480ff0156359c75b885320de017201ac041004e00fc2588eef081203641588019047200d407b8445085e37647038ef70fce3b8a01ac027008200fc2588eef0812115415880191ace022426a907907ba149476b803507aa1f1484c80c1018a095412c80f11d4a3c0c21a8ee28113009c01f82b1003201048fe829120de47f46b3834710fe0222020c0271d6e00fc258840908aa0104222842f08763bdc7718ed70c221ce44988e948113396428e85171e1501061588019007e12c408380ab004e359c046808925923adc2048cb50002166c02e906f0a5a13542b983dd099a048476b8e2d0a0201040b58ec680bb0d1c1958ec703fe2bbc753919907062b4a01ec4b10079009e01f8001056200642cd802700ba0e3c15393490e62065c3608c3b04c619a41e684310d76412407a855103a61a7c1e181bf05b6436403b86330102190a02ec0270562006401f80010b360174398826302ba30c4298808d0962038406283fd005503860468463018312c4080405d804e0ac400c803f011a00042cd829100ba057461880890a61023610980c123ad0226258846302110206258907080e303141cf405d804e13242b9803f056200642cd82630e620a44862805d0a4a1b0c1f286431ff204a409082cd0c12195c072893508a2119c01580c50209017602a80710d760172013c59b0a5a166c299803f0102009c1ef80890bea11d2044c027007e3f7c158801904c6166c3988291256a015404085c30b8a0e5c04485d9199e023412d80e11262425c4f340e18a320752044c027007e0ac400c82630b361cc41488081072e042404580890d2e03840608cd1116503862cd873105220412040c59b02ed009e15880190b36098c3988055007e0a4495a8fdf0b2a0e5c48d80710bb21d8c2588081004e279a046c1071fb609aa040c26504ba3f8c0834027a12e4a840134071872e1c5436c819480ab1a4c36e85d8807f01c401f819307ba3b5c09384550102015414f82b100320e5c0009371011901561588019072e0152064ce59011f050409f8a7880ab0ac400c92c91d6e15dc09384d500020a1c047808d00aa24ec90d83031ace3a940f489e680ab0ac400c92c91d6e064c20480011d8e03847038f4b05ce37cc0ad8d671bb239640ff805501ce0f12046c57702ba06a472c407181920a7c2cd80c90e6200fc0cb86690cae30ec36082b100320e5c00080e500e20f346b686bb0862084c07a81d30d3e3f0c13540718b360324398803f187605d42bb86c1032e160c1588019072e049c000834703860e7c0c280ab00e244a40469005037e358c0b385a5101a3e740eb8b3109e60a1c1188a50819305d42bb803f024e000415880190b364da407483af0552062c16b89e703ce03244688c090a6207242208cca83cf056c0e88069161d062e139815d031606a419f82ca835304fc4e640e9800205d495a815d05620064862803f26d215dc093818b139a04fc72580e9059a391c0fb81f503be39446a487c71c9103a6000803f024e05d49b492b50b3614c41ee82b1003243141cb857301d2110493e847308ea1b0c87240e98aee062c0ae87f701d206a491889cd027e35240fa8e468353273409f8d4904063942074c5770316166c29883dd0ae600448028295042a06a43cb8f430fd21f5423883ab22d603a20d4c59b004e44d48a1862b0b820eac33c855108f105d61588019007e049c2cd82630e6205d41d785250c8602542cd84bd0e6e3af47728d5b040a279a0bac03f0a4a190c04a859b097a1cdc7728d5b1d56080c922408f878624ea040c525032501760d485d8807f115400082b1003208e41cb8081011e47f40c9883f0b2a1024560825104ae1a443918e071d4a0a6402e85e107be3b5c2818cb50a3214747718e59217a18743e887d71fd61e2c55f909b039e3a5401f82e318b6423c71d408f85620064040839723fa20fc2ca906f0d261c8c1db91fd0a06000428c851d1dc639640c984091d6e0d1c76380e11c0e40146628df31d4a079c33b408182ea0a7c39583af1fbe166c162808f12ba020419f8ebd0cfe35520bacfdf056200642cd81fb063a07cc2cd82c50b4a023c408876912ba307c0408175026e04641008eab0cfe1fda100c28313f107ee15880190b36431439881f384c614b20c5c5831a0e059c2d0880d1f3a075c52b813f0b0e4d0c56b80af0315038607081ff0402359c2228ef681c3059c4bb8eef01c230520ebc97520d625820d6c671102e38cc338419f849a316a0cac68f199d064e2cd84bd0e6e3bba0c7c1fb040a3a544988d66828b2bec322915d1e9902360a2808c82cf3bac4bf4145a2fe3eaa065c1670c6d03261539013062100061588019019236ec0008503072a05f406590728083) (ReplayFast.packedGroup 6 0x24f2071c001095903860008bea81ab00045f040c780022fc2054ca0f0002061c5c7409b869213a426c8e20811b359c0b28e2c811314c403cc59100f216ca012c20d004a3f2a027c0bf009e0e640a5815108c606da040c397252501ee0008b0280ef388415d84f51d8501ce0008a4280e301cc7d9406b9476083c50b4059800205b201ec03d201101460008b3c808b00045fc404380022a9201ecf49024100d60008bac806700044dc401980022dc200bcbc50003000404d8019002e00d401e8fdd01aa010c019836d0fe228fc0a980588087006400b8035007a0354199836d008a3f7403580510926010c02c8a17054603ba021c0c700863972028cfdd00d6140c022859b0fe205fc02c404387ae0f8c0a58156807b005c00c805101aa00f44ae89f90152198c267403d92ba0db433187f1099e0df41bd82731412285c1068d1f073205f481b85ee806b00647ee803514763f7419b811b0d660f1c07640359fba01c200bc043002e03544e6836d0c7a0dfc3f88033946e126c51f8525144d005e0708019008a010c19b801723ce234c61d8119023e02241b680f301c600cc01a84cf00f602342de8103005500d61528525154500ce158801901c2010c02291e70112038c0e080f306da047c08c8c3b11a60cdc00b85030b0600d41cb808d0b7a00ac0818493054a0f740408463007a154413983a504620d2448d87b70a6e111c3f283a109fa01dc68a8033149d040e02287f10b4a0dec1fd881102c600ca01ac583008a0cdc00b807b099e0e9411882a514d21edc3dc85390a6e14ec040837d0fca0e8452f83fb07260dcc150803481c70db408c8337008a3f1c1b186a509261fc407185a481e702241b680430032011407091e7023e046461d88d3066e161c1bf815b0b7249a43f8876b015604dc03e80f3011a00ac01983fa81e7006402291e709260d8c0558103002e0a5a044c017150a006407080450086005c2df91e7023230ec93480891876234c0bd8017178216542648a67089e114410e84f91d5a254c1fd87cb029e3a1c1158316811349a419b8045002e409409f82ef0eca1d9c3b4834b06aa0e147ce87e50f3e204415f8b311ad616943528537058e1424285808108fe1b3c2a88b9516aa0f3c824404380860224079834f066e272408d86b301d903ce1b6858706fe1dfc2504089802e287c021c045066e479c08c808900862a7c35980ed0a7a17cc3f987c10f464bba076c55f06da243c64280e3901e0d543cf9110808702241b682b1008a006407091e70c0e046419b85870c7a3c741bf815b0b7249a43db87b90fe212843b580ab026e3e743c984930abe01f40818bef008609cc2af853909260dfc0bc80190562005c0718b3901da41a45b740ed8b2a2d9c5d2820b06e61b840ba40e39f8e062c99286030f4e0d2457781d90f69022600b8a85066e006402280e123ce046400b82b10b7e06d4408876902e204dc93482b501c60224021c3fb0f961b842ca91e70c0e05ec021810f055a40c43cd866f08ea34441da4089802e2efc044876f121d038e00b8bc081c3006406a8fdd139a0db41bf82c50fe103560288071802e287a028cfdd0031010e1cb86e107661f2a019c3bb03a209c423d80708033065c00b859b09de1b3c67c81a8802f006400b8291261600cc00c8045002e3f7c9c1819f032d006600c8033808a3f7c0008a0e8033005c00c80e3032a011200cc2b1008a00cc021873d06f2005c02180190e7a083414682b100a2273c0bb82331542236c1174051808a04fc7ef80e11471006600c873c8087010c07680d5093e01445f640ed80a22a9a06ac05116822fb405780f3160d010e0c989ba80671cac00b8139068a4c1200cc3791375005e00c8043008a006400b85951fba28fc00c80450e564144337866908de00647ee872b141227344fc8a37070a09fc83480b7142e1dd4130879513ce1a0c019404382de011200cc01901aa010c07680451fbe123c537838502cd03560d4818f1b76445c0cb819d008a3f7c00c8a3f146e13bc0d8814d01aa1b3c5138c5903c20e8a0d4c197008a3f7c0cfc4d7139906761bc8196831f01140c78043032b06547ef8197261a21643318df6832f01147ef8a46832b01147ef895c831f063c07680191726158c4c9920714dd063e0c7819300a34c3442c87dd1aa2014454d419389ae25b20c7cb73154e26ec1c28c0517d904e61c683ad0af2414409c866f0cd24c0c3658261206e0944985418587164a62086d1db202203ae03980fe80d7010c281804501d6291c51b9117009e36ec05f911700d6035450b8a27029606140a840eb808628242c1804502de287c198836d06fa336c64287b70f7e14dc3bf87e50fba16940868a370926126c0758a26831719d423a40eb82de0e646dd9117017e052c1d180eb0cea0a5a0c2c463042d05fe0638e5d07c60f5c0a5819d02ad05de2c1890f0abe1acc8d0873281d70424040808b0aa203aa0bac2a104f9059e8cc80b71711056e2c3837f06663d5a0abc57307a104a61bf839c8243159c1a940f18ace4b82074c58d1595038e0718dba80330ac400c40e782fe1992070c58304dd03163598bf4818319845e340a9850a2572044c66d16b101ee13b8a6880e30e4c18d406b86460b7a02ed28f19b101061b78280807f1d0490640358ab23f42013c32f138a2972000c0270562)) (q (ReplayFast.packedGroup 6 0x2ac149856b09ee13d427280792042062c1a3830b0691062e8f081618516160203cc4e509ee02cc291856b01560134147829307ca040403c90850b56156c2a58451155604ec1a38581067a0cfc571413b8726069434f84aa815702cc026828f2356058405585af0316148c09d418b829a0404235828925c646ba0b0d1ab0166013414785270277121408040aba35602cc026828f027602ac0a6c46d07d904ee2918078816716a425a84b3165216b481080fd009a061c147829301660fac1f683c1208e170400881d919ae026a059d26d2042139405985ff03160b7416d82a7068d02ce0598234809b164c02680fb096612d482f819920420d8468c8391060e41b42918f58809b04ec0a6804d0b2605f41498195068e0d241648391054e012c68482db08a6180c989819d0f0e13ec8c0413b9b760a4c0c380f7018606540a6804d051e0364989813b0a46015209dd117037e0e642c9817d027605d41f5891b036e149c210828b1eb20f64858819f0ab616bc0b086171a2a136471d419f88a6172c0ec8d1509b206c20bac59302fa17142e190b108a64d44632413b87320b241f98351197a04ea0a6c04d0b26067c08080bf029a19cc1f283df07d234641a8852e829b164c0cf8101017e0a4c0a68175068d05360c39117037e04dc9898593033e040405f8b77227e01341478293036a4a3c38a81911a2a05320dfc4f708ad05360db828b0d8e053421c41b785aa0b7427a90f4829b0a2c26c852307ce0b244ef89e913ae278c4ea8589029906d65bb8187052631641d48054836338d46a08e31165638ba026c59302fa089c02687a7033e040405f80c3073222ca0d4c3471ada0d220d3c101155634520bac2c907ce05d20cfc0f7235606620cec3930651064642e8e5b0201026e097809a83170d240c5828b0a52149c09783f3078616020c5c34924da0fac1f7828b0b02148c1e140e181c2199c5a788a882f3394c6af81651c4d05de72881651c49056e3218e4d1d7e421c09e9310823b278c4f4811d1379055e116843e824739349578b0e823b0dc415c40038006490a05cc603017103b65838cc715f902ae2598b77020211ac05540e18cce038420c840b1b3103866c884131ec502d64f891c7004102ce1b4843c815715b44838d0b0aa24b9202aca1f001628fa01fca3b0d5e291a00fc5150b2a007c1a086e126920e2200fc153071a01ec19f859500e6049c063819b0d5e03542b486f301da05e40c48a17070604f40ab83af003e04c402a811700a219f437d8377007e213c42b885b0d9e1b4c3688f9d0bb21a0c070844b0b1a1ebc0c884c1098e02ac05a80b3023a45b4820411d870605e40c4826704121ecc32482e90246398c7a08f3521de432a00fc07b02a6006431881c702b6060c08e82d1059a39943078aff003d056e08b80510cfa09d4796415780f60e340a992ff2416006431881170cfa1a8201bc073024e00da0a5c59306ba062c20f84b881ab03540c38a2e811f16441b0820d04221c2c949400b81b2002c047815300862f2c022408f8016140c1cd80330296285c0ae808f064a1b540ab89cd02b6049c05483431ce632446a58aa721b61ac4738415b8daa0c942818a9f1a5605dc55341578daa0c949018f9d05e21edc1a68dda8297002c0c389cd067a480c7ce87b706ce01aa051c0a9023628ea035c3f9148d002e019819f02b606740058bf5188a291a005c33d033e067488b800b0296061c88b81370b260dc418f817d141228ec51b81a70ad61624051855b098201ac28440a3946e162418f8a09222e04dc6dd80ab0b260e644628371089201ac284850d0a6e1b3c62c86830e3212440ab82f70fc101ae3fe87c10e122142005c19f222e04dc6dd80ab07320dc419e8593063e06742818a170daa002c0358a09146e069c2b585890a1a33743fd87fd08921d0c3e087a90922214411f80a28017445c7ac800b1b7602fc1cc85930ae2479c15941a7946e28ec1fb8529144d067e0ce8073188a031a0cec39b033a054c0b88731008a448c3678d2a833b0c7c0ad818714120df419e8a470ace1abc3848fbe8337054c02241978e5a41ba019c033030e25720cac0bf1b75064e07c8dba831f41648868c7c83170e2c4ed859320b603ec1ae4177a62612d429741758722417c2c9819b264e12cc027852e82d73104202884081e30464078414d8daa088a09cc17d049e42040d3412b8b822912050c5811a9205ac70d405d84f62a42014c175025605dc1c5859703360534622875f1fba3f7c993818702f6045c33e818b0052028421180150a9e060c0848049096e01742048c8902721a047928f4f1f2236ac1e98f40831704ac0c3803282eb04ac0c38175006505fe96086fa82eb0e2c0bb932701420d14905412b871605dc2cb819b02ea060c06c814d0ebe061c85c810f025505d60bb817501b23f7c0c38641051a12ec2a78cba82eb061c7ef8fdd022e19f406c84bb02ea3b9a0bbc1870a0d05d6070849901a905c619e801682df3a840f88d6082db054c3984167803241a4070416383ea078c7588ea122aa44a470185f50bf2190c77c8ed1085a116c6b48edf0f9211fc529415b8732086a0abc4b302ad00060008ce6802b000400a4153800233ca0a8c001229504e600086e2822f00044fb410f8002045a081c001214903ce0008ff281df000425440ed8002) (q (ReplayFast.packedGroup 6 0x54c0108044807715bc0a94007828a4aac0038c1903be0372011c0a902a20b02010cc7d0df24d2403980a902623f7c18786b102a2045c33e8f25188a1a02007c0d5156a1984583400d88ba37c48f180e2801316b4883400781be3cba002cf5f1eb6117c6f040039cfa36a40b28e42800300040be8005002a0a3c1498dbb073202fc0618003000e01ea000c005051e0a4c13980170336000419c807a800300041b8839d0f6e3e740b38042800f01d40dd816d20e632f40c8871b00cd0016002800905260a3c0c382732626287c4e68a3714120344523400585260a3c01180050d0603f425a8643000e2bac3a285b113e20082003c591001a001c8e18d62800f16440068227001e2a64003839306121c9a003c5910b62001a007c349028606a41669084801b335c587822d044e0d241a381a9037219540ce40098376164c0be8293051e008c00286831b760e6403a911718b201bc30b84070012190c0708aeb19ae0b841138c5b0691002688b8c591b7602fc1cc85930a52002448d85271922013c0ba400980ea445c62c8407088d00162c88023051e0a4c06c8009000a014c006806300763bcc02680770bf63a3c55f805b0f92358400787eb01ee230407740779956246c1b081a9086500ee2499313051e0a4c10c80d9197a1c6c653808b236a3bc422d81911b9e00ec94d87c90eae029c04c8e0101ee335c03b8b0e80c73b447668cbd0e35014e20480531da206f4766405388121064205800f197a014c8448d5c80a742248dd8eda801f3bcc6b092131dbd00360048023001e0034768400f8526061c147849326262bac4ec8023197a1c6c043400d80122bac00280d91de600342228d60801b013410c80631d1e08b42fd8ef9225217ac4a48ea0800b00242498023051e086406c863500a6105c2f38079000a358404b8aeb0a52111c48c8ea100ae25243bd845502ae3a3a002c41701b2003c6e98005001a3fda04bccab082e124c14780d91ac205bc02d82051d1e3b0411382fd088501e620b807915d6124c31a828f197a4c4c04591b50e3a0352045c19100460a4c23a9095045208b40d484f080f318d424993130046061c149807913b2021e0438dbb030e09cc293833d0239021e07b84470c52149c8cb407989260a3c65e86352626008c1498191015601e407b844719ae2c3c55e807680f3124c989828f251e32f429486c50c6a061c14981910202022c03c84f106920d1c185839320ee04b409d8211094d01e62498023045a11d406a40538012124c9898023051e0a4c64e8ed1197a4a3c03c85290d8a3b4c0298d5701ee396c6e480ab1bf63a6c04381e503de3a1403b8eb8810f179401181870432036404b8e85045a11d44ee4053892601e429486352626008c0c3828f052609cc03e8053088e27643148527232e36ec0ac80ec80f3124c9898023051e021c03c8d5700a62baa03cc28f197a124c06c80f700ea396c0558dfb1d3601e423a88811d9211fc0814087883a10446ab91bb1d9100262c88023051e002464e8ed11d9632f407e84b52112355c766805315d61d142d891c70a1e16b499883bc80a732740fe820503e23a1475c80bb1d350026011828f013632f40299313010e1024004871b1dc9021e1478cbd010e422477240878012106c2068d5b23763b62004c28f197a086406c8dcd032200ec74e80ab12f61f243e687570ea2029c00480991bfe03dc6ad81f1010d02ae22a91b50121014e25980d5013612cc25a81bb051e32f494780fd211203640c380fb00a602ac0598aeb03fa08140f880b71b8230ac6e18dc70177089c17e92da816f12d422c8a8d16ba03a45e740b3851e32f484480fb01fa34cc69e807908c2357c1168c3d19ae2baa055c41b0e9230248e386292502193c07a4053a11235746e78e0100a602ac3a44053a1123574029821900f21184778822d187a109c66b877a8157471c8dc92970a460c4c0bb409b851e036477480fd01f612cc25a81bb1ac2374c701809b0836190c779409b80a6086403c84611df208b4747877b03c607f4750874f1de501e65ad8bc9016e2a22031c419028e016e0b181fd1de5013622e8dd2801f03dc07e80d91dd2374c701804d0076117404c8e55014e016c3a987570b76003a026c0d901ee01a46e98e030076117404c80a70ea61d5c84c87c91be23bcc909903b1d423b7c20591c88047061c14980ab00c614a421d8023025e0d240b0402380c610ec29480ab016601340c3829300f2008c2c0833d067e2762011c28f004501e6031843b0a5202cc0268187051e01e4011c6fd0626008c62e40798526018c1a3852901660a3c03c8603262616441ec86c480f3018c1498347087602ac842830b00ef089c0d44063815602cc026829300f203dc02390fb2482026c2b5852309ee018c1a38349061608b4113902108ee15640d440638c8613dc023809300da43ec03192e900ee0cfc30c81231d7e3aec208908680ef01dc19e86aa80ef056c75e8ebb1bf211fc56b40638c86011c049806d0f4e0a2c05d80d71d7a3afc75d8e9900ee393420880630ef1035e32184f0813701e40239241012643ec0c3828f052649dc5ce8313197a17e429787cb068e0b74278809a80f302ac059804d030e0a3c149807924ee05342b681010c8611ac1f88fa725c632f48d780d7062614bc3e583470b020b740d384e880f3) (ReplayFast.packedGroup 6 0x19e6638a46805b035404880d5000e149c29183eb1eea01a493b926d056215942e085e107da00b44159047000202ec0338e890196018c0b281b3203e208c07985b71bce03b47bf40f381e603b46de851b1bc903b611089f8819720ac6ad4067800e149c033808f013e032c28d8d3308be05e2065cd3708be366a033c0070a4e019c06540bb800e149c05d40c19a8e027c6a140bb9c4638940478d3e80d3001c29385230aca0fac301926d24ee20ac82380a9014601a4712808f0d9901a6051926d1c45001600385230a4e01a4823882b24da3dd406a80050182361c5d780a7017503060478d3508be362a034c0070a4e01a475e8eb90156025c75f92131d7501a600385271aaa01a475e40bb8a363d52034c0ad1d71019e77281770142146c76d403d867a0c74005803100f2428c1458adf071e0a9c3708d2f0f9500ae19f806302e5002e00580310a060152005cfdd022e0cdc139800b01ea02ec09f858b007a001c2b8817b0a0600c40008bc70d6223ec1118bbf0daa16441fd85290726030425991e709da4acc08f812509ee2eec0838451005603b403380691ce903060188bc70d620cdc06080d50ad221140bf4117807a02a205dc33d017503d6005803d0062000413980f5162a0cf4692920281eb002c018800104e60cdc592836d0571002e005803102022a1201ecfdd0202001c09380f5153e410c08c800b020200c40008a5b007a2f1a07ac0f5000e410c08c812700620efc7ee8bc7022e1abc0908567180d045e0188bbe81eb3f7c080800101ea3f7402e40f5800e410c08c8fdf077e3f7406040ed88ea3fbc09585df089e0ffc07680f482233dfc0568da4821f02ac0268da0820f471c9678726816b02d400341038e52001a00ac0150ab50106045804106762122080c031270601e207dc5c307ca114a060c03100022c9406080d481ef0dbc4fc40e581ca356a079cf7723ea39da065c0cb1b49033612c80cc81e33b5c77b80ab1ddd03be07780f11d9a025c76d40f18156027c76440ef9db23b2c04d8ee481db17d402d40e99d763af40508d5481cb3b940268eca81c303846ab8d5d01363562071c08b1ab903860708ecd013a3b6a070c0a7009a3b2206fc4af000d0376293800681a316c4003408380220fc201fd1db1252041a018c03101ba001a018c03101aa034400382730df2037c0c3872d25f2020c2b5803e81bf001c000818713f103760998187148d035e2a480a8810715a4330820b1552020c42787930f4a061c4f381af18fa416405486cf0d0615241248a1681a3001c14881871411032e6cf845f1a71031e1c78086818b0e3c0438a468187174c63540bf81163afa05dc36f057102e62c88006809b106c026407f80fe013205bc4a3009902ce24e804c815b106402640ab882e0132053c41500990286209804c813f1044026409d881e013204dc40d0099025e205804c811f1074026408b8c72013200cc3410031003620b800c810f086c00340858cea076a041c37703f101ee1e186c880f30a5c000829c80eb090c2ad407381060132024c56d000d00260a98051096a002402484030b8217348ed806d00024844259803b0b6249bc291870f0e4a1b2c99f80928093054c02884b3001212d402484b5227616c40374049808e01ca021c5a704d50026004807902a60144259803b000216c42d487110e1e195c33580e500f6156c273907f2162134c0888042801301e40a980510966061c01d80010b1e16c429187110e1e195c33580e501ce01ec00480430f0204b4024822f06c2383a024c001009201d4180407b88a6027407f407982a601442d8808f00761c44000865701ca18040d44077a64a403a03ac001204611aa039d06d01720fba037c04d015a3b5a033c3f70099018e042804c80b7111c070804c806300c400340598266001a029c72d000d01469898006809f148c003404d944e01160c380068087160406580a0806f04e412789631eb100d619686af02d61bb2018c56d0966460a011c59302fa15bc93a8ba125f61cbc2d9800908ce052a010ccbb0065007e1cb92ec80330a9c1c38278802f00840544015813e0daa003c007006a00541908022802b02a400b8007006a0cb400a8007006a04dc09e81410086061428a4015803e14542ca838d002a00c436780190e450056087803303360ddc0398051002a1d32018c19b1882031c0938072803f043c0cd8007006a140c36a801f008605741c1881f0b160bc4177814905961dc43b9834d0a6e3e843b48fe50e7e1c040b9850d00621bba00bc153000e00d400b83251a5a001c1a3402380e6066c0038035188a060c07880c6803f00a4039400782a60114003801706e21cc40b88ec7003e010c9a7906f0a29007e11d9122800f001c05485490033043c0198073002b00a47ef8043006e007a003c04500e600a4021807b000e008c00c4007802a01cc01480430736001c7ef80f30ad21f0c4278f9d02cd0056158838700b200cc00a83b6804700cc08780a900e6046c26d80c6803300cc08780a9066a0d7c08780a90d620dd43b287671f3a1e7c7d082bf00461f0c150853505e633fc00c400785221f8c00340218d620312003c291009a0ee4026802125ae0a449a4830500f6001c90c913b0359013601086e10336054c9a4871525fe0c1445d80731fbe311408b80a90a2a0b4c063402198fa)))) (q (q (ReplayFast.packedGroup 6 0xca007c0310a3600ac01291ab000243bc0078347075e0082007c04b020249dc01c8033008a003c6b184d8801f01cc007403982fa012c93b8d8905ba17541f48039214603a201cc127071635da018c0010a5d00ae01291ab0055009694b80ee800300940008032804b02ec32180bb0002025403980251aae013c0708d5d0156039406880b4804b000405d8025000202ec32180951aba00c400080bb01a20254019804f0176356c04f8db312523562018c0170176000404a80f500623e540128c228063000405d84b8801700e40058031014236a201ccf811ef2029c6d14031813e002a017cf67013e3dc2000c00501760004321801d803a02440774001800a02ec000804f007d00b600280010209007600280010319006e02280548027001401540098026002400d8d9b1b42027c6d2401b8036023c0508f7a80373dfc0538f768023032c07a926d09ee1194008855a8027034477f401180963e6487940098012190c00880d11b5a013401e40118c86002408781108013002400990fd003a004479d81a300ae006c03f806503da49dc0e5804f1c8237ac1ff92a71252471c967860b1cf6385409b8efd05d6042c04c8132803743f479d929713e239ec77e80610f0a407c00d804f02ca49dc7208deb1e3e1d7401785e10b8206cc80782b10c0d006e94b8e7b003613dc0b28e408023007491090190022013c6c0401d8012190c7b740138012364c8a08da4801300246c98013009e49dc6b785e90a36353428c8efd0c6a34ec87e80391af601940308785203e06cc15886e71b56444c03b4013803613d400e8daa8013023c009802d084a32a4004801b09ee38f40b292971ced00b60478ca90a3600b40048ee6805b49b40bc402580e600ca00ec9f1253d006e80883ff0b82020a004c0cb01ea1194004855b0a1e40441ff801d2381004e04780411ed5003e0608d4480173df40478d9c801303cc07a90a8800b00240338031003600c40048067001620ac0c98001000a408411b821f00be297a005c067006200240098001019603d40688085001632f434a83eb09ca32d4998400b800203fc009806700620024810805101a221740028b29001608dc06c8239001e3abc6e88e8d0b8e3bc2004c0310c86004c002803100ce0354068802d011100160098067018e44c4004867d00620014040803b026900260338013018e44c40008009004900b601880b6803749b40c14013805a004c0258183000200c402880672042011c03189e680270004016801300360294033803120420fbc1f6906d0b8603cc11b821f00de297c0769383162201d438b9157084501d603e80da80df00040338031005a40848368237043e0fb4022805f82322c9407b8ce9009e2cea00dc03100ce00441f680f300360fbc07d80f501a2139465a855a805b004c0288031005a010e068806e805b00c4051401380ce035401880010b96032c07a80d1010a03f401690fd021a027428780e7014a004c2ad80430e2e06ac6818ed6805b032c03380c7000200c407a808500a2035405f803100020364070802d01f204b404d80751bf63aa46e48ed10482017c05e8980825b372c2308ec880eb026c03a8dfa81fb0004018804f021a019c06580f5010a0344063805101aa022605f8ee301363b5a009c0f50196004a042c5cb0b820fac1f784e50027004c00884531e8901f60ee8bcc80a300c432140178176013c044400380fa17240478002800b001406880170272031c32191f501dd005e002929701a2005c04a8ed91ab6029c3218ee4800b021400b805101a2393c002874b0c8603ba002c0051ab63b2c93681651c450216321805101a204e4077405181a204b4068808507fe01442e74085802e03440278f75010a01b432180e4810b013c7ba850f002e03f40689019201e173c9978ca301ca281c0424139812241b209bcf3b1c2a09147c541338b6a1e140e740b3816600ca098c04903023f22007c001212e003a083c0b9020d04b600080c705f5001e7f680068047008c003412b832e001a094c18f000d02060408006824f0d7400341258a8a001a091cc7d000d04864838006823f49d4003411da306001a08cc2bd000d045e86780068213416400341018b1e001a07ec5ab000d03d62d4800681e715ac00340ed8b26001a075c5b3000d038e2d78006819716b400340c7a65e00242e7401f803e001a062c007030e287a05fcef11b9e118476640bb8a52001a05bc6290147403c04ec00100da03aa048c001008e042200bc017006501e61cc808680eb122c768809b1de501a609e8b8c80c7018c6a78d5d03ee354a021c0010085005600a807480cf12cc003404181a23dca01ec0070b623e32018c4b5000d00b67678ef101363b72015c0010211005e05b80d48017446c0a940059ab6027476c4001800e061c0058a3f000e149c00080fd000a061c4f340058c86018c0714001805a00140808031000209cc00b8fdf007a01e450f834713ce03dc153838f005627341bf80c700cd00ae00385270116018c2918101000209cc54f8b3902520dfc3de87bb0f1a1da4103802b038a04dc18d86cf008100f600380051fbe149c32180bf13cd005e0038523007a3f74340801700d23b0a01ec0070a4604bc051803106923882002c005005b0cfc01e400580620004002802d0cfa1be40228347018a01e2034c0310691) (ReplayFast.packedGroup 5 0x2402289cc802700240128013153e00ac017802d139a2a9c06a802702f60fd400b82a702b21a8c52f402f8012004c54f8025150a002455382ff015100b60048013150900ae00480130495009e0048aa7150a242450b4013808a009c4fc8025143e28ec523833d002646148044027818a0094022817d1476291c1fa82ff12120df40548a170f622822012cfdd00f200244e6401f804e28da00ec02f1acd0046024802a801b190c083803c8013007c06e802d001a011450490690ee61da40c48009003e00440138007006601a48378a16801b0e5c022802d001a287c00e833d1f3a021c3db806a801b007c02280590256048c5238a170d9e04f4006804f1475007e2bb8045005a007c7ce87b7004a014c0818a1f0802291a012c02d027e00440c48e59004a381a019c0d11bfd00be0688d5a805b011451b402b81be00e2002c005007d009e00280b2804b0014670401581720052003c073000d00860138006803f3f64003401d9a26001a00dc00518a9005e1ab800680270a140034011815e001a006c32d0019003e1ca8036801b00d41a58c4080170034158800b00421a0409786b31c5100365fa800b94761ad408d82b10d0204bc0298e448013001406940078066001600280130012001a002c0dd00090026029801a800b190c0098005001e445c004802d00da46dc9488093003e11aa004c0050039001e0028eef000e10ec2228dd91dee3b5c06c800c800f000c003800b0012025c1e580050c8600aa004c00b0006001c3218009005d002e0028eee800f146c00b4003800e0014001864301e1000e00180070013005c080804f024220aa003c0950007000c00380090c863bda004c0031ace013409240078022023472c4003800618d400580070076368c0558d950c6a002c012852f0a3236c48079113001100ee026808f1eda27c47c486e708523e1a012c04f07fd001e0018635001618b4012804d011e3db46908f89000e155a012c635001618b46d18c231b6202ac6ca800700131b9c6d740078b82173427a86c50a5e0fac01d800708d249ba001c0030c8636a2001c0030c863e02001c643015a0094004926d0005002605680250016396405a8d290016040402785190a1e49dc7c782f51bda3c8c87e80091e7e17b411081cc807f011c68b403d808603ba00bc0170a5d00e605c80ea802f001400b402b9ef23df40558f66804b36540478f708023312400840219422046c51e400f801e02e4015802523560004018851302aa1f2c010814f02620fb2010c0331b66033465d400f804a46ac018851b001600c42898101005600948d58001001e0fb409881a100423f0c6d940218056)) (q (ReplayFast.packedGroup 3 0x30c67640038026014c0098009008a04bc001811f071602ec02781bf0019000e0048045025e02ec0048045002201ec001401180120114027812e8013011400e803101760074004857700260d04189902b023e0322004c01d006200440098c0f003a00c405d831321b2002482580190251002600e80310176004c607831321b2016400480050042017433e8dbf1a7605a46f1401d81ba001c00286431b52006e04589e6800b011400489cd0026047c011802900a6048c28e80050016035c00d400581760012009c013188a004c05d8017004a001c002801f00390016321800514aa00f488f831918b100960278012802f) (q (ReplayFast.packedGroup 2 0x5f406580df0029001600980170006037406780050012016c03881088013004c00b811f0002000c06e8f59000e045c6488122800f047400940038006060c321801b000e00146ae40018002002400b80130006008c0c1800b015100260098017264e047c067802302fa000c1a080b1054e4ad43ad800f04da) (ReplayFast.packedGroup 1 0x12001400180dd0026005c1c58001000e038c0918c91218500260098017023e00041c58c97000603740af8113022a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32039 : (runProg 6 (evenMask 217) (s32039,get4 s32039 0) p32039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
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
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h56 h60 h64 h70 h76 h80 h84 h94 h103 h108 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1007,(R Z5104 u14 14),Z1007,Z1007⟩,⟨(R Z1813 u103 103),(R Z5954 u70 70),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z4128 u14 14) u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1212,Z5261,Z1212,Z1212⟩,⟨Z1987,Z6242,Z1987,Z1987⟩,⟨(R Z2786 u120 120),(R (R Z7399 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4492,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1393,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1393,Z1393⟩,⟨Z2187,Z6554,Z2187,Z2187⟩,⟨(R Z3182 u64 64),(R (R Z7484 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4804,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z5618,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z6818,Z2382,Z2382⟩,⟨Z3496,(R Z7807 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,(R Z5146 u14 14),Z1114,Z1114⟩,⟨(R u108 Z1846 108),Z6022,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2603 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4184 u14 14),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1254,Z5296,Z1254,Z1254⟩,⟨Z2041,(R (R Z6317 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u113 Z2933 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z495,(R (R Z4608 u56 56) u120 120),Z495,Z495⟩,⟨(R u12 Z1416 12),Z5452,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2241,(R Z6626 u64 64),Z2241,Z2241⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7554,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4851 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5676 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6858,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1158,(R Z5181 u14 14),Z1158,Z1158⟩,⟨(R u108 Z1862 108),(R Z6090 u70 70),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7278,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z329,(R Z4280 u84 84),Z329,Z329⟩,⟨Z1333,(R (R Z5332 u84 84) u103 103),Z1333,Z1333⟩,⟨Z2083,Z6378,Z2083,Z2083⟩,⟨Z2991,(R (R Z7440 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4695 u56 56) u120 120),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1440,(R (R Z5504 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u45 Z2304 45),Z6753,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3333,Z7624,Z3333,Z3333⟩⟩,⟨⟨(R Z933 u84 84),(R Z5060 u14 14),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5739 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),(R (R (R Z6932 u16 16) u70 70) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3984,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1191,Z5220,Z1191,Z1191⟩,⟨Z1943,Z6162,Z1943,Z1943⟩,⟨Z2754,Z7315,Z2754,Z2754⟩⟩,⟨⟨Z359,(R (R Z4356 u56 56) u120 120),Z359,Z359⟩,⟨Z1365,(R Z5368 u84 84),Z1365,Z1365⟩,⟨(R Z2160 u44 44),Z6454,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u127 Z3044 127),(R (R Z7459 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4768 u84 84),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1490 93),Z5552,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3395,Z7733,Z3395,Z3395⟩⟩,⟨⟨Z991,(R (R Z5081 u14 14) u84 84),Z991,Z991⟩,⟨Z1751,(R (R Z5807 u56 56) u120 120),Z1751,Z1751⟩,⟨Z2522,(R Z6986 u70 70),Z2522,Z2522⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1042,(R (R (R Z5111 u14 14) u56 56) u120 120),Z1042,Z1042⟩,⟨Z1818,(R (R Z5970 u16 16) u80 80),Z1818,Z1818⟩,⟨Z2574,Z7082,Z2574,Z2574⟩⟩,⟨⟨Z174,(R Z4140 u14 14),Z174,Z174⟩,⟨(R Z1224 u56 56),Z5268,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1995,Z6258,Z1995,Z1995⟩,⟨(R (R Z2808 u56 56) u63 63),(R (R Z7403 u16 16) u80 80),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4532,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1401,Z5419,Z1401,Z1401⟩,⟨(R Z2211 u44 44),Z6570,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3198,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3198,Z3198⟩⟩,⟨⟨Z724,(R Z4818 u103 103),Z724,Z724⟩,⟨(R u93 Z1581 93),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2393 45),Z6833,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3505,(R Z7817 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,(R (R Z5157 u14 14) u103 103),Z1125,Z1125⟩,⟨Z1850,(R Z6038 u70 70),Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4224 u103 103),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u93 Z1286 93),(R Z5313 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2052,(R (R Z6330 u16 16) u80 80),Z2052,Z2052⟩,⟨(R u60 Z2949 60),(R (R Z7424 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z505,(R (R (R Z4636 u56 56) u103 103) u120 120),Z505,Z505⟩,⟨(R u12 Z1421 12),(R Z5473 u103 103),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u108 Z2279 108),(R Z6670 u64 64),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u127 Z3293 127),Z7567,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4869,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1637,(R (R Z5689 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u108 Z2466 108),(R Z6873 u64 64),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1170,(R Z5193 u84 84),Z1170,Z1170⟩,⟨Z1871,Z6106,Z1871,Z1871⟩,⟨Z2705,(R (R Z7294 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨Z340,(R (R (R Z4300 u56 56) u84 84) u120 120),Z340,Z340⟩,⟨Z1341,(R Z5338 u84 84),Z1341,Z1341⟩,⟨(R u109 Z2110 109),Z6394,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2995 u124 124),(R (R Z7444 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z531,(R (R Z4716 u56 56) u120 120),Z531,Z531⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5519,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2314 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,Z7664,Z3351,Z3351⟩⟩,⟨⟨Z957,(R Z5066 u14 14),Z957,Z957⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5753 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),(R (R (R Z6936 u16 16) u70 70) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4016,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1196,(R (R Z5231 u56 56) u120 120),Z1196,Z1196⟩,⟨Z1956,Z6182,Z1956,Z1956⟩,⟨Z2768,Z7332,Z2768,Z2768⟩⟩,⟨⟨Z366,(R Z4392 u103 103),Z366,Z366⟩,⟨Z1375,(R Z5375 u84 84),Z1375,Z1375⟩,⟨(R u108 Z2166 108),Z6474,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u60 Z3061 60),(R (R Z7464 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z573 12),Z4775,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1496 93),(R Z5561 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z6793,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3434,Z7742,Z3434,Z3434⟩⟩,⟨⟨Z995,(R (R Z5086 u14 14) u84 84),Z995,Z995⟩,⟨Z1757,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1757,Z1757⟩,⟨(R u49 Z2526 49),(R Z7012 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R Z5125 u14 14),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,Z5986,Z1824,Z1824⟩,⟨(R u49 Z2578 49),(R Z7117 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4156 u14 14),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1235,(R (R Z5281 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2003,Z6282,Z2003,Z2003⟩,⟨(R u127 Z2828 127),(R (R Z7408 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4547,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R (R Z5427 u56 56) u120 120),Z1407,Z1407⟩,⟨(R u108 Z2218 108),Z6590,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z3208 u94 94) u125 125),Z7498,(R (R Z3208 u94 94) u125 125),(R (R Z3208 u94 94) u125 125)⟩⟩,⟨⟨Z750,Z4831,Z750,Z750⟩,⟨(R u93 Z1591 93),Z5645,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6842,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3531,Z7843,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1143 u94 94),(R Z5163 u14 14),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1854,(R Z6054 u70 70),Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z7239,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z310,(R (R Z4239 u56 56) u120 120),Z310,Z310⟩,⟨Z1307,(R Z5320 u84 84),Z1307,Z1307⟩,⟨Z2069,(R (R Z6342 u16 16) u80 80),Z2069,Z2069⟩,⟨(R u60 Z2959 60),(R (R Z7430 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4660 u56 56) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1425 12),(R Z5482 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6702,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7582,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z906,(R (R (R Z4879 u56 56) u103 103) u120 120),Z906,Z906⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5713 u56 56) u120 120),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u108 Z2478 108),(R Z6883 u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3595⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨Z1178,(R Z5197 u84 84),Z1178,Z1178⟩,⟨(R u109 Z1906 109),Z6122,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4333,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1349,(R (R Z5344 u84 84) u103 103),Z1349,Z1349⟩,⟨(R u109 Z2122 109),Z6414,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3003 60),(R (R Z7449 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z555,(R Z4754 u14 14),Z555,Z555⟩,⟨(R u29 Z1471 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,(R Z7684 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z979,(R (R Z5073 u14 14) u84 84),Z979,Z979⟩,⟨Z1730,(R (R Z5775 u56 56) u120 120),Z1730,Z1730⟩,⟨(R u113 Z2514 113),(R (R (R Z6941 u16 16) u70 70) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4024,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1200,Z5247,Z1200,Z1200⟩,⟨Z1971,Z6198,Z1971,Z1971⟩,⟨Z2778,Z7350,Z2778,Z2778⟩⟩,⟨⟨(R Z377 u16 16),Z4428,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1383,(R Z5383 u84 84),Z1383,Z1383⟩,⟨(R u108 Z2174 108),Z6502,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7474 u16 16) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4784 u84 84),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1504 29),(R (R Z5577 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2359 109),Z6803,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3462,(R Z7758 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z999,(R Z5093 u14 14),Z999,Z999⟩,⟨Z1762,(R (R Z5843 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u49 Z2531 49),Z7054,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R Z5136 u14 14),Z1095,Z1095⟩,⟨Z1831,Z6006,Z1831,Z1831⟩,⟨(R u49 Z2589 49),(R Z7169 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4173 u14 14) u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5287 u103 103),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2034,(R (R Z6302 u16 16) u80 80),Z2034,Z2034⟩,⟨Z2916,(R (R Z7412 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z459,(R Z4590 u103 103),Z459,Z459⟩,⟨Z1411,(R (R Z5439 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u108 Z2223 108),Z6610,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3245 127),Z7517,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R Z772 u80 80),Z4840,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5659 u56 56) u120 120),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6850,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,(R (R Z5170 u14 14) u103 103),Z1148,Z1148⟩,⟨(R u108 Z1858 108),(R Z6070 u70 70),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u60 Z2648 60),Z7246,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z321,(R Z4254 u84 84),Z321,Z321⟩,⟨Z1322,(R Z5328 u84 84),Z1322,Z1322⟩,⟨(R (R Z2079 u103 103) u120 120),Z6354,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2979,(R (R Z7434 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4680 u56 56) u120 120),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u12 Z1430 12),(R (R Z5490 u56 56) u120 120),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2300 45),(R Z6725 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3320,Z7607,Z3320,Z3320⟩⟩,⟨⟨Z927,(R (R Z4894 u56 56) u120 120),Z927,Z927⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5726 u103 103),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u49 Z2492 49),(R (R Z6916 u64 64) u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1184,Z5210,Z1184,Z1184⟩,⟨Z1931,Z6138,Z1931,Z1931⟩,⟨Z2742,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z353,Z4344,Z353,Z353⟩,⟨(R Z1356 u94 94),(R Z5358 u84 84),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2156,Z6434,Z2156,Z2156⟩,⟨(R u127 Z3037 127),(R (R Z7453 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4760 u14 14) u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3378,Z7703,Z3378,Z3378⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5077 u14 14) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1736,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2518 113),(R (R (R (R Z6945 u16 16) u64 64) u70 70) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4036 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1204,(R (R Z5254 u56 56) u120 120),Z1204,Z1204⟩,⟨(R Z1975 u70 70),(R Z6229 u64 64),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R Z2782 u120 120),(R Z7376 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z386,(R (R Z4454 u56 56) u120 120),Z386,Z386⟩,⟨Z1389,(R (R Z5395 u84 84) u103 103),Z1389,Z1389⟩,⟨(R u108 Z2178 108),Z6534,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3158,(R (R Z7479 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4789 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z5602,Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z6812,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3488,(R Z7775 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z1003,(R (R (R Z5098 u14 14) u56 56) u120 120),Z1003,Z1003⟩,⟨Z1787,(R (R Z5864 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u113 Z2551 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1008,(R Z5106 u14 14),Z1008,Z1008⟩,⟨(R Z1814 u103 103),Z5958,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u12 Z159 12),(R Z4132 u14 14),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1213,Z5262,Z1213,Z1213⟩,⟨Z1989,Z6246,Z1989,Z1989⟩,⟨Z2787,(R (R Z7400 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z402 u70 70),Z4496,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1394,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1394,Z1394⟩,⟨Z2189,Z6558,Z2189,Z2189⟩,⟨Z3183,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3183,Z3183⟩⟩,⟨⟨(R (R (R Z718 u70 70) u80 80) u94 94),(R Z4805 u103 103),(R (R (R Z718 u70 70) u80 80) u94 94),(R (R (R Z718 u70 70) u80 80) u94 94)⟩,⟨(R u29 Z1565 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),Z6823,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3498,Z7808,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1117,(R Z5148 u14 14),Z1117,Z1117⟩,⟨Z1847,(R Z6026 u64 64),Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z263,Z4196,Z263,Z263⟩,⟨(R u29 Z1255 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2043,(R (R Z6318 u16 16) u80 80),Z2043,Z2043⟩,⟨(R Z2942 u125 125),(R (R Z7421 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z502,Z4615,Z502,Z502⟩,⟨(R u60 Z1417 60),Z5459,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2269 108),Z6654,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7556 u64 64),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4855 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5678,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6862 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1166,(R (R (R Z5183 u14 14) u56 56) u120 120),Z1166,Z1166⟩,⟨Z1863,(R Z6094 u70 70),Z1863,Z1863⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7282 u64 64),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z331,(R (R Z4284 u84 84) u103 103),Z331,Z331⟩,⟨Z1335,(R Z5333 u84 84),Z1335,Z1335⟩,⟨(R u45 Z2084 45),Z6382,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2992,(R (R Z7441 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z524,(R (R Z4696 u56 56) u120 120),Z524,Z524⟩,⟨(R (R Z1462 u76 76) u124 124),Z5509,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2305 45),Z6755,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3335,(R Z7629 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z934,(R Z5062 u14 14),Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5741,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),(R (R (R Z6933 u16 16) u70 70) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3990,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1192,Z5224,Z1192,Z1192⟩,⟨Z1948,Z6170,Z1948,Z1948⟩,⟨(R Z2755 u56 56),Z7327,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z360,Z4364,Z360,Z360⟩,⟨Z1368,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1368,Z1368⟩,⟨(R Z2162 u44 44),Z6458,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3045,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z564,Z4769,Z564,Z564⟩,⟨(R u93 Z1491 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3399,Z7735,Z3399,Z3399⟩⟩,⟨⟨Z992,(R (R Z5082 u14 14) u84 84),Z992,Z992⟩,⟨Z1753,(R (R Z5812 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u49 Z2523 49),(R Z6987 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1044 29),(R Z5113 u14 14),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,Z5974,Z1819,Z1819⟩,⟨Z2575,Z7091,Z2575,Z2575⟩⟩,⟨⟨Z180,(R Z4144 u14 14),Z180,Z180⟩,⟨(R Z1227 u56 56),(R Z5269 u103 103),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1996,Z6262,Z1996,Z1996⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7405 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4537 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1402,Z5422,Z1402,Z1402⟩,⟨(R Z2212 u44 44),Z6578,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3205 u125 125),Z7490,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4822 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1582 93),(R Z5630 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2395 45),Z6834,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3506,Z7833,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1128,(R Z5158 u14 14),Z1128,Z1128⟩,⟨Z1851,(R (R (R Z6042 u16 16) u70 70) u80 80),Z1851,Z1851⟩,⟨(R u113 Z2614 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z4228,Z300,Z300⟩,⟨(R u93 Z1287 93),(R Z5317 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2053 u56 56),(R (R Z6334 u16 16) u80 80),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2952,(R (R Z7426 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨(R Z506 u76 76),(R Z4643 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u60 Z1422 60),Z5475,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6674,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u127 Z3294 127),Z7572,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4872 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1639,(R (R Z5694 u56 56) u120 120),Z1639,Z1639⟩,⟨(R u108 Z2467 108),Z6875,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1172,(R Z5194 u84 84),Z1172,Z1172⟩,⟨(R u45 Z1873 45),(R (R Z6110 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2708 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z343,(R Z4308 u84 84),Z343,Z343⟩,⟨Z1342,(R Z5341 u84 84),Z1342,Z1342⟩,⟨(R u109 Z2115 109),Z6402,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2996 u124 124),(R (R Z7445 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z550,(R Z4751 u14 14),Z550,Z550⟩,⟨(R u29 Z1468 29),Z5523,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z6771,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,Z7665,Z3352,Z3352⟩⟩,⟨⟨Z959,(R Z5067 u14 14),Z959,Z959⟩,⟨Z1712,(R (R Z5757 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2511 113),(R (R (R Z6937 u16 16) u70 70) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4019 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1197,Z5236,Z1197,Z1197⟩,⟨Z1961,Z6186,Z1961,Z1961⟩,⟨Z2769,(R Z7342 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z369,Z4404,Z369,Z369⟩,⟨Z1380,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1380,Z1380⟩,⟨Z2170,Z6478,Z2170,Z2170⟩,⟨(R u60 Z3067 60),(R (R Z7465 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4776 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R Z5562 u56 56) u103 103) u120 120),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u109 Z2356 109),Z6795,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3437,Z7743,Z3437,Z3437⟩⟩,⟨⟨Z996,(R Z5089 u14 14),Z996,Z996⟩,⟨Z1759,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1759,Z1759⟩,⟨(R u49 Z2528 49),(R Z7022 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R Z5127 u14 14),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,Z5990,Z1825,Z1825⟩,⟨(R u49 Z2579 49),Z7147,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4160 u14 14) u103 103),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1241,Z5283,Z1241,Z1241⟩,⟨Z2030,Z6286,Z2030,Z2030⟩,⟨(R u127 Z2831 127),(R (R Z7409 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4556,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z5429,Z1408,Z1408⟩,⟨(R u108 Z2219 108),Z6594,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3209 u94 94) u125 125),(R Z7500 u64 64),(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨Z767,(R (R Z4834 u56 56) u120 120),Z767,Z767⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5648 u56 56) u120 120),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2412 109),Z6843,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3536,(R Z7845 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1145 u70 70) u94 94),(R (R Z5165 u14 14) u103 103),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R u108 Z1855 108),(R Z6058 u70 70),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2626,Z7240,Z2626,Z2626⟩⟩,⟨⟨Z315,(R (R Z4240 u56 56) u120 120),Z315,Z315⟩,⟨Z1309,(R Z5322 u84 84),Z1309,Z1309⟩,⟨Z2071,(R (R Z6343 u16 16) u80 80),Z2071,Z2071⟩,⟨(R u60 Z2962 60),(R (R Z7431 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z510,Z4667,Z510,Z510⟩,⟨(R u60 Z1426 60),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R (R Z6716 u16 16) u70 70) u80 80),(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z3317,Z7583,Z3317,Z3317⟩⟩,⟨⟨Z907,(R Z4881 u103 103),Z907,Z907⟩,⟨(R Z1654 u94 94),(R Z5717 u103 103),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2485 u80 80),(R (R (R Z6886 u16 16) u70 70) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1179,(R Z5198 u84 84),Z1179,Z1179⟩,⟨(R Z1920 u103 103),Z6126,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2726 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4334,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1353,(R Z5352 u84 84),Z1353,Z1353⟩,⟨Z2133,Z6418,Z2133,Z2133⟩,⟨(R u60 Z3008 60),(R (R Z7450 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z556,(R Z4755 u14 14),Z556,Z556⟩,⟨(R u29 Z1472 29),Z5530,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R (R Z6781 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3372,Z7691,Z3372,Z3372⟩⟩,⟨⟨Z980,(R (R Z5074 u14 14) u84 84),Z980,Z980⟩,⟨Z1733,(R (R Z5779 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2515 113),(R (R (R Z6942 u16 16) u70 70) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4028,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,Z5249,Z1201,Z1201⟩,⟨(R Z1972 u70 70),Z6202,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2779,Z7351,Z2779,Z2779⟩⟩,⟨⟨(R Z378 u16 16),(R Z4438 u103 103),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1384,(R Z5384 u84 84),Z1384,Z1384⟩,⟨(R u108 Z2175 108),Z6510,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7475 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4785 u84 84),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1505 29),(R (R Z5582 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),(R Z6805 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3463,(R Z7762 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z1000,(R (R Z5094 u14 14) u103 103),Z1000,Z1000⟩,⟨Z1763,Z5845,Z1763,Z1763⟩,⟨(R u49 Z2532 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,(R (R Z5140 u14 14) u103 103),Z1107,Z1107⟩,⟨Z1834,Z6010,Z1834,Z1834⟩,⟨(R u49 Z2590 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4174 u14 14) u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1251 u120 120),(R (R (R Z5288 u56 56) u103 103) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2035,(R (R Z6306 u16 16) u80 80),Z2035,Z2035⟩,⟨(R u113 Z2921 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4592 u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1412,Z5441,Z1412,Z1412⟩,⟨(R u108 Z2224 108),Z6614,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3246 127),Z7526,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4841 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R Z5664 u103 103),Z1606,Z1606⟩,⟨Z2435,Z6851,Z2435,Z2435⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3841,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1153,(R (R (R Z5174 u14 14) u56 56) u120 120),Z1153,Z1153⟩,⟨(R u108 Z1859 108),(R Z6078 u70 70),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2651 u56 56),(R Z7247 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z322,(R Z4256 u84 84),Z322,Z322⟩,⟨Z1327,(R Z5329 u84 84),Z1327,Z1327⟩,⟨(R (R Z2080 u103 103) u120 120),Z6358,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2982,(R (R Z7435 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u12 Z515 12),Z4688,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u60 Z1431 60),(R (R Z5495 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2301 45),(R Z6726 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3325,Z7618,Z3325,Z3325⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4899 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),(R Z6918 u70 70),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1186,Z5211,Z1186,Z1186⟩,⟨Z1936,Z6146,Z1936,Z1936⟩,⟨Z2744,Z7310,Z2744,Z2744⟩⟩,⟨⟨Z354,Z4348,Z354,Z354⟩,⟨(R Z1358 u94 94),(R (R (R Z5359 u56 56) u84 84) u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2157 u44 44),Z6442,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3038 127),(R (R Z7455 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4761 u14 14),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1477 29),Z5542,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6785 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3382,Z7706,Z3382,Z3382⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5078 u14 14) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1737,(R Z5794 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2519 113),(R Z6951 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3675⟩⟩,⟨⟨⟨Z139,Z4043,Z139,Z139⟩,⟨Z1206,Z5256,Z1206,Z1206⟩,⟨(R Z1976 u70 70),(R Z6231 u64 64),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R Z2783 u120 120),Z7383,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z389,Z4464,Z389,Z389⟩,⟨Z1390,(R Z5398 u84 84),Z1390,Z1390⟩,⟨Z2179,Z6538,Z2179,Z2179⟩,⟨(R Z3179 u64 64),(R (R Z7480 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4790 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),Z6813,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3489,Z7782,Z3489,Z3489⟩⟩,⟨⟨Z1004,(R Z5100 u14 14),Z1004,Z1004⟩,⟨Z1788,Z5903,Z1788,Z1788⟩,⟨(R u113 Z2552 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1009,(R Z5109 u14 14),Z1009,Z1009⟩,⟨Z1815,Z5962,Z1815,Z1815⟩,⟨(R u113 Z2557 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u12 Z161 12),(R Z4134 u14 14),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1215,(R (R Z5264 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1990,Z6250,Z1990,Z1990⟩,⟨Z2803,(R (R Z7401 u16 16) u80 80),Z2803,Z2803⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (R Z4498 u56 56) u120 120),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1395,(R Z5410 u84 84),Z1395,Z1395⟩,⟨Z2204,Z6562,Z2204,Z2204⟩,⟨Z3195,(R (R Z7486 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R (R Z4809 u56 56) u120 120),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u29 Z1567 29),Z5623,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2384 45),(R Z6828 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3500,(R Z7811 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,(R (R Z5149 u14 14) u103 103),Z1119,Z1119⟩,⟨Z1848,(R Z6030 u70 70),Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z268 u14 14),Z4208,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u29 Z1261 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2045,(R (R Z6319 u16 16) u80 80),Z2045,Z2045⟩,⟨Z2946,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z503,(R (R (R Z4634 u56 56) u103 103) u120 120),Z503,Z503⟩,⟨(R u12 Z1419 12),(R (R Z5460 u56 56) u120 120),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 Z2270 108),Z6658,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7558,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4864 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5680 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6869,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R Z5185 u14 14),Z1167,Z1167⟩,⟨(R u108 Z1864 108),(R (R Z6098 u64 64) u70 70),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7291 u64 64),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z332,(R Z4296 u84 84),Z332,Z332⟩,⟨Z1336,(R Z5335 u84 84),Z1336,Z1336⟩,⟨(R u45 Z2089 45),Z6386,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2993 u124 124),(R (R Z7442 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z525,(R (R Z4714 u56 56) u120 120),Z525,Z525⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5512,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2312 45),Z6756,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3339,Z7637,Z3339,Z3339⟩⟩,⟨⟨Z936,(R Z5064 u14 14),Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5743 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),(R (R (R Z6934 u16 16) u70 70) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3991,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1193,(R Z5227 u103 103),Z1193,Z1193⟩,⟨Z1951,(R (R Z6174 u16 16) u80 80),Z1951,Z1951⟩,⟨(R Z2756 u56 56),Z7329,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z363,Z4382,Z363,Z363⟩,⟨Z1369,(R Z5373 u84 84),Z1369,Z1369⟩,⟨(R u108 Z2164 108),Z6462,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3049 u124 124),(R (R Z7462 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4771,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),Z5557,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3432,Z7738,Z3432,Z3432⟩⟩,⟨⟨Z993,(R (R Z5083 u14 14) u84 84),Z993,Z993⟩,⟨Z1755,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R Z7001 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1070 93),(R (R Z5119 u14 14) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,Z5978,Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R Z7094 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4147 u14 14),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1229,(R (R Z5273 u56 56) u120 120),Z1229,Z1229⟩,⟨Z1999,Z6270,Z1999,Z1999⟩,⟨(R Z2810 u56 56),(R (R Z7406 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4538 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R Z5423 u103 103),Z1404,Z1404⟩,⟨(R Z2214 u44 44),Z6582,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3206 u94 94) u125 125),Z7495,(R (R Z3206 u94 94) u125 125),(R (R Z3206 u94 94) u125 125)⟩⟩,⟨⟨(R Z747 u16 16),Z4824,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5633,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2397 45),Z6839,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3512,(R Z7836 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z35,Z3811,Z35,Z35⟩,⟨Z1134,(R Z5160 u14 14),Z1134,Z1134⟩,⟨(R u108 Z1852 108),(R Z6046 u70 70),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2615 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z308,Z4232,Z308,Z308⟩,⟨(R u93 Z1293 93),(R Z5318 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2056 u56 56),(R (R Z6338 u16 16) u80 80),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2956,(R (R Z7428 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4658 u56 56) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5477 u56 56) u120 120),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6690,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R u127 Z3300 127),Z7573,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z883,Z4874,Z883,Z883⟩,⟨Z1641,(R (R Z5698 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u108 Z2472 108),(R Z6877 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1175,(R Z5195 u84 84),Z1175,Z1175⟩,⟨(R u45 Z1886 45),Z6114,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2714 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z347,Z4314,Z347,Z347⟩,⟨Z1347,(R Z5342 u84 84),Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z6406,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2998 u124 124),(R (R Z7447 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z551,(R (R Z4752 u14 14) u84 84),Z551,Z551⟩,⟨(R u29 Z1469 29),(R Z5524 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),Z6774,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3353,(R Z7677 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z960,(R (R (R Z5069 u14 14) u56 56) u120 120),Z960,Z960⟩,⟨Z1723,(R Z5762 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2512 113),(R (R (R Z6938 u16 16) u70 70) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4020 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1198,(R Z5239 u103 103),Z1198,Z1198⟩,⟨Z1962,Z6190,Z1962,Z1962⟩,⟨Z2770,Z7345,Z2770,Z2770⟩⟩,⟨⟨Z372,(R (R Z4406 u56 56) u120 120),Z372,Z372⟩,⟨Z1381,(R Z5380 u84 84),Z1381,Z1381⟩,⟨Z2171,Z6494,Z2171,Z2171⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7466 u16 16) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4780 u56 56) u120 120),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1501 29),(R Z5564 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z6800,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3439,(R Z7747 u64 64),Z3439,Z3439⟩⟩,⟨⟨Z997,(R Z5090 u14 14),Z997,Z997⟩,⟨Z1760,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1760,Z1760⟩,⟨(R u49 Z2529 49),(R (R Z7026 u64 64) u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),(R Z5132 u14 14),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z5994,Z1828,Z1828⟩,⟨(R u49 Z2587 49),Z7158,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4164 u14 14),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1248 u84 84),(R Z5285 u103 103),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2031,(R (R Z6294 u16 16) u80 80),Z2031,Z2031⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4576 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z5432,Z1409,Z1409⟩,⟨(R u108 Z2220 108),(R Z6598 u64 64),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u127 Z3242 127),(R Z7511 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z768,Z4836,Z768,Z768⟩,⟨(R u93 Z1593 93),(R Z5655 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6847 u64 64),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R Z5166 u14 14) u103 103),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1856,(R Z6062 u70 70),Z1856,Z1856⟩,⟨Z2628,Z7242,Z2628,Z2628⟩⟩,⟨⟨Z318,Z4247,Z318,Z318⟩,⟨Z1318,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1318,Z1318⟩,⟨Z2074,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2074,Z2074⟩,⟨Z2965,(R (R Z7432 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R Z511 u76 76),Z4668,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u12 Z1427 12),(R Z5486 u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2297 45),(R Z6720 u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3318,Z7592,Z3318,Z3318⟩⟩,⟨⟨Z908,Z4887,Z908,Z908⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5721 u56 56) u120 120),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u49 Z2490 49),(R Z6893 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1180,(R Z5203 u84 84),Z1180,Z1180⟩,⟨Z1924,Z6130,Z1924,Z1924⟩,⟨(R Z2731 u125 125),(R (R Z7303 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z351 u103 103),Z4336,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1354 u94 94),(R Z5354 u84 84),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2136,Z6426,Z2136,Z2136⟩,⟨(R u60 Z3009 60),(R (R Z7451 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z557,(R Z4756 u14 14),Z557,Z557⟩,⟨(R u29 Z1473 29),(R Z5534 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3373,Z7697,Z3373,Z3373⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5075 u14 14) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1734,(R (R Z5784 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u113 Z2516 113),(R (R (R Z6943 u16 16) u70 70) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4034 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1202,(R Z5250 u103 103),Z1202,Z1202⟩,⟨(R Z1973 u70 70),Z6210,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2780,Z7367,Z2780,Z2780⟩⟩,⟨⟨(R Z379 u16 16),Z4443,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1385,(R (R (R Z5386 u56 56) u84 84) u120 120),Z1385,Z1385⟩,⟨(R u108 Z2176 108),Z6518,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7477 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4787 u84 84),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1507 29),Z5587,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z6806,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3464,Z7770,Z3464,Z3464⟩⟩,⟨⟨Z1001,(R Z5096 u14 14),Z1001,Z1001⟩,⟨Z1765,(R (R Z5848 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R Z5142 u14 14),Z1108,Z1108⟩,⟨Z1837,Z6014,Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z7180,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4175 u14 14) u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5290 u103 103),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2037,(R (R Z6310 u16 16) u80 80),Z2037,Z2037⟩,⟨(R u113 Z2927 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z491,(R (R Z4606 u56 56) u120 120),Z491,Z491⟩,⟨Z1413,Z5445,Z1413,Z1413⟩,⟨(R u108 Z2225 108),Z6618,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3254 127),Z7535,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4845 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1627 u16 16),(R (R Z5668 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6855 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1154,(R Z5176 u14 14),Z1154,Z1154⟩,⟨Z1860,(R Z6082 u70 70),Z1860,Z1860⟩,⟨(R (R Z2675 u120 120) u124 124),Z7267,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z323,(R Z4258 u84 84),Z323,Z323⟩,⟨Z1329,(R Z5330 u84 84),Z1329,Z1329⟩,⟨(R (R Z2081 u103 103) u120 120),Z6362,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2989,(R (R Z7436 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4693 u56 56) u120 120),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z5499 u56 56) u120 120),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2302 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3328,Z7620,Z3328,Z3328⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5057 u14 14) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5732,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),(R Z6924 u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1187,Z5213,Z1187,Z1187⟩,⟨Z1937,Z6150,Z1937,Z1937⟩,⟨Z2751,Z7311,Z2751,Z2751⟩⟩,⟨⟨Z356,(R (R Z4353 u56 56) u120 120),Z356,Z356⟩,⟨(R Z1359 u94 94),(R Z5364 u84 84),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R Z2158 u44 44),(R Z6446 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3042 127),(R (R Z7456 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R Z4764 u14 14) u56 56) u120 120),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z5547 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,(R (R Z6787 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3385,(R Z7711 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z988,(R (R Z5079 u14 14) u84 84),Z988,Z988⟩,⟨Z1749,(R (R Z5798 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u113 Z2520 113),(R Z6954 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3677⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,⟨Z1207,Z5259,Z1207,Z1207⟩,⟨Z1983,(R (R Z6234 u16 16) u80 80),Z1983,Z1983⟩,⟨(R Z2784 u120 120),(R Z7387 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z398,Z4472,Z398,Z398⟩,⟨Z1391,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1391,Z1391⟩,⟨Z2180,Z6546,Z2180,Z2180⟩,⟨(R Z3180 u64 64),(R (R Z7481 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4791 u84 84) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5609 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2365 109),Z6815,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3491,(R Z7786 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z1005,(R Z5102 u14 14),Z1005,Z1005⟩,⟨Z1789,Z5939,Z1789,Z1789⟩,⟨(R u113 Z2553 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1014,(R Z5110 u14 14),Z1014,Z1014⟩,⟨(R Z1817 u103 103),Z5966,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z164,(R Z4136 u14 14),Z164,Z164⟩,⟨Z1218,Z5266,Z1218,Z1218⟩,⟨Z1994,Z6254,Z1994,Z1994⟩,⟨Z2806,(R (R Z7402 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4500 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1396,(R (R (R Z5413 u56 56) u84 84) u120 120),Z1396,Z1396⟩,⟨Z2209,(R Z6566 u64 64),Z2209,Z2209⟩,⟨Z3196,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3196,Z3196⟩⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u94 94),Z4811,(R (R (R Z721 u70 70) u80 80) u94 94),(R (R (R Z721 u70 70) u80 80) u94 94)⟩,⟨(R u93 Z1580 93),(R Z5625 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),Z6831,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3501,(R Z7816 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1122,(R (R (R Z5153 u14 14) u56 56) u120 120),Z1122,Z1122⟩,⟨(R u108 Z1849 108),(R Z6034 u70 70),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2612 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z270,Z4212,Z270,Z270⟩,⟨(R u93 Z1281 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,(R (R Z6326 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u60 Z2947 60),(R (R Z7423 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z504,(R (R (R Z4635 u56 56) u103 103) u120 120),Z504,Z504⟩,⟨(R u60 Z1420 60),Z5464,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2273 108),Z6666,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7563 u64 64),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4868 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z5683 u56 56) u103 103) u120 120),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6871,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1169,(R (R (R Z5188 u14 14) u56 56) u120 120),Z1169,Z1169⟩,⟨Z1867,Z6102,Z1867,Z1867⟩,⟨(R u49 Z2682 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z334,(R (R (R Z4298 u56 56) u84 84) u120 120),Z334,Z334⟩,⟨Z1337,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1337,Z1337⟩,⟨(R u45 Z2090 45),Z6390,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2994 u124 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z528,(R (R Z4715 u56 56) u120 120),Z528,Z528⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5517 u56 56) u120 120),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2313 109),Z6758,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3341,Z7661,Z3341,Z3341⟩⟩,⟨⟨Z941,(R (R Z5065 u14 14) u103 103),Z941,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5748 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R (R (R Z6935 u16 16) u70 70) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1195,Z5230,Z1195,Z1195⟩,⟨Z1953,Z6178,Z1953,Z1953⟩,⟨(R Z2757 u56 56),(R Z7331 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z365,(R Z4390 u103 103),Z365,Z365⟩,⟨Z1370,(R (R Z5374 u84 84) u103 103),Z1370,Z1370⟩,⟨(R u108 Z2165 108),Z6470,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u60 Z3054 60),(R (R Z7463 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z568 12),Z4773,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1494 93),(R Z5559 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3433,(R Z7740 u64 64),Z3433,Z3433⟩⟩,⟨⟨Z994,(R (R (R (R Z5084 u14 14) u56 56) u84 84) u120 120),Z994,Z994⟩,⟨Z1756,(R Z5821 u103 103),Z1756,Z1756⟩,⟨(R u49 Z2525 49),(R Z7010 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5123 u14 14) u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z5982,Z1822,Z1822⟩,⟨(R u49 Z2577 49),(R Z7106 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4152 u14 14),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1230,(R Z5277 u103 103),Z1230,Z1230⟩,⟨Z2001,Z6278,Z2001,Z2001⟩,⟨(R (R Z2812 u56 56) u63 63),(R (R Z7407 u16 16) u80 80),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4540 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z5426,Z1406,Z1406⟩,⟨(R u108 Z2217 108),Z6586,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3207 u94 94) u125 125),Z7496,(R (R Z3207 u94 94) u125 125),(R (R Z3207 u94 94) u125 125)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4830 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),Z6840,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3528,(R Z7842 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1142 u70 70) u94 94),(R (R (R Z5161 u14 14) u56 56) u120 120),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R u108 Z1853 108),(R Z6050 u70 70),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2616 113),Z7204,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,(R (R Z4238 u56 56) u120 120),Z309,Z309⟩,⟨Z1304,(R (R Z5319 u84 84) u103 103),Z1304,Z1304⟩,⟨Z2067,(R (R Z6341 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u60 Z2958 60),(R (R Z7429 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4659 u56 56) u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1424,Z5479,Z1424,Z1424⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6694,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨Z3306,(R Z7577 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z894,(R Z4876 u103 103),Z894,Z894⟩,⟨Z1650,(R (R Z5703 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u108 Z2473 108),(R Z6882 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3594⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3873,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1177,(R Z5196 u84 84),Z1177,Z1177⟩,⟨(R u109 Z1905 109),Z6118,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4316,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1348,(R Z5343 u84 84),Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z6410,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,(R (R Z7448 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z554,(R Z4753 u14 14),Z554,Z554⟩,⟨(R u29 Z1470 29),Z5527,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3357,Z7679,Z3357,Z3357⟩⟩,⟨⟨Z962,(R Z5071 u14 14),Z962,Z962⟩,⟨Z1729,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1729,Z1729⟩,⟨(R u113 Z2513 113),(R (R (R Z6940 u16 16) u70 70) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4023,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1199,(R (R Z5243 u56 56) u120 120),Z1199,Z1199⟩,⟨Z1967,Z6194,Z1967,Z1967⟩,⟨Z2777,Z7347,Z2777,Z2777⟩⟩,⟨⟨(R Z375 u16 16),Z4415,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1382,(R (R Z5382 u84 84) u103 103),Z1382,Z1382⟩,⟨(R u108 Z2173 108),Z6498,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4782,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1502 29),(R (R Z5568 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z6801,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3460,Z7754,Z3460,Z3460⟩⟩,⟨⟨Z998,(R Z5091 u14 14),Z998,Z998⟩,⟨Z1761,(R (R Z5839 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u49 Z2530 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,(R (R (R Z5134 u14 14) u56 56) u120 120),Z1091,Z1091⟩,⟨Z1830,Z5998,Z1830,Z1830⟩,⟨(R u49 Z2588 49),(R Z7166 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4168 u14 14),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5286 u103 103),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2032,(R (R Z6298 u16 16) u80 80),Z2032,Z2032⟩,⟨Z2893,(R (R Z7411 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z455,Z4584,Z455,Z455⟩,⟨Z1410,Z5436,Z1410,Z1410⟩,⟨(R u108 Z2222 108),Z6606,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u127 Z3243 127),Z7516,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R Z771 u80 80),Z4838,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5657,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2421 109),Z6848,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R (R (R Z5168 u14 14) u56 56) u103 103) u120 120),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1857,(R Z6066 u70 70),Z1857,Z1857⟩,⟨(R u60 Z2637 60),Z7245,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z320,Z4248,Z320,Z320⟩,⟨Z1321,(R Z5327 u84 84),Z1321,Z1321⟩,⟨(R (R Z2077 u103 103) u120 120),Z6350,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2978,(R (R (R Z7433 u16 16) u64 64) u80 80),Z2978,Z2978⟩⟩,⟨⟨Z512,(R (R Z4679 u56 56) u120 120),Z512,Z512⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5489,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2298 45),(R Z6722 u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,Z7606,Z3319,Z3319⟩⟩,⟨⟨Z926,(R (R Z4890 u56 56) u120 120),Z926,Z926⟩,⟨(R (R Z1656 u80 80) u94 94),Z5723,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u49 Z2491 49),(R (R Z6900 u64 64) u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,(R (R (R Z5204 u56 56) u84 84) u120 120),Z1181,Z1181⟩,⟨Z1930,Z6134,Z1930,Z1930⟩,⟨Z2734,(R (R Z7305 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z352 u103 103),(R Z4340 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1355 u94 94),(R (R Z5355 u84 84) u103 103),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2144,Z6430,Z2144,Z2144⟩,⟨(R Z3025 u63 63),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z558,(R Z4757 u14 14),Z558,Z558⟩,⟨(R u29 Z1474 29),Z5537,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,Z7699,Z3375,Z3375⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z5076 u14 14) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1735,(R Z5789 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2517 113),(R (R (R Z6944 u16 16) u70 70) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4035 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1203,Z5253,Z1203,Z1203⟩,⟨(R Z1974 u70 70),Z6218,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R Z2781 u120 120),Z7372,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z385,Z4444,Z385,Z385⟩,⟨Z1388,(R (R (R (R Z5393 u56 56) u84 84) u103 103) u120 120),Z1388,Z1388⟩,⟨(R u108 Z2177 108),Z6526,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z618,(R Z4788 u84 84),Z618,Z618⟩,⟨(R u29 Z1509 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2362 109),Z6807,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3467,Z7771,Z3467,Z3467⟩⟩,⟨⟨Z1002,(R Z5097 u14 14),Z1002,Z1002⟩,⟨Z1770,(R (R Z5853 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1111,(R (R (R Z5144 u14 14) u56 56) u120 120),Z1111,Z1111⟩,⟨Z1845,Z6018,Z1845,Z1845⟩,⟨(R u113 Z2602 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4176 u14 14) u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5294 u56 56) u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2039,(R (R Z6314 u16 16) u80 80),Z2039,Z2039⟩,⟨(R u113 Z2928 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z492,(R (R Z4607 u56 56) u120 120),Z492,Z492⟩,⟨Z1415,(R (R Z5450 u56 56) u120 120),Z1415,Z1415⟩,⟨Z2235,Z6622,Z2235,Z2235⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7552,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z776,Z4850,Z776,Z776⟩,⟨(R Z1628 u64 64),(R Z5672 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6857,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3856,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1155,(R (R (R Z5179 u14 14) u56 56) u120 120),Z1155,Z1155⟩,⟨(R u108 Z1861 108),(R Z6086 u70 70),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7271 u64 64),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z328,(R Z4275 u84 84),Z328,Z328⟩,⟨Z1330,(R Z5331 u84 84),Z1330,Z1330⟩,⟨(R Z2082 u120 120),Z6366,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2990,(R (R Z7438 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4694 u56 56) u120 120),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5501,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2303 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3331,(R Z7622 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z932 u84 84),(R Z5058 u14 14),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5734 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6927 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3980 u14 14),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1190,(R (R Z5218 u56 56) u120 120),Z1190,Z1190⟩,⟨Z1940,Z6154,Z1940,Z1940⟩,⟨Z2753,Z7314,Z2753,Z2753⟩⟩,⟨⟨Z357,(R (R Z4354 u56 56) u120 120),Z357,Z357⟩,⟨Z1360,(R Z5367 u84 84),Z1360,Z1360⟩,⟨(R Z2159 u44 44),Z6450,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3043 127),(R (R Z7457 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4766 u14 14),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5551 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3390,Z7718,Z3390,Z3390⟩⟩,⟨⟨Z990,(R (R (R Z5080 u14 14) u84 84) u103 103),Z990,Z990⟩,⟨Z1750,Z5800,Z1750,Z1750⟩,⟨(R u113 Z2521 113),(R Z6963 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3680⟩⟩,⟨⟨⟨Z157,(R Z4124 u14 14),Z157,Z157⟩,⟨Z1209,(R Z5260 u103 103),Z1209,Z1209⟩,⟨Z1984,Z6238,Z1984,Z1984⟩,⟨Z2785,(R (R Z7398 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4487,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1392,(R Z5403 u84 84),Z1392,Z1392⟩,⟨Z2182,Z6550,Z2182,Z2182⟩,⟨(R Z3181 u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4795 u56 56) u84 84) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5617 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2381,(R Z6817 u64 64),Z2381,Z2381⟩,⟨Z3495,Z7803,Z3495,Z3495⟩⟩,⟨⟨Z1006,(R Z5103 u14 14),Z1006,Z1006⟩,⟨(R Z1812 u103 103),Z5947,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32039 ok32039)
