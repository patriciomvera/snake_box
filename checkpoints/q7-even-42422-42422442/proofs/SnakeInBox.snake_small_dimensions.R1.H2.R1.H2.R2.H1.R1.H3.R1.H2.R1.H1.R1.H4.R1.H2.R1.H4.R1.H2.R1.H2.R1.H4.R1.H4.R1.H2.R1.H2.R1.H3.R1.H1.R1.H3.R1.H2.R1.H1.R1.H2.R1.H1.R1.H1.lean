import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s40013 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1040507) (lf 828752501322055700) (lf 57349)) (node (lf 1433647) (lf 13691805772) (lf 8707908146763358076998) (lf 1433647)) (node (lf 8560262142083443769540) (lf 136355548954736) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693637) (lf 138005219508342) (lf 7315693637) (lf 7315693637))) (node (node (lf 7305658333200028598407) (lf 3375385) (lf 972874286602321942) (lf 7305658333200028598407)) (node (lf 101716973625493) (lf 117660831105102) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535523123217) (lf 8855337970971087274030) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040960235) (lf 828740405888663560) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023080250851340) (lf 3457353) (lf 9076770951952484466724) (lf 1225023080250851340)) (node (lf 1466539) (lf 900819985864507408) (lf 1466539) (lf 1466539)) (node (lf 119311441748167) (lf 8855446071655795523656) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203773452463) (lf 108860778528776) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88255274414894044026257412) (lf 3408249) (lf 1108004267401068632) (lf 88255274414894044026257412)) (node (lf 1026932878649893058) (lf 131953073193006) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2056395) (lf 1130531059214909452) (lf 2056395) (lf 2056395)) (node (lf 2023543) (lf 1044936278015803404) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 1139548161054572732) (lf 1044931880506163220) (lf 1335435)) (node (lf 96218744414351) (lf 16643981379) (lf 8781713147352444665944) (lf 96218744414351)) (node (lf 51132727140421) (lf 900819985864507432) (lf 51132727140421) (lf 51132727140421)) (node (lf 1892455) (lf 1130534361507938372) (lf 1892455) (lf 1892455))) (node (node (lf 13422895238) (lf 3326247) (lf 8707836062781040951318) (lf 13422895238)) (node (lf 11437512780695877238806) (lf 327696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 101553901350691461298487312) (lf 9298023803242437673012) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129722466349) (lf 828744803935240200) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 434197) (lf 3375445) (lf 1062946280223637542) (lf 434197)) (node (lf 16980091053) (lf 1117004865827602448) (lf 16980091053) (lf 16980091053)) (node (lf 9076798002144061472918) (lf 1080987063388209230) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507192107217) (lf 134149546344456) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 127005875364007) (lf 3441023) (lf 13154844740) (lf 127005875364007)) (node (lf 963880284776317062) (lf 109963377180726) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523620447) (lf 1130494775867523092) (lf 8523620447) (lf 8523620447)) (node (lf 136905775538359) (lf 118756651761676) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 9463472261) (lf 3162371) (lf 8560181044298291658772) (lf 9463472261)) (node (lf 105564995961004) (lf 13086867496) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912724033677) (lf 1008918473160097832) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911047) (lf 1130531064315183192) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217707533) (lf 3522869) (lf 101166882258980) (lf 42334217707533)) (node (lf 7010591510958326464662) (lf 98959536488464) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7718232147) (lf 9298059833138968330294) (lf 7718232147) (lf 7718232147)) (node (lf 139104396091565) (lf 101166882029576) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870385950048390) (lf 3375457) (lf 8707908129171172032550) (lf 963870385950048390)) (node (lf 1564847) (lf 12214255656) (lf 1564847) (lf 1564847)) (node (lf 6510288969) (lf 1130484879457419272) (lf 6510288969) (lf 6510288969)) (node (lf 7986896979) (lf 9002677717688710758412) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154468875) (lf 5234778128) (lf 1071984267011932264) (lf 3154468875)) (node (lf 57729796874309) (lf 138551351017536) (lf 57729796874309) (lf 57729796874309)) (node (lf 1585320401457315920) (lf 1130511268676403222) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9372063017957968232630) (lf 7969732108252646506510) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1543626759) (lf 3326217) (lf 6125057705276382412822) (lf 1543626759)) (node (lf 1482805) (lf 107215269249088) (lf 1482805) (lf 1482805)) (node (lf 44535523106831) (lf 1135043453861691432) (lf 44535523106831) (lf 44535523106831)) (node (lf 108807751488355205487591464) (lf 1130537662861443182) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 43433863553039) (lf 3506497) (lf 8707745998485074772004) (lf 43433863553039)) (node (lf 499763) (lf 1144008871808172048) (lf 499763) (lf 499763)) (node (lf 12544308436063285182484) (lf 9372080996614564446262) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 69826572574799) (lf 1071957875511640072) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1826959) (lf 3342697) (lf 1044942877501489220) (lf 1826959)) (node (lf 565315) (lf 112161729380396) (lf 565315) (lf 565315)) (node (lf 761883) (lf 1130537656016338952) (lf 761883) (lf 761883)) (node (lf 8121131061) (lf 8707601870102859120652) (lf 8121131061) (lf 8121131061))) (node (node (lf 95119232770189) (lf 13087653934) (lf 8560262135479863541828) (lf 95119232770189)) (node (lf 119311039013063) (lf 139651667968076) (lf 119311039013063) (lf 119311039013063)) (node (lf 1876131) (lf 1130511269750145062) (lf 1876131) (lf 1876131)) (node (lf 136905775554745) (lf 1071957875914293262) (lf 136905775554745) (lf 136905775554745))))) (node (node (node (node (lf 155659) (lf 2056427) (lf 8560027921910960783380) (lf 155659)) (node (lf 11142328842320922066958) (lf 14362001443) (lf 8560262142076933308496) (lf 11142328842320922066958)) (node (lf 8560262142083443769480) (lf 139654620758136) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6778560549) (lf 138003206307928) (lf 6778560549) (lf 6778560549))) (node (node (lf 4899020807) (lf 3490073) (lf 891813891356016662) (lf 4899020807)) (node (lf 6936804533563976614036) (lf 138551552344142) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750395977) (lf 1116988373153202222) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943787) (lf 78074452492296) (lf 16040943787) (lf 16040943787))) (node (node (lf 82814444134824463330082835) (lf 3490125) (lf 9076843009546522525732) (lf 82814444134824463330082835)) (node (lf 1548349) (lf 1116992771199516688) (lf 1548349) (lf 1548349)) (node (lf 135804250415303) (lf 9372081006510169096264) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144046262788374702) (lf 8781587002582412951560) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 810742502000967812) (lf 3187075) (lf 1071986465498316908) (lf 810742502000967812)) (node (lf 1026932878448541828) (lf 100067638165556) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510321741) (lf 9395462156) (lf 6510321741) (lf 6510321741)) (node (lf 69827109511271) (lf 7969876222341210996748) (lf 69827109511271) (lf 69827109511271)))) (node (node (node (lf 7158066364012550996100) (lf 69826975227999) (lf 936849887495585812) (lf 7158066364012550996100)) (node (lf 131404458746023) (lf 16913031292) (lf 134154915053656) (lf 131404458746023)) (node (lf 59928551661581) (lf 1008906378532012072) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274535) (lf 13154345028) (lf 7047274535) (lf 7047274535))) (node (node (lf 80396297311661228071944203) (lf 3391789) (lf 129752439291926) (lf 80396297311661228071944203)) (node (lf 105015777091751) (lf 12214255632) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178579145) (lf 9371864822732938641460) (lf 132505178579145) (lf 132505178579145)) (node (lf 110016824881924623630630988) (lf 82472499068936) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 98966046916740) (lf 3539285) (lf 936849888703545382) (lf 98966046916740)) (node (lf 4362592303) (lf 136347495546896) (lf 4362592303) (lf 4362592303)) (node (lf 8120901719) (lf 9371954913417183887446) (lf 8120901719) (lf 8120901719)) (node (lf 132507191877809) (lf 828740406157099020) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1035923583015338118) (lf 1335363) (lf 1071965575314260038) (lf 1035923583015338118)) (node (lf 1646665) (lf 123157516910646) (lf 1646665) (lf 1646665)) (node (lf 15101321431) (lf 1130512368053829652) (lf 15101321431) (lf 15101321431)) (node (lf 136905775440087) (lf 129751768203276) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 10000375941) (lf 3293443) (lf 8707800032884510294036) (lf 10000375941)) (node (lf 131954281685164) (lf 136347495456808) (lf 131954281685164) (lf 131954281685164)) (node (lf 130306960629957) (lf 1144026463994478632) (lf 130306960629957) (lf 130306960629957)) (node (lf 15503777959) (lf 1130538760896692312) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835723) (lf 3473719) (lf 882806693040783396) (lf 112711552835723)) (node (lf 9076653869361651826838) (lf 112155286634512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16309182611) (lf 9371864823832450269238) (lf 16309182611) (lf 16309182611)) (node (lf 130307497500845) (lf 972874285662797832) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5972860937) (lf 3490145) (lf 108864000622662) (lf 5972860937)) (node (lf 175926223028284) (lf 639016) (lf 175926223028284) (lf 175926223028284)) (node (lf 136904298930391) (lf 138000521560072) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577880275) (lf 6124994649384040972300) (lf 16577880275) (lf 16577880275))) (node (node (lf 15772000427) (lf 131954482479120) (lf 15973417070) (lf 15772000427)) (node (lf 57729259970569) (lf 117661166649416) (lf 57729259970569) (lf 57729259970569)) (node (lf 15101321425) (lf 1130537656955863062) (lf 15101321425) (lf 15101321425)) (node (lf 2039929) (lf 90169483231246) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4764917767) (lf 3244301) (lf 7969732112650693017622) (lf 4764917767)) (node (lf 11363716799950764785684) (lf 109956397858883) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 61028197523471) (lf 864785691690139692) (lf 61028197523471) (lf 61028197523471)) (node (lf 136904835915977) (lf 16846323828) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81605370723237347941498886) (lf 3195205) (lf 107763145932836) (lf 81605370723237347941498886)) (node (lf 516147) (lf 95662746484752) (lf 516147) (lf 516147)) (node (lf 48934106488855) (lf 1008911876090347584) (lf 48934106488855) (lf 48934106488855)) (node (lf 61030076637231) (lf 7305793433487435923464) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1335331) (lf 3211631) (lf 972886382975057990) (lf 1335331)) (node (lf 1614019) (lf 131952938975276) (lf 1614019) (lf 1614019)) (node (lf 680011) (lf 1130481581190922252) (lf 680011) (lf 680011)) (node (lf 136905641320629) (lf 90169349013516) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 130304007577765) (lf 12215148598) (lf 8707908145663846449220) (lf 130304007577765)) (node (lf 119310502125705) (lf 16643981390) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892515) (lf 1130533259983028262) (lf 1892515) (lf 1892515)) (node (lf 136905641238745) (lf 7969930266636251168782) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1204357) (lf 14020088513050675347548) (lf 792724803814735892) (lf 1204357)) (node (lf 97318524510351) (lf 15033720928) (lf 8707908152260916215888) (lf 97318524510351)) (node (lf 15772262603) (lf 1008901980485435432) (lf 15772262603) (lf 15772262603)) (node (lf 15638241445) (lf 138005085356148) (lf 15638241445) (lf 15638241445))) (node (node (lf 4899086345) (lf 3227941) (lf 1098979474215436310) (lf 4899086345)) (node (lf 9002857884217955877012) (lf 1117010363385823299) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843418129) (lf 9298167915131978907694) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727060930667) (lf 7305577260705321746440) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013723795) (lf 3440975) (lf 130852890460196) (lf 12013723795)) (node (lf 4094074925) (lf 1116998268757737488) (lf 4094074925) (lf 4094074925)) (node (lf 118211661586583) (lf 1117004865827618892) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856946281) (lf 8707836055084459556872) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8412526040113556504708) (lf 3416479) (lf 15973351534) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 12080234548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389369933) (lf 1130531059349127182) (lf 8389369933) (lf 8389369933)) (node (lf 66528440148023) (lf 108861046964236) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 2483101701) (lf 14093884496544365527102) (lf 1098979474081218580) (lf 2483101701)) (node (lf 8781442908838841073806) (lf 107213926793256) (lf 130857453863016) (lf 8781442908838841073806)) (node (lf 100344827939107644646129676) (lf 109956397858856) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798663) (lf 1130538759688732742) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 3408175) (lf 792724804888477732) (lf 11476787339)) (node (lf 135802102669479) (lf 638992) (lf 135802102669479) (lf 135802102669479)) (node (lf 131955422757064) (lf 8265105214304626065460) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057873069) (lf 8707601867903835865096) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5838659603) (lf 3490135) (lf 12349390886) (lf 5838659603)) (node (lf 8523341871) (lf 1135039055815114768) (lf 8523341871) (lf 8523341871)) (node (lf 66526426882121) (lf 9372063005305799114848) (lf 66526426882121) (lf 66526426882121)) (node (lf 132506789224625) (lf 6124985642184786214924) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 57727112241189) (lf 1597456) (lf 1044949475108126800) (lf 57727112241189)) (node (lf 40136939708425) (lf 139650191573046) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827031) (lf 1130531059751780372) (lf 1827031) (lf 1827031)) (node (lf 140204310421687) (lf 81373390077966) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 8707836061681529323540) (lf 13221666949)) (node (lf 3691405331) (lf 918841537910636588) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898132676) (lf 139646433083432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642313) (lf 1130533264412213352) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918828891447050372) (lf 3391803) (lf 1062950678135930916) (lf 918828891447050372)) (node (lf 136902151184567) (lf 138546786926608) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852417045) (lf 8855401025763917086774) (lf 7852417045) (lf 7852417045)) (node (lf 8855504637150434525356) (lf 1107982274484158472) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 153937533648904) (lf 3195235) (lf 129754721550444) (lf 153937533648904)) (node (lf 21475369022) (lf 16643981352) (lf 21475369022) (lf 21475369022)) (node (lf 136354476007638) (lf 891787497707888648) (lf 136354476007638) (lf 136354476007638)) (node (lf 2007157) (lf 82472767504396) (lf 2007157) (lf 2007157))) (node (node (lf 8633859947400709554314) (lf 327715) (lf 7969885260326791331908) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 138551887888456) (lf 57730333745161) (lf 57730333745161)) (node (lf 1013431976714764496) (lf 138000521789476) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 66528306077785) (lf 8560036925811680657422) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 11208302727) (lf 3244303) (lf 9002749780780306956310) (lf 11208302727)) (node (lf 101716973740181) (lf 1117002666804314179) (lf 101716973740181) (lf 101716973740181)) (node (lf 100949364644899552838074382) (lf 8855446056262632734764) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905372803273) (lf 828739306377019400) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11745222791) (lf 3162439) (lf 8781541981979301953572) (lf 11745222791)) (node (lf 94905178124558540946620442) (lf 1144009971319816208) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 65427317907527) (lf 918844280381472840) (lf 65427317907527) (lf 65427317907527)) (node (lf 110621361578709332567834670) (lf 8707745983091911983112) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1351843) (lf 3408241) (lf 13288996934) (lf 1351843)) (node (lf 1613893) (lf 98967723868206) (lf 1613893) (lf 1613893)) (node (lf 1810643) (lf 1130493675819008012) (lf 1810643) (lf 1810643)) (node (lf 136905641205941) (lf 91268860657676) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 130304812884133) (lf 12885450816) (lf 7969930297422576746566) (lf 130304812884133)) (node (lf 114912455598217) (lf 131955757547606) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 138001864065092) (lf 1990819) (lf 1990819)) (node (lf 1121531563521933528) (lf 118756785979406) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1204359) (lf 114852565098911132447113276) (lf 882802293920530452) (lf 1204359)) (node (lf 131403519221927) (lf 16107462768) (lf 134154378182736) (lf 131403519221927)) (node (lf 1679437) (lf 1008905279020367912) (lf 1679437) (lf 1679437)) (node (lf 16443547845) (lf 972885277557686299) (lf 16443547845) (lf 16443547845))) (node (node (lf 9195012228) (lf 3211559) (lf 107762206408726) (lf 9195012228)) (node (lf 65424633159703) (lf 1117024662070427760) (lf 65424633159703) (lf 65424633159703)) (node (lf 62128917192721) (lf 9372080992216517935150) (lf 62128917192721) (lf 62128917192721)) (node (lf 59930564993069) (lf 8707529810309797806088) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1220629) (lf 3211601) (lf 891809494383247398) (lf 1220629)) (node (lf 12953559213) (lf 1117002666804314128) (lf 12953559213) (lf 12953559213)) (node (lf 9076798002144061571270) (lf 8855446073854818779212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1657386792662171728) (lf 127552476479496) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 88859811084653856798556166) (lf 3539325) (lf 936856486981271620) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 136351522422836) (lf 118210990497927) (lf 118210990497927)) (node (lf 138553499295948) (lf 1130538755930636302) (lf 138553499295948) (lf 138553499295948)) (node (lf 69826975031351) (lf 114358605185036) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630618117) (lf 1148555360443678910) (lf 7969876226739257507860) (lf 4630618117)) (node (lf 106114751783085) (lf 109955995164712) (lf 135255768875116) (lf 106114751783085)) (node (lf 130305886871749) (lf 1135017065582231592) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577798375) (lf 1130537660848177232) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3375413) (lf 7969741127546529169444) (lf 1155085)) (node (lf 135801968418967) (lf 16643981328) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728595) (lf 9372080995515052818484) (lf 1728595) (lf 1728595)) (node (lf 139104396091621) (lf 7674593206973476683784) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429642899) (lf 3473755) (lf 114360350015526) (lf 14429642899)) (node (lf 17114341567) (lf 1144052852273938448) (lf 17114341567) (lf 17114341567)) (node (lf 794713) (lf 138005084799003) (lf 794713) (lf 794713)) (node (lf 1085498367919390896) (lf 7674512144379207122956) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1333122667058069512) (lf 109955995164688) (lf 13960151120) (lf 1333122667058069512)) (node (lf 57730333745223) (lf 117660629778496) (lf 57730333745223) (lf 57730333745223)) (node (lf 12986944728738600517712) (lf 9932333076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310192311) (lf 792723703900438542) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 127553281785876) (lf 1006706695)) (node (lf 12282388627) (lf 100060793167926) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 1135030259721961512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 108807751488355205487820872) (lf 16846225512) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1171471) (lf 3375425) (lf 12349374500) (lf 1171471)) (node (lf 136351858475188) (lf 94563234840592) (lf 136351858475188) (lf 136351858475188)) (node (lf 7852302357) (lf 9298167919530025418806) (lf 7852302357) (lf 7852302357)) (node (lf 1957999) (lf 936849886690279432) (lf 1957999) (lf 1957999))) (node (node (lf 1237135) (lf 3178857) (lf 1507504) (lf 1237135)) (node (lf 12953559225) (lf 98967589650476) (lf 12953559225) (lf 12953559225)) (node (lf 778333) (lf 1130522262853320712) (lf 778333) (lf 778333)) (node (lf 68727329415221) (lf 7231862344203410636812) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11068532865973856059404) (lf 11543273516) (lf 7969930296323065118788) (lf 11068532865973856059404)) (node (lf 114912455614661) (lf 123158993305676) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892581) (lf 16845668388) (lf 1892581) (lf 1892581)) (node (lf 1693419988264484952) (lf 1044931880103510030) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 13355835527) (lf 3457297) (lf 91269531746326) (lf 13355835527)) (node (lf 134702322573461) (lf 112155421147171) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843434573) (lf 8264961095818015064110) (lf 62127843434573) (lf 62127843434573)) (node (lf 1117020816129425608) (lf 5460875831733246869512) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 44531361898505) (lf 3293511) (lf 114360215797796) (lf 44531361898505)) (node (lf 2056381) (lf 1116991671687872528) (lf 2056381) (lf 2056381)) (node (lf 103367511432038939215151126) (lf 1080973869248528456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203907735783) (lf 7969885227341442498568) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1351717) (lf 3252619) (lf 1107999869354557520) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 112161863598126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827019) (lf 1130511268005314572) (lf 1827019) (lf 1827019)) (node (lf 1135043461982863540) (lf 1098975075497836556) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 8707655931444491223180) (lf 13422362691) (lf 8560262136579375169606) (lf 8707655931444491223180)) (node (lf 128107668971721) (lf 131956428636256) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852597349) (lf 138004279984232) (lf 7852597349) (lf 7852597349)) (node (lf 1121531562716496056) (lf 792716007721582612) (lf 1121531562716496056) (lf 1121531562716496056)))))) (node (node (node (node (node (lf 155653) (lf 2072827) (lf 7231862348601457147924) (lf 155653)) (node (lf 61026049777679) (lf 1335374) (lf 127556637229126) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 138554572243056) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693605) (lf 2056368) (lf 7315693605) (lf 7315693605))) (node (node (lf 1122313) (lf 3408153) (lf 1107982275423682582) (lf 1122313)) (node (lf 134702591025317) (lf 131954482479182) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192783) (lf 9371846805035894243374) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726091) (lf 8559928836122088685576) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080250851336) (lf 3539273) (lf 118758262374436) (lf 1225023080250851336)) (node (lf 2056371) (lf 918834384642424848) (lf 2056371) (lf 2056371)) (node (lf 119311441748119) (lf 9150593976835685220424) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144046262788374758) (lf 7969930263337716285448) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 99517413499013) (lf 3424633) (lf 14496956504) (lf 99517413499013)) (node (lf 918844288368394372) (lf 136351119769646) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1126021967398977738) (lf 1130533258238197772) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69827109511283) (lf 1062950676525318156) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 1597579) (lf 1139548160517701820) (lf 11812372500) (lf 1597579)) (node (lf 131403384971431) (lf 16644595832) (lf 9003074076237361938520) (lf 131403384971431)) (node (lf 59928820162629) (lf 918834384642424872) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449944167) (lf 1130537660042870852) (lf 7449944167) (lf 7449944167))) (node (node (lf 13422895236) (lf 3457321) (lf 118757322850326) (lf 13422895236)) (node (lf 11437512784544503480342) (lf 11543085072) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 101553901350691461298454544) (lf 9371810779537410097204) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 68726792429645) (lf 7674521149379438624776) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 98966046916740) (lf 3391829) (lf 1071953479478394918) (lf 98966046916740)) (node (lf 1135012671898681516) (lf 1135019264605519888) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 9076798001593970114710) (lf 1144037459110920270) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192107185) (lf 135249057988616) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 127005875298439) (lf 3473791) (lf 936857586492899398) (lf 127005875298439)) (node (lf 1035937878814244998) (lf 112162400469046) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6376054863) (lf 138000521658388) (lf 6376054863) (lf 6376054863)) (node (lf 140204444672231) (lf 8707908114877520871436) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 108861583835156) (lf 10000343173)) (node (lf 131953275027628) (lf 117660831105064) (lf 131953275027628) (lf 131953275027628)) (node (lf 130306960662733) (lf 1080976068271767592) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040911015) (lf 1130533263338471512) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797105876965343236) (lf 3359031) (lf 972874287541846052) (lf 9887797105876965343236)) (node (lf 9076653869361651925158) (lf 100059182333968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839151123) (lf 9371846809433940754486) (lf 5839151123) (lf 5839151123)) (node (lf 132507057627309) (lf 882802293115224072) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1543675913) (lf 3408225) (lf 127554489745446) (lf 1543675913)) (node (lf 17114325167) (lf 12885426216) (lf 17114325167) (lf 17114325167)) (node (lf 8120967257) (lf 1130485978969063432) (lf 8120967257) (lf 8120967257)) (node (lf 16577896691) (lf 9076464693983683182604) (lf 16577896691) (lf 16577896691))) (node (node (lf 90068884478223274941366282) (lf 5235040272) (lf 15570763880) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 139650862661696) (lf 44535120437257) (lf 44535120437257)) (node (lf 1585320401323098192) (lf 1130522263792844822) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9150697582724241866934) (lf 8560027918612425900046) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 2617368583) (lf 3358987) (lf 828752501456273430) (lf 2617368583)) (node (lf 64324987297813) (lf 963877535526600768) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028331806735) (lf 1144050653250650152) (lf 61028331806735) (lf 61028331806735)) (node (lf 108807751488355205353373736) (lf 1130538762373087342) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 43433863536651) (lf 3522881) (lf 8781532974780047196196) (lf 43433863536651)) (node (lf 499755) (lf 819750793317302288) (lf 499755) (lf 499755)) (node (lf 12544308438262711091220) (lf 918839882334961728) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 69826572574767) (lf 1098979473275912200) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 122058542596238) (lf 3195245) (lf 1062957276011003972) (lf 122058542596238)) (node (lf 581699) (lf 11543363628) (lf 581699) (lf 581699)) (node (lf 778323) (lf 1130538755527983112) (lf 778323) (lf 778323)) (node (lf 68727329300533) (lf 8781388846397831544844) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 130303739125925) (lf 12080930868) (lf 8707836088069808390212) (lf 130303739125925)) (node (lf 128107132035271) (lf 14362001486) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925351) (lf 1130512369261789222) (lf 1925351) (lf 1925351)) (node (lf 136905775456473) (lf 12349194254) (lf 136905775456473) (lf 136905775456473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2072701) (lf 8707601874500905631764) (lf 77978150488493595035746308)) (node (lf 11142328850567594852366) (lf 14362632278) (lf 8707836094666878156880) (lf 11142328850567594852366)) (node (lf 8560262142083443753096) (lf 139654889193596) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906709733) (lf 138004280049768) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140924421) (lf 3522841) (lf 936849887629803542) (lf 1140924421)) (node (lf 9002857885867424759972) (lf 139646433083459) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 44535388905489) (lf 1135002771931119662) (lf 44535388905489) (lf 44535388905489)) (node (lf 15772246187) (lf 792714907404632072) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 3539277) (lf 127554355527716) (lf 10134659219)) (node (lf 4362575925) (lf 1144014369366392848) (lf 4362575925) (lf 4362575925)) (node (lf 119311441649815) (lf 963882476215320652) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144046262788341934) (lf 9076734907762302648328) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1026919682631049378) (lf 3219847) (lf 1099008063262589036) (lf 1026919682631049378)) (node (lf 1630279) (lf 105565196386356) (lf 1630279) (lf 1630279)) (node (lf 8389402717) (lf 16845471756) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511255) (lf 8560172032700990390284) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 1089541) (lf 14093884496544902529118) (lf 1044936278552674324) (lf 1089541)) (node (lf 131403384938639) (lf 17046986878) (lf 135254426697816) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 1080963973643681832) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986864231) (lf 16845930564) (lf 7986864231) (lf 7986864231))) (node (node (lf 9597722763) (lf 3457325) (lf 130851950936086) (lf 9597722763)) (node (lf 105015777091735) (lf 12885426192) (lf 105015777091735) (lf 105015777091735)) (node (lf 132506252353741) (lf 1008905279020580916) (lf 132506252353741) (lf 132506252353741)) (node (lf 110016382146554406048989228) (lf 792723703497785352) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12080816260) (lf 3359063) (lf 972878685722574886) (lf 12080816260)) (node (lf 8523358271) (lf 138546787237904) (lf 8523358271) (lf 8523358271)) (node (lf 729175) (lf 9150666042126304673878) (lf 729175) (lf 729175)) (node (lf 132507057856721) (lf 7969633027961332547596) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1035927981061849222) (lf 131954482479139) (lf 1107994372333289542) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 131953610063926) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114603743) (lf 972858889278283796) (lf 17114603743) (lf 17114603743)) (node (lf 136905775440055) (lf 130851279847436) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 11074117765) (lf 3326211) (lf 8781587009179482718228) (lf 11074117765)) (node (lf 1466419) (lf 138551552344104) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 123151745400872) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870068535266164902) (lf 14496235547) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835717) (lf 3506487) (lf 891813892295540772) (lf 112711552835717)) (node (lf 9076653868811560468630) (lf 5234819088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1089988771729391762) (lf 1008906378532208694) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104127393965) (lf 1044931879700856840) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 153933104447496) (lf 3514795) (lf 114361558761552) (lf 153933104447496)) (node (lf 175926223028284) (lf 14362001448) (lf 175926223028284) (lf 175926223028284)) (node (lf 136903762043081) (lf 138001058430984) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577880243) (lf 792716007184711692) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745452171) (lf 136347495456784) (lf 16376070260) (lf 11745452171)) (node (lf 57730333810761) (lf 123158724870216) (lf 57730333810761) (lf 57730333810761)) (node (lf 15101305049) (lf 10066550806) (lf 15101305049) (lf 15101305049)) (node (lf 66528440393833) (lf 792724803412082702) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4765048839) (lf 3326221) (lf 8560027923010472411158) (lf 4765048839)) (node (lf 11363716796102272647188) (lf 109964249645128) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 100949364644900102929465414) (lf 7527172396562072010796) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803301) (lf 16846340214) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9961593105863934074890) (lf 3227973) (lf 7969885242734605287460) (lf 9961593105863934074890)) (node (lf 516139) (lf 1080959575597105168) (lf 516139) (lf 516139)) (node (lf 65426915254295) (lf 1116998268757852224) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826438291535) (lf 7674728314962298044424) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 303139) (lf 3244399) (lf 1044943977013116998) (lf 303139)) (node (lf 1630403) (lf 136350985551916) (lf 1630403) (lf 1630403)) (node (lf 614427) (lf 666609712476880908) (lf 614427) (lf 614427)) (node (lf 139104664576181) (lf 792724803277864972) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 103915728511117) (lf 12214362166) (lf 127556503011396) (lf 103915728511117)) (node (lf 128106595147913) (lf 16912449614) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990891) (lf 1130537658029604902) (lf 1990891) (lf 1990891)) (node (lf 136905641238713) (lf 9076734911060837531662) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1335429) (lf 14020088513050675347516) (lf 828753600833699860) (lf 1335429)) (node (lf 131403519221931) (lf 15033172035) (lf 127557308317776) (lf 131403519221931)) (node (lf 13758980235) (lf 1116988373152940072) (lf 13758980235) (lf 13758980235)) (node (lf 16443613413) (lf 2056376) (lf 16443613413) (lf 16443613413))) (node (node (lf 40134926016521) (lf 3309861) (lf 1107986673470193686) (lf 40134926016521)) (node (lf 9002857885867424645268) (lf 1117010368419266646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62128917192777) (lf 9371954891426951331886) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722712109) (lf 7674512142180183867400) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 14161207443) (lf 3457359) (lf 134151425392676) (lf 14161207443)) (node (lf 8389107765) (lf 918844280247222288) (lf 8389107765) (lf 8389107765)) (node (lf 135804116164759) (lf 1144026463994495052) (lf 135804116164759) (lf 135804116164759)) (node (lf 62129856946257) (lf 8781623031379431981064) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1368103) (lf 3441021) (lf 16376004724) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 117659824472116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101305037) (lf 1130533258372415502) (lf 15101305037) (lf 15101305037)) (node (lf 69826975260759) (lf 7969930265536739541004) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4630585349) (lf 115457101795695841518534718) (lf 12349243412) (lf 4630585349)) (node (lf 8781505959783715651726) (lf 107214463729704) (lf 134155988795496) (lf 8781505959783715651726)) (node (lf 114912724082885) (lf 963880277192015912) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798631) (lf 13288128539) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 3457327) (lf 828753601907441700) (lf 13624270987)) (node (lf 135802102669463) (lf 14362001424) (lf 135802102669463) (lf 135802102669463)) (node (lf 131956429430988) (lf 8855446060660679245876) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127639757) (lf 90169080578056) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5838659591) (lf 3539287) (lf 108862791794726) (lf 5838659591)) (node (lf 12953575607) (lf 1144046255204073488) (lf 12953575607) (lf 12953575607)) (node (lf 5973401673) (lf 9298276037806919712880) (lf 5973401673) (lf 5973401673)) (node (lf 1085498367919587536) (lf 792714907673067532) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 57727112241161) (lf 13086556176) (lf 1062963873617641552) (lf 57727112241161)) (node (lf 48933703852103) (lf 109964048269376) (lf 48933703852103) (lf 48933703852103)) (node (lf 2089183) (lf 1130533258775068692) (lf 2089183) (lf 2089183)) (node (lf 135805995245751) (lf 6051207674188580175886) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 9002983966861419020308) (lf 13221798021)) (node (lf 12282405043) (lf 900827139535339566) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 1117010363385823272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642281) (lf 1130534363923857512) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112161729912970) (lf 3473723) (lf 1071957877390688292) (lf 112161729912970)) (node (lf 136902151184565) (lf 139646432772112) (lf 136902151184565) (lf 136902151184565)) (node (lf 7852466245) (lf 9150548930943806783542) (lf 7852466245) (lf 7852466245)) (node (lf 9298240007368015970476) (lf 11812274184) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 153937533632520) (lf 3228003) (lf 130854233178222) (lf 153937533632520)) (node (lf 21475369020) (lf 16912449576) (lf 21475369020) (lf 21475369020)) (node (lf 136354006221000) (lf 1130512367248523272) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727597867123) (lf 6125057699778824273932) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1417261) (lf 1335336) (lf 8560181070686570725444) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 139651399532616) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 843877) (lf 1130511269615927332) (lf 843877) (lf 843877)) (node (lf 1693419988264583272) (lf 8781397854696597929998) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 13355786375) (lf 3326223) (lf 9076536757075279380502) (lf 13355786375)) (node (lf 134702591025331) (lf 1117002671837872200) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 8264952088618760306734) (lf 1712209) (lf 1712209)) (node (lf 9150666052579048063176) (lf 8707493781512778776584) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 95667109314694) (lf 3211591) (lf 9002902910864219226148) (lf 95667109314694)) (node (lf 1564861) (lf 864790088797028368) (lf 1564861) (lf 1564861)) (node (lf 65426780905495) (lf 8855355999663247949896) (lf 65426780905495) (lf 65426780905495)) (node (lf 110620845065368920025317422) (lf 8781532959386884407304) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1368227) (lf 3457393) (lf 972891880533196880) (lf 1368227)) (node (lf 5167980613) (lf 100067235512366) (lf 5167980613) (lf 5167980613)) (node (lf 1810635) (lf 1130494775330652172) (lf 1810635) (lf 1810635)) (node (lf 139104664461493) (lf 101166882062348) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 130303739076749) (lf 13087801408) (lf 8560226107782356140102) (lf 130303739076749)) (node (lf 128107668906181) (lf 136353804124246) (lf 128107668906181) (lf 128107668906181)) (node (lf 8929278100447367282850) (lf 138001998282822) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1121531563521933496) (lf 9076842997451894620174) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1335431) (lf 139104664527037) (lf 891809493175287828) (lf 1335431)) (node (lf 105015240155279) (lf 16107044931) (lf 135253889826896) (lf 105015240155279)) (node (lf 44535388921925) (lf 1116991671687872552) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547813) (lf 1130522266879852612) (lf 16443547813) (lf 16443547813))) (node (node (lf 109960357789828) (lf 3227943) (lf 108861718052886) (lf 109960357789828)) (node (lf 11437260579116744491030) (lf 1144046259834699888) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 101553901350691461298487368) (lf 864790089736650804) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 68727060930661) (lf 9002677715489687502856) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3556941843) (lf 3244369) (lf 936845490657034278) (lf 3556941843)) (node (lf 16980123837) (lf 1144024264971190288) (lf 16980123837) (lf 16980123837)) (node (lf 8191327264458147414166) (lf 9372081008709192351820) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1657386792662138960) (lf 9003074032256896827400) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88859811120682653817520134) (lf 3359103) (lf 1044942878038360132) (lf 88859811120682653817520134)) (node (lf 127007083520135) (lf 138550545711156) (lf 127007083520135) (lf 127007083520135)) (node (lf 1826911) (lf 16845488142) (lf 1826911) (lf 1826911)) (node (lf 113038991888536552793096246) (lf 8560262104693537964044) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 2483200005) (lf 1148555360443547838) (lf 8560172037099036901396) (lf 2483200005)) (node (lf 132503030849709) (lf 109964249595944) (lf 135256305746036) (lf 132503030849709)) (node (lf 112713566560397) (lf 1144024264971190312) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257863) (lf 13959299099) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740152582155) (lf 3391797) (lf 8560036937906308562980) (lf 24740152582155)) (node (lf 105015642742935) (lf 16912449552) (lf 105015642742935) (lf 105015642742935)) (node (lf 712787) (lf 7527136373262611120182) (lf 712787) (lf 712787)) (node (lf 132507057823949) (lf 7969741112153366380552) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12282159239) (lf 3490139) (lf 8560262118987189125158) (lf 12282159239)) (node (lf 12819292335) (lf 11543085096) (lf 12819292335) (lf 12819292335)) (node (lf 729161) (lf 2056219) (lf 729161) (lf 729161)) (node (lf 1085498367650955440) (lf 7969660049559096819724) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1400875) (lf 109964249595920) (lf 1098997068683182168) (lf 1400875)) (node (lf 48933166964745) (lf 123158187999296) (lf 48933166964745) (lf 48933166964745)) (node (lf 12986944728738600517712) (lf 9933119508) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 135805189939383) (lf 828752500919402510) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1543577607) (lf 3178761) (lf 129752305074196) (lf 1543577607)) (node (lf 16308953267) (lf 963870381587324982) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 1144037459110920232) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 108807751488355205487820840) (lf 1130534364192292972) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 25839664226315) (lf 3408193) (lf 7305793448880598712356) (lf 25839664226315)) (node (lf 136352328261814) (lf 1080958476085461008) (lf 136352328261814) (lf 136352328261814)) (node (lf 12544308438262711205956) (lf 9371954895824997842998) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 69826572574827) (lf 972878683709308936) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1564823) (lf 3211625) (lf 891820490170613828) (lf 1564823)) (node (lf 12953559217) (lf 100067101294636) (lf 12953559217) (lf 12953559217)) (node (lf 761939) (lf 1130531058946473992) (lf 761939) (lf 761939)) (node (lf 68727597867109) (lf 7305649320498383061004) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 97318390292645) (lf 13087637548) (lf 8560226106682844512324) (lf 97318390292645)) (node (lf 119310502125765) (lf 131955086458956) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925349) (lf 138000521805862) (lf 1925349) (lf 1925349)) (node (lf 1693419988130267224) (lf 11812323342) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 11208417415) (lf 3490065) (lf 101166882144278) (lf 11208417415)) (node (lf 103916265447589) (lf 112163272900684) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535523155985) (lf 9371765740242601426990) (lf 44535523155985) (lf 44535523155985)) (node (lf 1117024664621465800) (lf 6051171642093026263048) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 44531361882121) (lf 3342663) (lf 8560262117887677497380) (lf 44531361882121)) (node (lf 1564851) (lf 1135006070465789968) (lf 1564851) (lf 1564851)) (node (lf 103367511405016791359471638) (lf 1144024264971239496) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192058031) (lf 8560181037701221892104) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29140078370853) (lf 3277175) (lf 13960085584) (lf 29140078370853)) (node (lf 125907840344261) (lf 11677581358) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056415) (lf 1130512367516958732) (lf 2056415) (lf 2056415)) (node (lf 1117027414004498612) (lf 11812306956) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 8707709976289488486540) (lf 13423370312) (lf 8781623065464292442182) (lf 8707709976289488486540)) (node (lf 119311039013001) (lf 136354475212896) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258181) (lf 138004548419692) (lf 7047258181) (lf 7047258181)) (node (lf 1121530463204868280) (lf 7674521155976508391444) (lf 1121530463204868280) (lf 1121530463204868280)))))) (node (node (node (node (node (lf 286725) (lf 2089211) (lf 7305649324896429572116) (lf 286725)) (node (lf 11142112669538808283150) (lf 639043) (lf 129755660517446) (lf 11142112669538808283150)) (node (lf 8560226109437932765320) (lf 139654083887216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564549) (lf 138001864130628) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140924423) (lf 3424537) (lf 11812388886) (lf 1140924423)) (node (lf 134702591025301) (lf 136347495546947) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412305) (lf 918829986730311726) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906726059) (lf 8781289765007005958152) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023080250834952) (lf 3391821) (lf 8707908128071660404772) (lf 1225023080250834952)) (node (lf 2056363) (lf 100060793061392) (lf 2056363) (lf 2056363)) (node (lf 122610110881991) (lf 9298239987019668127816) (lf 122610110881991) (lf 122610110881991)) (node (lf 9372026984762366017710) (lf 8560226073697495678984) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 125906229502117) (lf 3449251) (lf 1062977067220303976) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 138550143057966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810525) (lf 1130537656284774412) (lf 1810525) (lf 1810525)) (node (lf 66528440377431) (lf 1107986672799105036) (lf 66528440377431) (lf 66528440377431)))) (node (node (node (lf 1335443) (lf 9335178535360133824700) (lf 882806691967041556) (lf 1335443)) (node (lf 131403384971407) (lf 16912769148) (lf 129756868477016) (lf 131403384971407)) (node (lf 44535388872717) (lf 100060793061416) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986815079) (lf 1130538759554515012) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739467) (lf 3326251) (lf 8707908120375079010326) (lf 1006739467)) (node (lf 101717107957927) (lf 11677319184) (lf 101717107957927) (lf 101717107957927)) (node (lf 101553901350691461164236816) (lf 900818886755680308) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 59930162339885) (lf 8707538817509052563464) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10000416900) (lf 3424597) (lf 11812519974) (lf 10000416900)) (node (lf 1564735) (lf 117653516173328) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 8855446079352376918102) (lf 1777753) (lf 1777753)) (node (lf 132507192074449) (lf 6051171644292049518604) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 819750800901554310) (lf 3506559) (lf 1044943977549987910) (lf 819750800901554310)) (node (lf 8486466154191170060422) (lf 12214452278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523604055) (lf 138001058529300) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672215) (lf 9003056020057410568204) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 11074084997) (lf 3195139) (lf 7969930269934786052116) (lf 11074084997)) (node (lf 1080969475564880044) (lf 131948911853603) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510062301325) (lf 1117004865827602472) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577781959) (lf 1130534362850115672) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017446539126980612) (lf 3408183) (lf 1044931881579905060) (lf 81000834017446539126980612)) (node (lf 9076653869361651925142) (lf 105557411561488) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309215443) (lf 7896125297933001785398) (lf 16309215443) (lf 16309215443)) (node (lf 139104127590605) (lf 891809492369981448) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5972877333) (lf 3440993) (lf 130853024677926) (lf 5972877333)) (node (lf 2089151) (lf 13422362664) (lf 2089151) (lf 2089151)) (node (lf 8120901705) (lf 1130493675550572552) (lf 8120901705) (lf 8120901705)) (node (lf 16443662547) (lf 81373255860236) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745468587) (lf 13086867472) (lf 15839199340) (lf 11745468587)) (node (lf 57730333745221) (lf 112163608428616) (lf 57730333745221) (lf 57730333745221)) (node (lf 123710025179345) (lf 1130531059885998102) (lf 123710025179345) (lf 123710025179345)) (node (lf 9372063017957162926262) (lf 8781388847497343172622) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 4764852231) (lf 3522827) (lf 7231862349700968775702) (lf 4764852231)) (node (lf 11363464594523139899412) (lf 918844280247222339) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 61028197556295) (lf 9371729710346070769708) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905372803303) (lf 16846274670) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9961448974183116652550) (lf 3547567) (lf 9002893903664964468772) (lf 9961448974183116652550)) (node (lf 499739) (lf 900815587817930768) (lf 499739) (lf 499739)) (node (lf 1761367) (lf 7896125303430559924288) (lf 1761367) (lf 1761367)) (node (lf 62129856700463) (lf 1107986672530669576) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1843393) (lf 3244397) (lf 13154779204) (lf 1843393)) (node (lf 614467) (lf 117659287601196) (lf 614467) (lf 614467)) (node (lf 778315) (lf 9127026696) (lf 778315) (lf 778315)) (node (lf 8389566517) (lf 9002749775282748817420) (lf 8389566517) (lf 8389566517))) (node (node (lf 103915728511141) (lf 12080144436) (lf 8781623064364780814404) (lf 103915728511141)) (node (lf 114912455614601) (lf 15033172046) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990887) (lf 1130522264866586662) (lf 1990887) (lf 1990887)) (node (lf 136905775456441) (lf 107761669537806) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 1106053) (lf 68727329366109) (lf 8781388850795878055956) (lf 1106053)) (node (lf 11142328850567594819598) (lf 14362001475) (lf 8781623070961850581072) (lf 11142328850567594819598)) (node (lf 1663051) (lf 900814488306286632) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 138004548485228) (lf 16443580645) (lf 16443580645))) (node (node (lf 4899020805) (lf 3178789) (lf 1062950677196406806) (lf 4899020805)) (node (lf 9002857885867424759956) (lf 139651063988302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192781) (lf 8265105211006091182126) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224444023324234301610) (lf 828743704423596040) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 3359055) (lf 129753378816036) (lf 12013707411)) (node (lf 4362575917) (lf 105558351282192) (lf 4362575917) (lf 4362575917)) (node (lf 135804250415255) (lf 1008918473160114252) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144045712696983726) (lf 114358336749576) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1026915284114751620) (lf 3375485) (lf 15839133804) (lf 1026915284114751620)) (node (lf 47834058006599) (lf 109963242962996) (lf 47834058006599) (lf 47834058006599)) (node (lf 761933) (lf 1130494775464869902) (lf 761933) (lf 761933)) (node (lf 69827109511223) (lf 107761535320076) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 872488965) (lf 14093884496544902529086) (lf 1062950677062189076) (lf 872488965)) (node (lf 7010555477762724118670) (lf 17046683715) (lf 9003074085033454960744) (lf 7010555477762724118670)) (node (lf 100344237589254090412032012) (lf 1008911876090232872) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927751) (lf 972886377069330459) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 3506477) (lf 134150485868566) (lf 11476770955)) (node (lf 135802505339063) (lf 13422362640) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353737) (lf 1080962874132250676) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104396091627) (lf 828752500516749320) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1237015) (lf 3424599) (lf 1062950678270148646) (lf 1237015)) (node (lf 4228309039) (lf 139646433083408) (lf 4228309039) (lf 4228309039)) (node (lf 66526963769431) (lf 9372026971011221946454) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507057856689) (lf 78074720927756) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8486322024707295297670) (lf 1335312) (lf 13289062470) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 136351656640566) (lf 48933166964805) (lf 48933166964805)) (node (lf 1843423) (lf 972858891627593748) (lf 1843423) (lf 1843423)) (node (lf 136905775308983) (lf 6051198666989325418510) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 114359142055956) (lf 13221601413)) (node (lf 3691421747) (lf 139651063988264) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 131948912164904) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908841) (lf 14496522328) (lf 1908841) (lf 1908841))) (node (node (lf 94567463469188) (lf 3522871) (lf 972878685588357156) (lf 94567463469188)) (node (lf 106115288719541) (lf 131948911853584) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973368901) (lf 1080963973643878454) (lf 5973368901) (lf 5973368901)) (node (lf 9298240007368016167116) (lf 1062946278210371592) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1261056275651919880) (lf 3539297) (lf 118759605272664) (lf 1261056275651919880)) (node (lf 175926223028284) (lf 15033172008) (lf 175926223028284) (lf 175926223028284)) (node (lf 136904298930377) (lf 882780298318929928) (lf 136904298930377) (lf 136904298930377)) (node (lf 16309182643) (lf 7969669056758351577100) (lf 16309182643) (lf 16309182643))) (node (node (lf 15772016811) (lf 138551552344080) (lf 16510287990) (lf 15772016811)) (node (lf 48933703852041) (lf 131954818023496) (lf 48933703852041) (lf 48933703852041)) (node (lf 15101305041) (lf 10067337238) (lf 15101305041) (lf 15101305041)) (node (lf 66528440393817) (lf 828753600431046670) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 9597689991) (lf 3162383) (lf 8707601875600417259542) (lf 9597689991)) (node (lf 11363716799950764670996) (lf 1080973869248479267) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 100948774286038799349235726) (lf 8265060173910305767468) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132506789388489) (lf 5534653800828964536328) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961593105863934074886) (lf 3293509) (lf 8560181053094384680996) (lf 9961593105863934074886)) (node (lf 516123) (lf 1116988373152940048) (lf 516123) (lf 516123)) (node (lf 65426781003847) (lf 9371954901322555981888) (lf 65426781003847) (lf 65426781003847)) (node (lf 61029808201775) (lf 7969876220142187741192) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 319523) (lf 3285391) (lf 1062958375522631750) (lf 319523)) (node (lf 1663171) (lf 138550008840236) (lf 1663171) (lf 1663171)) (node (lf 104576584825608356753915930) (lf 666609718919331852) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028069) (lf 7969741114352389636108) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 130304812916909) (lf 13087719478) (lf 129755526299716) (lf 130304812916909)) (node (lf 119311039013061) (lf 17046683726) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925315) (lf 16845684774) (lf 1925315) (lf 1925315)) (node (lf 136905641107641) (lf 114358739402766) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1597573) (lf 14020088513050675216444) (lf 91269397528596) (lf 1597573)) (node (lf 105015240155303) (lf 15033983072) (lf 129756331606096) (lf 105015240155303)) (node (lf 15772246155) (lf 900818886352863272) (lf 15772246155) (lf 15772246155)) (node (lf 15906676933) (lf 891820483057057819) (lf 15906676933) (lf 15906676933))) (node (node (lf 4899282953) (lf 3326245) (lf 12349259798) (lf 4899282953)) (node (lf 1499191) (lf 1135030262339436640) (lf 1499191) (lf 1499191)) (node (lf 53331750363153) (lf 9298239972726016966702) (lf 53331750363153) (lf 53331750363153)) (node (lf 68726792478797) (lf 7969660047360073564168) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161436819) (lf 3539279) (lf 101166882275366) (lf 14161436819)) (node (lf 8389107757) (lf 109956397858832) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068487) (lf 8265105227498765598796) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129856913489) (lf 118756383326216) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30239724216359) (lf 3473789) (lf 16510222454) (lf 30239724216359)) (node (lf 98531217821735768159698950) (lf 123157382692916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980386013) (lf 1130534357884059662) (lf 16980386013) (lf 16980386013)) (node (lf 69826975260727) (lf 8707800028486463782924) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1409392645) (lf 140204310388927) (lf 7305793440084505690132) (lf 1409392645)) (node (lf 8781505959783715618958) (lf 107214597963816) (lf 135255500439656) (lf 8781505959783715618958)) (node (lf 130306155323595) (lf 1080973869248479272) (lf 130306155323595) (lf 130306155323595)) (node (lf 6912794663) (lf 16845946950) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 3506479) (lf 7231871364596804927524) (lf 13624500363)) (node (lf 100617327796375) (lf 15033171984) (lf 100617327796375) (lf 100617327796375)) (node (lf 131956429430984) (lf 9150593965840568942644) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104127639725) (lf 792724803009429512) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5838921751) (lf 3359067) (lf 8560226090190170095654) (lf 5838921751)) (node (lf 12953575599) (lf 1135043453861691408) (lf 12953575599) (lf 12953575599)) (node (lf 8120901719) (lf 9372063014101892137072) (lf 8120901719) (lf 8120901719)) (node (lf 1085498367919587504) (lf 828743704692031500) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 57727112224777) (lf 100060054863888) (lf 1071971072872398928) (lf 57727112224777)) (node (lf 57729796874311) (lf 112163071557696) (lf 57729796874311) (lf 57729796874311)) (node (lf 1843297) (lf 1130534358286712852) (lf 1843297) (lf 1843297)) (node (lf 140204310323415) (lf 82472901722126) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 118757188632596) (lf 7231862348606289805445)) (node (lf 12148170899) (lf 878307492667850806) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 1144031961552699432) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129453998121) (lf 1130537662458789992) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918828891447050372) (lf 3522875) (lf 1098979475154960420) (lf 918828891447050372)) (node (lf 105565532897460) (lf 783720896249823248) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973254165) (lf 9371909859828724056118) (lf 5973254165) (lf 5973254165)) (node (lf 9298226494919463764140) (lf 882806691161735176) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 221203) (lf 3309923) (lf 134152768061556) (lf 221203)) (node (lf 12953575609) (lf 17046683688) (lf 12953575609) (lf 12953575609)) (node (lf 1117015867454570696) (lf 1130517864806744072) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121131123) (lf 792723703766220812) (lf 8121131123) (lf 8121131123))) (node (node (lf 59926403915789) (lf 1597480) (lf 8781541999571487998020) (lf 59926403915789)) (node (lf 99135754527527676485877768) (lf 13690847308) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 876645) (lf 1130512369127571492) (lf 876645) (lf 876645)) (node (lf 1693419988264583256) (lf 101166882078734) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 10134610055) (lf 3375377) (lf 90170020102166) (lf 10134610055)) (node (lf 99517816152213) (lf 1135017070347386952) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523156041) (lf 819750794927980590) (lf 44535523156041) (lf 44535523156041)) (node (lf 1117024664621465828) (lf 9076428662987640897544) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9346855575561) (lf 3227975) (lf 9076689887159191650340) (lf 9346855575561)) (node (lf 1548467) (lf 900818886352863248) (lf 1548467) (lf 1548467)) (node (lf 103367511432038939215151174) (lf 963880277192065096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203907735787) (lf 107761266884616) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1400995) (lf 3482023) (lf 1044949474571255888) (lf 1400995)) (node (lf 6778626117) (lf 105564793733166) (lf 6778626117) (lf 6778626117)) (node (lf 2056413) (lf 138000521592844) (lf 2056413) (lf 2056413)) (node (lf 1135043461982863588) (lf 936845488912203788) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6936768500368374268044) (lf 13422362659) (lf 8707800060372300988486) (lf 6936768500368374268044)) (node (lf 119310502109321) (lf 138552827412566) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876069) (lf 138002669371472) (lf 1876069) (lf 1876069)) (node (lf 1121531563521802424) (lf 127552879132686) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1597575) (lf 1139548161054703836) (lf 936845489449074708) (lf 1597575)) (node (lf 131404458762415) (lf 16107724912) (lf 8707908156658962727000) (lf 131404458762415)) (node (lf 59928551710789) (lf 1135006070465789992) (lf 59928551710789) (lf 59928551710789)) (node (lf 15369543845) (lf 1130531062973005892) (lf 15369543845) (lf 15369543845))) (node (node (lf 109960357789828) (lf 3260711) (lf 7969930271034297679894) (lf 109960357789828)) (node (lf 11437512784544503578662) (lf 1144050653250650179) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 101553310987325458780586000) (lf 8265006135112823734324) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 68727060930637) (lf 81372987424776) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3556941843) (lf 3293521) (lf 972874287676063782) (lf 3556941843)) (node (lf 12685058221) (lf 112155421147152) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061571222) (lf 1008923970718318670) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1657386792527921232) (lf 129751499767816) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 88859811120685952352403462) (lf 3383707) (lf 1062957276547874884) (lf 88859811120685952352403462)) (node (lf 127008023044231) (lf 139650057355316) (lf 127008023044231) (lf 127008023044231)) (node (lf 6510338135) (lf 1130485979774369812) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672243) (lf 8707836057283482812428) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 4630683653) (lf 1148555359906676926) (lf 107762072190996) (lf 4630683653)) (node (lf 132504104607919) (lf 112155286634531) (lf 132504104607919) (lf 132504104607919)) (node (lf 130305886871693) (lf 112155421147176) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257831) (lf 13959651408) (lf 15638257831) (lf 15638257831))) (node (node (lf 42332338626571) (lf 3424565) (lf 8707610890496253411364) (lf 42332338626571)) (node (lf 135802505322663) (lf 17046683664) (lf 135802505322663) (lf 135802505322663)) (node (lf 942163) (lf 864791189248278582) (lf 942163) (lf 942163)) (node (lf 132507057823917) (lf 8707610875103090622472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14429642887) (lf 3539291) (lf 8707836071577133973542) (lf 14429642887)) (node (lf 1564855) (lf 11677319208) (lf 1564855) (lf 1564855)) (node (lf 991321) (lf 1130480481410842632) (lf 991321) (lf 991321)) (node (lf 1085497268139327664) (lf 8559955859918876213260) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3154485291) (lf 112155286855696) (lf 14497022040) (lf 3154485291)) (node (lf 57729259986953) (lf 131954281152576) (lf 57729259986953) (lf 57729259986953)) (node (lf 1585320401457348696) (lf 16845537300) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372063017957968363734) (lf 7231862345302922264590) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 2617319431) (lf 3211529) (lf 130851816718356) (lf 2617319431)) (node (lf 16308920467) (lf 1116992771199623222) (lf 16308920467) (lf 16308920467)) (node (lf 44535523139655) (lf 1135039055815114792) (lf 44535523139655) (lf 44535523139655)) (node (lf 108807456308923179341512744) (lf 1130537662727225452) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43431850270731) (lf 3440961) (lf 7969876235535350530084) (lf 43431850270731)) (node (lf 136352328261812) (lf 1116987273641295888) (lf 136352328261812) (lf 136352328261812)) (node (lf 12544200349672228290580) (lf 9150666024534118629430) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 62129856929871) (lf 1044936277747367944) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1826967) (lf 3228009) (lf 936856486444400708) (lf 1826967)) (node (lf 12953526449) (lf 105564659515436) (lf 12953526449) (lf 12953526449)) (node (lf 761931) (lf 1130533257969762312) (lf 761931) (lf 761931)) (node (lf 8389599349) (lf 7969732107153134878732) (lf 8389599349) (lf 8389599349))) (node (node (lf 97318390292621) (lf 11678277678) (lf 8707800059272789360708) (lf 97318390292621)) (node (lf 128106595147973) (lf 136353133035596) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990885) (lf 101166210138139) (lf 1990885) (lf 1990885)) (node (lf 136905775554793) (lf 891813890819145742) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13355901063) (lf 3522833) (lf 891809493309505558) (lf 13355901063)) (node (lf 103916265447573) (lf 1135019269370642508) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750412361) (lf 8265006131814288850990) (lf 53331750412361) (lf 53331750412361)) (node (lf 1117024664621449416) (lf 6124958618387998687240) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1224988445433233416) (lf 3375433) (lf 8707836070477622345764) (lf 1224988445433233416)) (node (lf 1564843) (lf 1144013269854748688) (lf 1564843) (lf 1564843)) (node (lf 103367511432038939215052822) (lf 8265105225299742343240) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140203907735727) (lf 8707754990291166740488) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88255274378863047984037892) (lf 3342711) (lf 1044953872617767000) (lf 88255274378863047984037892)) (node (lf 112713432342661) (lf 117659421818926) (lf 112713432342661) (lf 112713432342661)) (node (lf 1728715) (lf 1130517865075179532) (lf 1728715) (lf 1728715)) (node (lf 1135041812513980596) (lf 882806691430170636) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 8707709974640019669132) (lf 13691543628) (lf 9076770970644182138950) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 138553498501216) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258149) (lf 138004682637422) (lf 7047258149) (lf 7047258149)) (node (lf 2056315) (lf 82473304375316) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 90119) (lf 2056435) (lf 7969732111551181389844) (lf 90119)) (node (lf 11142328850567594852390) (lf 1597518) (lf 135253218738246) (lf 11142328850567594852390)) (node (lf 8560262138234951729288) (lf 138555109113976) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564517) (lf 138001998348358) (lf 7852564517) (lf 7852564517))) (node (node (lf 2751537159) (lf 3473689) (lf 882806692101259286) (lf 2751537159)) (node (lf 134702322458773) (lf 136352529055822) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843434513) (lf 1080959575597367342) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943819) (lf 9076437670186895654920) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675923) (lf 3457357) (lf 8781695104366632828964) (lf 1543675923)) (node (lf 1126004373065187498) (lf 1080963973643681808) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 122610110881943) (lf 9372026963314640552008) (lf 122610110881943) (lf 122610110881943)) (node (lf 1080995317913796782) (lf 8707800026287440527368) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 125905692565637) (lf 3539321) (lf 15570698344) (lf 125905692565637)) (node (lf 1026930679425286276) (lf 139649654702126) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 794717) (lf 1130538755796418572) (lf 794717) (lf 794717)) (node (lf 66528440377399) (lf 12349177868) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 1597587) (lf 2089087) (lf 891813891221798932) (lf 1597587)) (node (lf 105015105872015) (lf 16912449603) (lf 130856380121176) (lf 105015105872015)) (node (lf 59928820162573) (lf 963870381587218472) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274567) (lf 13153894427) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033287691) (lf 3375405) (lf 127553416003606) (lf 5033287691)) (node (lf 135802102669491) (lf 12080021520) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085556937) (lf 9371846808334429126708) (lf 123709085556937) (lf 123709085556937)) (node (lf 68726792233005) (lf 9076473698983914684424) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12080816274) (lf 3490133) (lf 891813892429758502) (lf 12080816274)) (node (lf 4362592311) (lf 131948912164880) (lf 4362592311) (lf 4362592311)) (node (lf 6510288983) (lf 9150593984532266614870) (lf 6510288983) (lf 6510288983)) (node (lf 132507192074417) (lf 792711609138135052) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1035927981531652258) (lf 3539327) (lf 1062958376059502662) (lf 1035927981531652258)) (node (lf 1035945575395639430) (lf 117659958689846) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8523604047) (lf 1130511268542185492) (lf 8523604047) (lf 8523604047)) (node (lf 140204444672183) (lf 127552744914956) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 8560226080294565445652) (lf 13221568645)) (node (lf 131954281685166) (lf 131954482479144) (lf 131954281685166) (lf 131954281685166)) (node (lf 130306155323533) (lf 1135019264605519912) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781927) (lf 1130537661385048152) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797121270128132100) (lf 3424567) (lf 11812503588) (lf 9887797121270128132100)) (node (lf 9076626847213796245654) (lf 109955994943504) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430134419) (lf 8855355989767643299894) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590573) (lf 936845488643768328) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5972877321) (lf 3473761) (lf 107764488994884) (lf 5972877321)) (node (lf 1581121) (lf 13690830888) (lf 1581121) (lf 1581121)) (node (lf 123709622509769) (lf 1130494775062216712) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443662515) (lf 6051207673089068548108) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611234443) (lf 117653516083216) (lf 1108016362565845102) (lf 11611234443)) (node (lf 48933166948361) (lf 13422411848) (lf 48933166948361) (lf 48933166948361)) (node (lf 15101321433) (lf 1130533258909286422) (lf 15101321433) (lf 15101321433)) (node (lf 9372058511608756486326) (lf 9002749776382260445198) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617434119) (lf 3178765) (lf 7305649325995941199894) (lf 2617434119)) (node (lf 11363716799950764785700) (lf 918844288233209928) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 43435743043599) (lf 8264952087519248678956) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789404873) (lf 1130538762775740532) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593089371192508422) (lf 3178821) (lf 9076680879959936892964) (lf 9961593089371192508422)) (node (lf 1007677) (lf 918829986595848208) (lf 1007677) (lf 1007677)) (node (lf 65426915254343) (lf 8855355995265201438784) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826438324303) (lf 12349145096) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1835200) (lf 3162479) (lf 936857585956028486) (lf 1835200)) (node (lf 680003) (lf 123156845821996) (lf 680003) (lf 680003)) (node (lf 778267) (lf 16845438984) (lf 778267) (lf 778267)) (node (lf 139104933028083) (lf 9076536751577721241612) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 97318390243469) (lf 13087703092) (lf 118760409858116) (lf 97318390243469)) (node (lf 128107668906183) (lf 16107044942) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892547) (lf 1130531060959739942) (lf 1892547) (lf 1892547)) (node (lf 136905775325369) (lf 108861181181966) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 1138821) (lf 68727329366077) (lf 90169885884436) (lf 1138821)) (node (lf 97318524510375) (lf 14362894422) (lf 118761215164496) (lf 97318524510375)) (node (lf 5302231115) (lf 900815587817930792) (lf 5302231115) (lf 5302231115)) (node (lf 15638241477) (lf 138004682702958) (lf 15638241477) (lf 15638241477))) (node (node (lf 2751602697) (lf 3195173) (lf 1071957876451164182) (lf 2751602697)) (node (lf 9002839869819446395028) (lf 1080981571400237142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395921) (lf 9150593962542034059310) (lf 53331750395921) (lf 53331750395921)) (node (lf 1941613) (lf 7231790284410349322248) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3408207) (lf 9076870031144286797860) (lf 14161191059)) (node (lf 8389140541) (lf 963875879145439248) (lf 8389140541) (lf 8389140541)) (node (lf 135804116164807) (lf 1080976068271784012) (lf 135804116164807) (lf 135804116164807)) (node (lf 1974385) (lf 8560262102494514708488) (lf 1974385) (lf 1974385))) (node (node (lf 1026919682161262724) (lf 3391869) (lf 1108016362028974190) (lf 1026919682161262724)) (node (lf 98530627489893313900199942) (lf 112162266251316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1024093) (lf 1130511268139532302) (lf 1024093) (lf 1024093)) (node (lf 66528440279127) (lf 7969885229540465754124) (lf 66528440279127) (lf 66528440279127)))) (node (node (node (lf 1409359877) (lf 14093884496544902398014) (lf 1071957876316946452) (lf 1409359877)) (node (lf 8781505959783715651750) (lf 17047249022) (lf 129757942218856) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 918844280247222312) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927719) (lf 1130537660177088582) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 3359023) (lf 135249997512726) (lf 13624254603)) (node (lf 101717107859607) (lf 13690830864) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159329734856) (lf 1135006070466002996) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507057873101) (lf 7969732104954111623176) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3691175955) (lf 3473751) (lf 1071957877524906022) (lf 3691175955)) (node (lf 8523341879) (lf 1117024657037197328) (lf 8523341879) (lf 8523341879)) (node (lf 6510288983) (lf 9298276029010826690656) (lf 6510288983) (lf 6510288983)) (node (lf 132507057660081) (lf 6051198665889813790732) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 22542605918217) (lf 548880) (lf 972891881070067792) (lf 22542605918217)) (node (lf 57729259987013) (lf 138550679928886) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114587351) (lf 1130522263658627092) (lf 17114587351) (lf 17114587351)) (node (lf 140204310421719) (lf 828743704826249230) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 8560262109091584475156) (lf 11074183301)) (node (lf 3557187603) (lf 900827139401121836) (lf 3557187603) (lf 3557187603)) (node (lf 130306960629901) (lf 136347495546920) (lf 130306960629901) (lf 130306960629901)) (node (lf 66528037642343) (lf 16846094424) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112159649513604) (lf 3359035) (lf 1044936279626416164) (lf 112159649513604)) (node (lf 136901614297269) (lf 136347495235600) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852417093) (lf 8265105215404137693238) (lf 7852417093) (lf 7852417093)) (node (lf 9298240007368016167084) (lf 1071953477465128968) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 153937533648916) (lf 3162467) (lf 127555698294888) (lf 153937533648916)) (node (lf 175926223028284) (lf 16107044904) (lf 175926223028284) (lf 175926223028284)) (node (lf 123159866687688) (lf 1130511267736879112) (lf 123159866687688) (lf 123159866687688)) (node (lf 9224480056519836713138) (lf 8559964867118130970636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15771984011) (lf 139646432993296) (lf 7674737355146901635140) (lf 15771984011)) (node (lf 57729796874249) (lf 136352864600136) (lf 57729796874249) (lf 57729796874249)) (node (lf 15101272273) (lf 16845553686) (lf 15101272273) (lf 15101272273)) (node (lf 66528440295513) (lf 7674593210272011567118) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 10134560903) (lf 3211535) (lf 8781388851895389683734) (lf 10134560903)) (node (lf 101716973740197) (lf 1080973874818842696) (lf 101716973740197) (lf 101716973740197)) (node (lf 100949364644900102929465358) (lf 1008900880974069804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136904835899593) (lf 792710509358055432) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11745222795) (lf 3342661) (lf 8707755005684329529380) (lf 11745222795)) (node (lf 417835) (lf 1135002771930857488) (lf 417835) (lf 417835)) (node (lf 47834326425623) (lf 9298276011418640646208) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826438094895) (lf 8560172030501967134728) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 352291) (lf 3375473) (lf 1107994371796418630) (lf 352291)) (node (lf 1728707) (lf 139649520484396) (lf 1728707) (lf 1728707)) (node (lf 1827037) (lf 1130484879725854732) (lf 1827037) (lf 1827037)) (node (lf 139104933028021) (lf 8707610877302113878028) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 130304007577741) (lf 12886237248) (lf 130855037943876) (lf 130304007577741)) (node (lf 128107132035269) (lf 123159664394326) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 16845832368) (lf 1990851) (lf 1990851)) (node (lf 136904835801273) (lf 8707836058382994440206) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1138823) (lf 14020088513050138345532) (lf 101166882127892) (lf 1138823)) (node (lf 97318524477583) (lf 16107044899) (lf 130855843250256) (lf 97318524477583)) (node (lf 1053954476615417994) (lf 98961281417256) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676901) (lf 1130512371275055172) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605864921497911300) (lf 3162407) (lf 8560172038198548529174) (lf 79791760605864921497911300)) (node (lf 65424633258023) (lf 1117024657037197347) (lf 65424633258023) (lf 65424633258023)) (node (lf 62127843385361) (lf 9298276001523035996206) (lf 62127843385361) (lf 62127843385361)) (node (lf 68726792478765) (lf 8559955857719852957704) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 945853788350218387) (lf 3178833) (lf 882802295128490022) (lf 945853788350218387)) (node (lf 12953559221) (lf 1080973869248479248) (lf 12953559221) (lf 12953559221)) (node (lf 135804116066455) (lf 8855401037858544992332) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129722695761) (lf 8707908112678497615880) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88858040197222780681601030) (lf 3506557) (lf 891820490707484740) (lf 88858040197222780681601030)) (node (lf 127008023060679) (lf 131953475846196) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980353229) (lf 1130537656418992142) (lf 16980353229) (lf 16980353229)) (node (lf 69826975162455) (lf 9076734909961325903884) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 2483134469) (lf 1148555360443678942) (lf 7674728321559367811092) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 109962102112296) (lf 130857722298476) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 1117002666804314152) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040927463) (lf 1130531063778312272) (lf 16040927463) (lf 16040927463))) (node (node (lf 909820592747806859) (lf 3522863) (lf 7305658340891777351716) (lf 909820592747806859)) (node (lf 135801968418983) (lf 16107044880) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080987069898653896) (lf 9298167918430513791028) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 130307900154029) (lf 828753600028393480) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12282159251) (lf 3391835) (lf 8781587019075087368230) (lf 12282159251)) (node (lf 1581247) (lf 1144050653250650128) (lf 1581247) (lf 1581247)) (node (lf 8120967257) (lf 137998641618964) (lf 8120967257) (lf 8120967257)) (node (lf 8892402629997261095088) (lf 7231790286609372577804) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1333122667058085896) (lf 107215269134352) (lf 1107999869891428432) (lf 1333122667058085896)) (node (lf 44535120453641) (lf 12885540928) (lf 44535120453641) (lf 44535120453641)) (node (lf 53332555800657) (lf 1130537656821645332) (lf 53332555800657) (lf 53332555800657)) (node (lf 140204310323383) (lf 6125057700878335901710) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1105927) (lf 3547567) (lf 8707908119275567382548) (lf 1105927)) (node (lf 16308936883) (lf 900819985864613942) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 1117015860944044072) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66527500509225) (lf 1130538761970434152) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112161729912964) (lf 3350935) (lf 1107986674409717796) (lf 112161729912964)) (node (lf 1116998273120780468) (lf 918828887084204048) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7852466197) (lf 9150593966940080570422) (lf 7852466197) (lf 7852466197)) (node (lf 9298240007367613317292) (lf 891813890416492552) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 221195) (lf 3342691) (lf 135252279689334) (lf 221195)) (node (lf 12953575601) (lf 95669054717996) (lf 12953575601) (lf 12953575601)) (node (lf 136354476007624) (lf 972852292208517128) (lf 136354476007624) (lf 136354476007624)) (node (lf 8389566579) (lf 828752500785184780) (lf 8389566579) (lf 8389566579))) (node (node (lf 11068532865973856059428) (lf 11544059948) (lf 108864805060676) (lf 11068532865973856059428)) (node (lf 99135754527527676485861384) (lf 117661435084876) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 106994141370981130044981282) (lf 1130531060825522212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 13872496543863466164312) (lf 936845489046421518) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11208351879) (lf 3408145) (lf 792724803948953622) (lf 11208351879)) (node (lf 134702322573477) (lf 1144024269602144328) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412365) (lf 7896026214343152943150) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080992019110461640) (lf 76974940848136) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44531361898509) (lf 3260743) (lf 108862657576996) (lf 44531361898509)) (node (lf 1548459) (lf 98961281417232) (lf 1548459) (lf 1548459)) (node (lf 103366625961301253300994070) (lf 1008916274136858696) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192090799) (lf 7674737322161552801800) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1466531) (lf 3162487) (lf 1062963873080770640) (lf 1466531)) (node (lf 5167947781) (lf 109962840309806) (lf 5167947781) (lf 5167947781)) (node (lf 1827027) (lf 138001058463756) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618513076) (lf 972874285931233292) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8707709976289488486564) (lf 13423108168) (lf 114362497499206) (lf 8707709976289488486564)) (node (lf 128106595131529) (lf 139652339056726) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 138003206242392) (lf 7315726437) (lf 7315726437)) (node (lf 9187586568371679461560) (lf 6051207677487115059220) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1204363) (lf 1139548161054703804) (lf 972874286468104212) (lf 1204363)) (node (lf 131403519221903) (lf 16644333688) (lf 127557845188696) (lf 131403519221903)) (node (lf 42336231399437) (lf 1144013269854748712) (lf 42336231399437) (lf 42336231399437)) (node (lf 9003074085041038983332) (lf 1130533261996294212) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 109960357789828) (lf 3309863) (lf 114359276273686) (lf 109960357789828)) (node (lf 11437512784544503578646) (lf 1144052856904466556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 101553901283135817486237712) (lf 9150449850652492824628) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 68727060930605) (lf 792716006916276232) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3556941829) (lf 3342673) (lf 1044931881714122790) (lf 3556941829)) (node (lf 16980091061) (lf 1080976068271767568) (lf 16980091061) (lf 16980091061)) (node (lf 9076770979996205891734) (lf 1080981565829988430) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507192107241) (lf 130851011411976) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100617059360903) (lf 3408255) (lf 1107993272821661764) (lf 100617059360903)) (node (lf 1035945575462789314) (lf 105565330604086) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6510338127) (lf 1130493676355878932) (lf 6510338127) (lf 6510338127)) (node (lf 136905775538391) (lf 9076770938758344933388) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 4630814725) (lf 9408965512754617893054) (lf 7674737328758622568468) (lf 4630814725)) (node (lf 132504104607917) (lf 112163272884264) (lf 132504104607917) (lf 132504104607917)) (node (lf 130306155323589) (lf 963882476215304232) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577847527) (lf 16846028880) (lf 16577847527) (lf 16577847527))) (node (node (lf 42332338626565) (lf 3506485) (lf 91270471270436) (lf 42332338626565)) (node (lf 135801968320663) (lf 95660598951952) (lf 135801968320663) (lf 135801968320663)) (node (lf 679955) (lf 7896107283534492270646) (lf 679955) (lf 679955)) (node (lf 139104396091597) (lf 91268592222216) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14429905047) (lf 3318163) (lf 118758396592166) (lf 14429905047)) (node (lf 17114325175) (lf 12080021544) (lf 17114325175) (lf 17114325175)) (node (lf 66526963769417) (lf 1130481580922486792) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986913395) (lf 8707529812508821061644) (lf 7986913395) (lf 7986913395))) (node (node (lf 3020251147) (lf 112163272884240) (lf 1062977067757174888) (lf 3020251147)) (node (lf 48933703852101) (lf 136352327729216) (lf 48933703852101) (lf 48933703852101)) (node (lf 1585320401457348688) (lf 138001058545686) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957968363702) (lf 7305649321597894688782) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 4764803079) (lf 3293449) (lf 134150351650836) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 918841539252813888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806791) (lf 1144046255204073512) (lf 61028331806791) (lf 61028331806791)) (node (lf 108807751456828358694338600) (lf 16846258284) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 43431850270727) (lf 3473729) (lf 8560172045895129923620) (lf 43431850270727)) (node (lf 516157) (lf 1135001672419213328) (lf 516157) (lf 516157)) (node (lf 12544308438262711205908) (lf 9372026953419035902006) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 69826572574823) (lf 1062950676256882696) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1564815) (lf 3309929) (lf 972885283463430212) (lf 1564815)) (node (lf 869299194305118384) (lf 109962706092076) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1007709) (lf 1130534357481406472) (lf 1007709) (lf 1007709)) (node (lf 68727597867061) (lf 8560027917512914272268) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 130304007577771) (lf 11677491246) (lf 114362363281476) (lf 130304007577771)) (node (lf 110514274869385) (lf 138552156323916) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876163) (lf 138001058676774) (lf 1876163) (lf 1876163)) (node (lf 136905775554777) (lf 936849887092932622) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 13356032135) (lf 3391763) (lf 936845489583292438) (lf 13356032135)) (node (lf 134702859493557) (lf 1144026468625399884) (lf 134702859493557) (lf 134702859493557)) (node (lf 62127843434569) (lf 900815588220796974) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449976939) (lf 792711608869699592) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389073414974177288) (lf 3408201) (lf 8781623046772594769956) (lf 10035389073414974177288)) (node (lf 2056383) (lf 864791188308672528) (lf 2056383) (lf 2056383)) (node (lf 103367511432038389123694614) (lf 8855401035659521736776) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140203773485231) (lf 8781541966586139164680) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88255274414891845003001860) (lf 3375481) (lf 1098997068146311256) (lf 88255274414891845003001860)) (node (lf 125907571875973) (lf 123156980039726) (lf 125907571875973) (lf 125907571875973)) (node (lf 2056403) (lf 1130522263121756172) (lf 2056403) (lf 2056403)) (node (lf 1135043461982748852) (lf 936849886958714892) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 8707709976289488437388) (lf 13690830915) (lf 118760544075846) (lf 8707709976289488437388)) (node (lf 128107668906121) (lf 139653010145376) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852630117) (lf 138005085290612) (lf 7852630117) (lf 7852630117)) (node (lf 1024123) (lf 6125057704176870785044) (lf 1024123) (lf 1024123)))))))
set_option maxRecDepth 524288 in
private def p40013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb229dfc60d0fd219e29dec60d0fd619e29ddc77504ae1b5a9d9c16d27654ee641d870ca76f039444d887192f221c29dac5f10bca085c03b81a8a76718a4033819aa7631d0c3f087c2873f0dac1cf53af87fe0282149c07907450a3e14982f5051d4ad603f92b4a75b14241cf53ab8082026400b80d08eff05c402581888ef3042c09146d78efe17743bc46d38dae176c36953a985f20bcc41e53a7894e164c22d53a58ffe1644060932d0d4e07649d1c995115725d445553a18c4e197a9cfc1bd0415064630e8190a73b02ac066539b8c321dda156c2ad054e0c1a9ccc6a109223e560608f94a72f0cec1604d0d890e12642488d0ca4bb082c400925ca72b03045ec496191ae25820bec16b006e07540be53938d021b529c8c0ab01a14e3e09a90aea71b4a2c183874b04bd1f163a1877a8f831f042f287c4835b191c0d65325866a4c929c5c0f3038e02ac0fe538986d2164c1c453878d3a485246ac2f111ca23529c2c5b10a314e0e14f89a1118f2614463538183ee07fc0e380cea6ff1efc3de82bf0a354df6159851aa6f702ac067537982ea071c014535d80be4d729bbc01b0be54dd631a839186c60e429b9c36300d60e4a9b8c253060d4dbe0288124a6db05cc32185f2a6d7498442d53698226140c26553678c8601c40d453658ec21d7457d488f812e223c9b1c98b10b94d869308958923b24fc48e535fa68a245a9aec3630722266e04b88f11312216a490c99b133a24829adc1c504594d66241849915954d5e2428cf8a6ab136c9a9c993124b261449252518ffe49429a8c36907ea4d3e0238386a69b17cc40387490b054d2e0b580370bfa06024c7c6370ce9213e4c7884f128616f24c1c9930faa21464288982a693162c408437986c20de29a3c88d268b2624478534382d605f2409c7ff10254d06037809a8e8b201c3a2533f86c217ec1e08378a67b1c1c0e283068e8b1d142c1533b8bf60f1432f53398216049206bc5b3068a20f2069c0d3001e035a99bd32b0b794cd640285af0f7220ea999c67109521cf2998c339100a1e7441d52fd86524bf2997c8010f1620aa996c3150d4e205a995c34f265325244a588e09047201419c85ab107618fc18d859510461a0409553278b564c82992c1c5047208ca991c5910d3a4942990c805067220f298fc59710454c76241931b8dc2485a095c8031042208c3a186130be5049e11e87348013049c008812a8007002400184250185028e0b880450c360a0c0c740a181460034050531980de0282423c05107052116005884710894c5e3438416874f01f41d353158b7e20c4989d24d12814c464a28885930a22121d3c36b0a2e19141d3530f868620fa986c60f07014c2e2fe817ca61305cc15781aaa60f18f40d5530582e618f40d453038c1a19d2980c25b060d4bfe12982c2a5fb0c3c1a752fb9312256297ccbdd01822daa97bc30d248920fe402883e87430dac1d052f58c2a11241c449679312259a979c5110b054bc6975895aa5df1874029838491db24fc47652ed8e62091a975c98b111d0e8628583e107414ba61f188958c764b8a426c10d060d08564268894841f08541078306a5cf03045b452e586d60e82971c36b07454b6e1b592daa5c31b64119525b8c2e1b42408c7ff1021244e92d8912a5bf1a0438152dd900a06b43218647107d4b6e32483a2a5b3191c0d552d782e606b2486c90d133a250296ac74b0f854b4e2f58776a5a3071411952cf8c8a4b361b583a6a5974ac42df52c986d619241d352c782e619240d652c58b26129c22952c38d1e1c62434c97910d14b064ce890c92cb25e44b252bf8e861dd2460c59308a5215e42b88c0a57b165495dc31f2573200c41152b7931623a295ac64903554ace4a0892b933a24aa429c853122522a64c888a8a563493c4a14931929624c2496c85112594abe476893f11254ab62cb8458a5570c649444839900a20e2954c8e91316256a92bc1bd0d3e495a953c75f06262052952c6810d9d4a663c69298a52b4a5438c52a38c7e1c0a950c1c5045d19f62ec87be8cf719ec2ec867ca533194c94c529f8bca17ac381529d8bb2176c381529b8c7e1efa94cc6e125224a5e38d9295933626744b752938e3225ce4298972a52320042d386e110554a3e165928d860208da945c17502ee0c1a944c1c503f5491640086e124894a1e2098582a50b200c19086cb10494a0e329871a90b32164461829ea4cf0c9c933487ba4d60d2a42ac85510f54a0646d88bb932222ea93fc36d06de160a93ec24d04d149ee29484bb09bd49e625d84f8a4ef032c0c181fca4eb09bc93652738d3e0762938c25324d949be1878bd0a4db071418e8306a4d7493c46d524b8ffe0c5434f871912de25c442c884f121a263c40b8559249522be46c8859115e230c934c20b05de0a7a933c24d053d499630c8386a4c72234930c989112d1c2e92083508e131c242f1870aa4bf0d2c471c85711c522de42b88b6929f20042d388309087210c4a785d6a4bb4964418525b92ea268a92cc9a3116725d445952578e324956105896f24a7267445752518e32205c4b8924f9322263a926c99d1335492e2ae846ea4930c740fb52478bae25644c4894ea48b0cac2d3883124870d3c920c99b133a236291fc48306a7167c2df435186a60b7c1a845c3882211422e0c5c30ab2170291ec32706a1) (ReplayFast.packedGroup 6 0xc54939495386d2527a4a5c06d013125261dc945c857b182c15e493f86d24f1a42fc36310bd24f60b5930a92771ffc996482390464c9a49cc5a5265d20663ff8818830305ac0c0417f82d605fa0cec16d0339065e0b6819687270d8c1c9419982da0662416c801105920ce4008832905f2004417482b900220aa472c7ff254d20563ff8814871f0d8c1c7439586c60e5240bc7ff102d20c640088309083239442048cd91ca2332445c8e5111521f6472887c90ff252c43f492792962522484c94b124d235e4a589089113252c44441c391ae070a425c8d7109521ce46b887290d7235c435486191ae2182424c93f109123e649f88f8920f25d4483490192ea2402451c975114521e64ba8878917b261445e486593222192431c99110c504264c88108920b264448248a5933a2292054c99d0151230e4ce88c2926f25b44bd491b92f2246a005c9890015175e4ab85d6926b25542eb48d392a6175a2b6c93d0ad9234649c856c914b24d42b6487f927615b2432c9370ad90bc646982f090c7234417841c3914a070a084c87f021102a643180a890832194054400b9082002a424c8490015212e425800aa94b18d403584610721528e320839ea8930194a2454a180de50ca9fcc06b27f1505e1dd941685270dac149419182e206429b3c17326cd05f6301817ca6d30dbc9b4537580d64dd29d4c5ab27514c5e1b69316a63f200c98f484786d2211a1d0c07d07414bd61b492f4a61b0da4986530980f64c223a7c8070e9d07460ba81d0906f201441b483b900a20ea41ec805107906a60b981a8834f05cc0d3441786da105a0c7c171031d062e0b8818a831b05c40c641a582e606921c1c36907050e261b483888d1b202434648219006208240fc803103d2076401881c874b0dac1d2425f82ee097a265c36f099506260b88188904b200c412438586d20e121c0c36907010afe03d82bea62b191498a53f780f64fdaa0dc1752835509603b9424a66b0cfc99a40d7900a035a963c07f258d4bbe1b492eea50b165c942549f88820e12a4ec30105fa0b0aa4dc86d11cd52663a187c6a5b3191415993b0833718a40b692d9033507fe0388173042e06a20fcc1f905ee07faa4bc7110cb14fb63e593eca92b01cc9715493814a03a2a48c123003e0332a47c073291b1904971548ba7ca0e42a44c07101314bee04c80470801225e313889725f64e82a43c24724da0922a42c06f013149c6123824904530cec93841ab80e205cc9b38643044608a40d5540384c204a2478c0712811228646b88a0912f05b41b1889711e2066ca018392a907104c22b41ab835652061528306a8ff026400780f2a8fb4d8432e547b808e0fd49a054798282004404c54778c7e1a042f9547586d21d0c9e386ff0f8d4b669b0865e857f05cc15f92d8a8e74f2c32e547182e60ac432381a6a8df02c4079546d82e606ac0d482a5041d50260b99408a75b19149d6546b9286248e4c88922a81b1f84a06545b86c6516aa34c7450b06044c26554678fda154aa32c16d0335506e342941aa8c70c7c1835461843206b29f9c16d2892080c9f9545f81ea025a0d6c07b02e60afc0d6545d8bf21f449d052b582e64ad2a2dc4e907254ad615792b4a8b301e4966540d8e861864a0654098c8e5022a2bc07f2591515695493a092c321844b0865c8a2b2584430450f8a2a143aa29c8a10bae235c4ab531586d601f428b83a49317168498a49639316258a436c98910d925ae4bc896aa7eb183c9fa5451808e026a467c99d119e0bc2a27c35d049119ce31d86728427084c183544d863a0a42a25c7430f79512631684690721511e2f58706a88b010c04d43a386d618ec1f583a2a88705cc95a497d8f3625f445054418f5a0b1a983c173260d50fe3d6851e870f0da41c3543d80860262a1dc391287303a4a1bc87111e950d62ed8706a867010404c54318c1a19e2a17c2f7045950b6020809aa8570fdca07542988d21bcaa05c35d28160b7416d833d04e309f41388306a84f0a140045425842e4c129efd3df11f1508e00f801101995086225843b0b0519ce30786728a1f143c2c1541f8a1a0502a0ec20101e5506e10881df01620742a0cc79d0be5505e02f93f0857b1cb433a42b7856e0af4183541587ba19da4bec8d712f925464c589510bad504e0b981aa92ef26244bb54118c760f74a07c60f0cf15036142877a815702ac079540b809202b40ee80cc8ce70f743395409856206aaa03c6810e0d501638f86370e0d500e2729401852a05029ffc71f25bd4fd61b493f4a7fb4f243665363839a0c1a474d36311d14fee0b686330532066a9fac05127e94fe60b6863503354fde31e9308a7eb0fcc1c353f391f24f7c0cc53f186c618c42738392a7df086498253ed8e7e1e6a932c00d003a49929f5c00d27d3006409253e783d6077418353e5a56e23ca9f1c28502514f863e087c30c7e4c9a9efc93f113d4f3e47c93cf0cb14f762bc8450a7b7084c39953d98cb208043878246a7af07bc22680d0a7ab18fc3e393d38bd61c32283c5070a06160a9e8d3cb0cbd4f3e49f895ea79b0e449e5d34512b14f262f58774a69f1efc37f85f28a430dac1ef934e8a3f147c2bb8520a5b701fc96d53c78e8618642f953518c324d429e2c36924c94f0e024937aa7830a649d9485f8c6213cc1c942c9927e217a163c2c705f6)) (q (ReplayFast.packedGroup 6 0x59c44d80cea00f5284a428f53005603dc85a45d58142029c1ff83a921f2018c2ea8461294a23cc47a92b710e2436c87185b71eba0104a1994a1002e006483494d5024a401ca59803d0e5a0de430090fca967401ca67803d06ba0de4124860129a516de07b85b6a1c743c487c80a10752529486d846121c63fdc0a2900ea7d31c9c4c750f180864fa404c50efa9662c92871c8f510e2018ca5094850086539c870c5b71ed13fde26a8ff6a1b702841fb90e8961f183431c87dd0ce9175605080a707d60ffc87585d5008252848339433003253ba4bac5ad0ba1226e2d685930ba1175605080a707d60fdc86d836107fe43ac031816d075243e47ad80f7014a00e421285d521960d7444d90f10e4e092412381d304020314a6488669137419c87c8b25298e127448c813110891756a42804309aa4012053c0a71f91039e19f8306814f029c44d80a1075243e49e790f7217e529407388f301ee4adc2ea90df12d73d7c0209433002e00644b5910503de03324b5c4230c020de401e8b0e8bab42fca52934512b223d44b594bf1f8a3d8486c835d0baa17ec32c870f049207bc88645d5a1c207bc12482410e1e1c8c100865921c617544ba4f6181ee3da2073d10b075243dca52934512b223d443894bf00ca11847e290d906ba039c07682010406091c877870f0bf61962073c0e701da029410082031ec2091c3918f62a9830a5414c82db0fce43d2a4dc0a5269e00e421288e711d621b443480e5018a08040e98240a7af018ca4853cf87ea440a877d0e121c607bc3918242806b4d3c01a9002a1a3106421193ab03de43ba85dc36100c605b4a4d40a7814e3f22792d29f0f8d029e050889b0a4a100402383a921f2029c85d90b708c201943138391268a25647e290bd290a418479280f71ea607bc22693aa9e4b3c9485b40a78142226c2928401008e52fc86880a701320064037906b028a2c3e09290088b6f029407340a7808e028487c8099002e006403794c1014d10c62ca881c814f0ea487c80a701ee10c40a294ed294a4d144ac8fc5024a16da218d067086252942fb8717279d16de80593d71e5d029e1ae806306e20ea487c94f1294a23d49a288711236256405394e5094510c67a393d720d9029e2db80e701da029c0528201048e1c3c32c849f0bee10c448588e306a214bc58754f1a0ce53be0a294ed824a4012a75c6150d99531e2978b24a1a3433c44d90f9298e028444d85250802011c04c806f002e52fc1d490f92196418ca5284e9268a256459280f71eae4f5c8688fc58bee1c5c32c4f2589d22c9244dd0bf01420f7c03983a921f2226c7e18fbd0c5217eca198f25269e4adc4ad86590e2a3f14a65c6412599226e05083df00e60fa487c806321b2226c87d90dd201a50cc7ae93d981ee5242806c463259a190487f489b814201cc1d490f911364034a1e80732866532c9ec94e989aa40229ecc0630c524f6407b8f47028a3cba9ecd40d0bf60d749ec540d89aa5032a72c70f048e538e10080eca01b01cca1e807329c6118c966864109aa4032a71d43300c6538ca7294e781ee5342a72d4332922534626a8f2ea7b3239c95b886d12b64f640765491814a52449a754cb88c64b34320900d028a41ba44dc0a107be01cc1f483a921f2437ca65807329a201cca198f5901ee01cca198f59014a18a403180990022050414a80e710da21c44ac889b033a080410190e306ba091c38787230cb217dc87054e389aa4024a70c0432671537e0f790d0a99750f4a659064a9bb4194a6dc145200550369a78f2ea5b30fd486d50f3a1e650340a29004a1cb419487392d921c953661f490f6a9af164c22854d58832108c06894d383de43f2883c463259a190488354d188c64b3432090e2a937029401c949aa99f40040a290cca99b419c8328f4708c201940528425294f529c07454cba006051486e548ba19e3d5ca4590c8a69f00e49a754c990da0392a63c4612195531617982ca8943128407454c3808e183c1c254c188c243daa5fc6290c6a43b2a5ec253051521ce31c87e50cf112862508873123d52ee0238073013541c6307860d20ca134c8385073a0d2139c83954b984b2045aa4dd49b269d52de9f28392a91700e49a78627291552d603893228cc73d1c835906720ca189c23080650072522c9a74661923623aa2e9c6630ba61982a59cf4709d23d72a58c9590cb143c6231846121e152be03992e4a54f01cc95354ad8f861ef419e94ab8b66058aa54c413016d4a3e19d928e913f212444f547588c20194a3a90b5057e18f40d4820101da21bc43892b711ea0e442e9863121ce3d9ca34c42506f142d603284611ea642d4a3480a501ce529e4378871256e23d4a4fc3790ba60e42001c46121da3d6c86d90b7014a0d849a7816d00c6239c475800b10d2000aa4dc00b11cd5246a4d80e6a8eb0194a5288f510e2039c0528f54a8d33d4c21290b4a8bb4aa49f954298c4e0e4248ec91d12bd4fce2fd865ca78f4d7c25153a5a6ea4dfe9ef93f8a69f109499f532f8ff61d0c3fc532da65a4dd27dfd32f1f7e118c878532f88c2117c7e2532d91f622840cc532384324c2e32181a8a5bb19241d252a78c760e92939d27f28d1267631f934e9323191c9bf49898c7e51d24c2c7ff264525ee024949092f318b49f949758c5a50a24b6c3152749255e0b992dc92ab) (q (ReplayFast.packedGroup 6 0x41b6a398390a0d70de4954865ca0d3186c0c75067807e0ebc0bf92f127414196129833b058941862b7851ca01b1764971500b808a027a804c5d90319401e18e9288a00b18440c65003808a52127ffc04503f13fde31e86111f93504c0d4818f045206327e3c61d031d3f061fd80a09f7b1cc433b4f678c3a06327b2c1e703190e8e03983a29ec301140c44f5f80e622527acd2eb02fd3d5e02280989bab0f9404d4d9f843e03ca6b8c21f01552c9601f940302fd231631481b30331116e462829e88ab11542b9845a938349844e093f9003e50024e0c63500d64984a0e819892d71b0c39b48f58bf651549a7489b84564c2a331d45d269d06ae19e82c481d3189c4ad8959256e4d1499f847b0721038e034945a8007000c7e4403589763d8a001c00300e2028487c803507fe0fdca1980e301ee50f47ac94d11eb9038e001803500e250cc31e81a9040202841fb83eb07fe0ea487c80e308c201944e0889b0cc603a47ae80a5084a00e4a5340e980e218f40d482012866118433180e91e8e35c40a28f2f09a63d947ab87eb050a06ac1ac82dc81d3019423080a5007203a4a66887109d223d41c7466380ca198c6ea9437071d226e4e080e300ca43e42308003006a01c4a19863d0352080405083ff075225ac2308065113623d443880e9014a43ba4e0c0e300ca43e42308003006a01c4a19863d0352080405083f707fe0ea415f89c127de2c947ae9101014a18c4a1d4b2580ca1184592800728ea21c401c88f527e23d9a592c0651eb2439c052943927e12706001803500e218f415f93f701c6019487c8461286606a410080a107fe0ea44e0896ba1fe25ac7ae49c188c22c9427390d692d75124052943881c7038c01a4663a1ba13a48324035800601c405083a921f2367c230806521b223c4a19803522123d7c31880f7072223d4438896b20d613cc5924035800601c4a1990f91ec202841d490f91b3e11840328627072223d400190d911e621c4038896b1f7a0fd41c594330cc623c4a1e8b25138213cc01a94911ecd3ef6038838b25f53eb6199835e922f00e421289169ec716f44328942922f127c48c8917256e4d14a4f4f5b84a60a227a9c401008e52226ebc6470351367e05094d9000601c40508d9f013137568328f5900c2524a076c1cd0be503ae30987fa800f03b400380ea9ba713ac3cd4d9f808e4b24200496b855e538c0d2489b80ca51241c784e920dd17569af8390815b1a2405681d08b6f4aa432c40038006431a251d29d131d036e31b860b0e3e19d2053c60b0ce9000e7e480a1075243e400183ff07d60fdc05390b721721184032900720c213a41c788f510e216dc7a98041286600640a281251ffd029e050800307fe029c88180a107ee1f241d490f901c6036c07b84a321e21f2431a94a511f6228407b85d511ea246c230889b0e1e1cb429b849b0846402c0a2906c913718d4a5288fb114203dc2ea8ff7028a40046cf835d10db0b6c93882dc8bab018c03794a1290a00440a084d3052a3d940ce860d04064fa47b144a39ba63d64a5090652192502ca6d40db81c643e423080a10752529447a891b10e2128c05083ff0752036a251c0632942438206dc7c921f2036c251870f164a13a4839863920e219d2071c0a107d643da06dc52d1649000e0538003217e019487c846101420ea4a5288f311ea4adc43880db01c643ec1fa90df0b6e25aa071c3a921f2529447d88a10c6a0194230838b0f92038c1ae82db052a4e940ce8653040209049e784010baa07bc874886d08464432436c8f51236126c2da85508bab0194a5288f510e211847de4035a56e01941b190031eb2041c05280351089038e1d494a511e64adc0328461219a0fd4a4590c9008250cc00c80e3267e00f4092900081c7106421194df2755036e05090f908c20e2c3e485250802011ca4280db1bae41ac27490cf164a03dc0a28f5f2816402206dc7c90fa243641ae82dd20ea051480782852225000e85f90f90142029c2ea800301b643b41f490fa81b73eb403187c901b621b41f48dd520ce432c1ae94c101c64014a058f5b01ee526a071c62906c2018c0b68107007a42ec7ad90d1267e239c930800b01c60672436d0eb00e6403206dcfad0f920ea444d83e91baa419c865835d2982036c802940b10da3d6a06dc62906c2018c0b68107007a42ec7ad90d1267e239c47592610016246ca32819d0ca6036c24f489ba1d601cca198f5d10db03dc9eb4003a942000c07b8f5d07d23d6a2eac0a10baa43b403983df0132437c02194e88bab43e42ea90f700e6226a2ead0f9014217543e887cf0a4a43644369067080243cc87a486d80c601cc1ef94330132010ca6e940d11ce21b47dec5b71ed13eee03980988bab1f3c031806f2942521487b85d50022226c0a090d905664f647b34fb388464cfa001c003216e0fa485c40039f5a0dc403780631f660fa48768f5b0072000ca484fb380c643ec7ae90eb201a52427d6cfad07d24b627d6d0eb07be437244dc463220e4b343e786450c82443a2eac12d21ee0f7c86f87cf0fa2439486440a78142029c1ff83f70baa3f047de889b1f6605147d68043013200647dd84d327c63f1a44dd485008613547d645d58142029c1fb83eb07fe0ea487c85d5216e42e42308065200e4184274838f11ea21c42db8f53008250cc00b90b306ba) (ReplayFast.packedGroup 6 0x57d634086410e054ff630993fcabe718943e5865eabe3098c0bf55ef8a961fe2af6c06b20d957ae95b95deabd3003497155e7a4ca4b8aa3ed47d03314cb6035932c92f301ac4bc55e5807e18249a15377803a4dda996c6352659578e36680cb0d9d57860908aa6a6bb11849ae55df8bf60de2ad6c3d92b594b2e965881683e7012c0f955dd80a654faaedc7232bb51ee63dc82caabb7190c10c9406abb31cb431e95c083e7185c0f9818ca85718e4a1555d78e5a182c36855d58e5a182c86855d38c7e1c1aa9fc1e92a7d57460218124ab731864adc55cfa4c64d0aae6c3b10721432639890c8ab970104067488f911e4d0aae4c1af012d571e3178715078206c433155c580f60abc0d255c38bee06cc32e50b580fe42d220fc41f1149570630586768f4b1e9428c55bf8bc200a2ad3c615008e0fc4ad354058d025012adec7670e9d56ee3b38820ab730fb41c052d3a5a61b3aadbc7eb0ce9266e02f899b282d56d62f586d492c3017c4b055b380be0e4aad8c68126d956be1b4836b080d56b630a95a6ab5718943e7865eab53060c0fa55a7887e0e12642c203190956962f186d4ab4708542eb55a187e61fbc33c559f88520f241bc559d86f223a404b559b8c9201fc7e455998506062aacbc6fb25c5565635786bb0be5564e2c59508ab2316c43d6813f0a39563e1a688c711b9563640486870b05562e09c813d005156262ab851eab0f072c119558586d20db422855838b12549aac0c6b90d5a17caabfc76b0ee617ca923c5a1294e4c4c2de46a5811e041234cc6a50d32491a92ec1bd01c24972abec5e50bb21deaabdc40b080618ec966492f90a624ba92ec3310dde4972abcc6bf08b1529e19794a6aaef1704080957590fa2532ab9d1db1e0a0ec48f9557187560f0c76b5247a48e1972ab7c4bb0a56137a85eceb1220a06cc85e556d868655ae3d282358b5e20ea118c23505fa08c249dc58929ba24eaab4c68f2571559e37e955caacb1e0441d5563a93a08baa60c82f298253b2ab0c6a108f2547aa92c78b2a49557e2d5955d868620f2aadc6ef041555661a59557a48220baaaac5952571554e32381a6aaa3162c472554f837a25b2aa6c4c7022d552e0608fa8aa930c6c95c55478ae21472a8dc0770349264ea8d8992aa8b194c8c3551daa3a1f6aaa1c5af26415506188817b04d954fe30b818c916f082c45b846ea7c7184c9f186d0aa7b164440b553b8e92132aa1bc74b286d54e63ea94c1105d4b8606c92e0aa6f431c8c695358c2e062aa99c7a7107554c6371882caa5f161c29b85b8a94f1684a53552d8a6e137a40cc6a70b222062a95c5911275548e45488bb2a4554a61748268aa4f103c2175525897614a427c552383b20bbc13455218ede2082a8fc32b0dc24a562d39294aa3b215c4c3551b924a137aa8cc8491269545e35e86b10be553ce2d294f2aa2b0cac41754f78b4e53daa89c3130eca2052a6dc93109f125c694a87190aca536c4b84921897614a43c584df124220baa80c3212a0154463718830aa1f094c146550d8af2115aa85c87b102952462c787d529222052a84c34b24d6205aa83c57d08ad54161908595104110aea3a842aaa07194c3ec55018b2a537aa7fc643034d53f64a888f2a9f74934418511f835e447aa7cc8e3130d53de3708830a9eb493c40a54f38f1620baa78c617031d53be329871ca9db1d843ea54e9832a0a72a73c40f08dd53963719294a9c712444c248c991662322a6fc6c1257153764cb89270b714a5694a8830a9b724142174f258c7e3c92178c24d032a0bc44598206a9b319141cf54d5922611aaa69c5a7081e5332a68c6ef1061533e3c687991a555336418891308dd511e2c7875d10294f869f0863f288d53263538c02a98f1f54a60c851134152fe3cc882ea96704d414f54a78f1a20baa4fc24d119d526e94e86370ced524e31e81a6916f22dc48a549190a2264a498c9311349522e3229494a8eb235c4cb54738c36062aa36c8510fb551a64ca8907085d518e0278188a8bf18440c5545d831606242ec800d0351516e03e92e4a8ab01140c652a787d64a9aa0ac60f282950ee31a8198a8731dec3ba825328c550de086825ea83b082c45982f0a81b0d1441d53a5890e12449d2540b8b5620eaa01c079291950061408008913701dc44d53ef84c205fa9f1c5eb0ef54f662f29446a7af012c0c653cf8c22263a9d2c37927ca4dd287ec61d21f9439e02790e6964b1824592536b860e4b663a3825e9f9318740298fc8a5930b248804287809e186c143818ea2270f6c1c3510f8c3a014c1c449618c4e0ef401885fd12c144362ed81d1060d442634481d0a20f17ac2ed877aa20300b402c945ea1ff042c1408128a1fb014c1c3496192c2025a282c5050a02160a87ac4330b0543ce10b80aaa1df0d740b350ed84062312836c6230e2a117c83649538b9e153a1f7c60f07de254a875c0512789254e0268952a1d3012406650e78c224396140818ea1c701f444a50e18c120de285dc63b2175437e3049468a1bb1cc41f78676a1b7104434650d18c7619da867c25305894336317805d01f2080c04b936b033143263f783f90cf542ee1f182929fef01ec7fb50b7a16e51b42ec818f031a09bc0ed820f060e0aa40d250b783ca09ec0c450b58c9206a2839c1db060d41c633c86370e7141be27285cf0aa9)))) (q (q (ReplayFast.packedGroup 6 0x1c4a0955a9a86656a2badcc912e235c447735759866e0d7ababc017019d5d561d4865eaea71b64416575191862202ba7c34702cd5d36a42974b9296058aba4ced32cfe4492ba3c08f18955d162d29510ae8704b4a555741811e3b4ab9fc34124d9589e35e9626ae7b0d0437e87012d6d49e62959278ae7704b40b157278dde5c9ab9cc7ad2e6f04fc1625735812214ec0a954b1908652c2b99c00d03495cc60508ee6ae5f092c144572daaa64b1c0d2807b0a3d5cae0ca813505413ace75981b11e315ca62408102ae4f03841065725811e3b9ab91c0911dcd5c5e12996f90452201cb8b4cd980860a224abc34512ad32466488cd8ae430c04148571f861e2052b8ecb6724ba2f92b8dc6c12bf95c667bd80f51fb554c63c69530ae2f094c114833b101258e2357c6af21b55c5631f87c6ac6f0c74b1b8288ae2703d47735711acfe44c2b02c0d70dea5812b87c47b1a4134562488d14ae1b1e0441f570ba4fe04aa380c3430e0208bc3239666ae130d14b83c5b312af53fc4ab9666ae0b0bf40fe57038d7e4c7ab24c1bd2c91324662c8195192153462d394d0ae0321e446f8348ad8b05dcb6256ff88524662b7ec56f2a195bee40481c9060d5be618e81850ee20a2ab0ad615040d5bdeb5d8102adeb1a7c0de81d6ade71e04a0656f1877a46c2b77c481071a11b2b6dc7512db55bb612a926cada303c4b6854918eba14f4a485475aa5651d4b2e56eb8d7658f2b74d4a102c55b9e25486c30e655b9606c94aaadc70c7435e818503f95b8603d81a8adbf1dd414656dd81e652aab6dc68f102559762c886a72cb95a3eb4792fc92af06b44ab8077295550d62ec9434adb304d40a756d7841622cc46f961cadab092c42c40ed86020bdc0765673880e59cc20456d386020bdc14556d181de00a2b67c2570e9d5b36145828d009e0632b65c327069d5b262c88bd8ad8f5af41c456c584aa00a2b61c31d24da4a2c12b85f2ad831d7429e87d4ad7f22140a856638f6e598ab5ed681001a011c9668408ad77215447056b980960a42b5bc22f2d4e08cab5ac55108115ace026840a81db4a2c0768306ad63092c180829d032608dab57c04b20095ab6025939c9997332c0708c78ad5701dca0456a9832606dab53c07728255a960478102ad471c8c06b56a18ce21ceab4fc257060d5a761b4836b08015a6e2ee85d90f855a66b1b8290ad2f0c1c94581c90be55a5603d8956ad27023c62b5691864e0d34b47c8db249e582ab46c4090802011ca42568ba90a52aa839c31d04de41cab44c04d07115a1e00f8140a4c7498c0bf56858e9217cab41c4b322f55a06205840100e64b32b3fc071034959f6020967ba90a0264b3cc06d295559de07b8f7aa4eb071418e927503e959d62598d0d22f559ce1bd84b2ace302c40e8566fa81a574c06b566d830607e2b35c31d03ee59a61378306accf16cc41b56658e0217cab31c7b10be5598610181b6acbf038423d8102acbb0304a93c47b2a4d58a63539628acb7030408056598392436ab1dc30f2c75595e193887aac9f121cb278718a61f16cc9875655890e1c62b29c6ff21b559463d3940cac9f1b6406b496d861e54ac4b6899905d6497ab26c33d060d592e1a082369ecb012c7b2564981c2082ab23c30f06a2236cb22d24f288d590e2be8450aa7b1a74a9e5641ac66205a924c1c5249158fe36c8206ac7b0dec30f563b8b1e205ab1cc5f32c5606841615637860207f213ac27503f958d63ab8950ac672664b18c8e306a158be0fc81fd038a091ab16c08f02a158ae3d087ab0be558a606081d8a257065489541ab84a606aab13c31d04760614b08c1c503ed583606086a4abff1bdc37d85f2a9cb0cc4a7253a5892e4e92074c3ab01d1245e1d58916931720044c555f3875e57faaf6c3b52bd9570e31495c2ab270c3cac9499b8776266aa96c5872a5941b61da906ca0cf182483348f5876a23d2331c3c10cc554461989510abe31674b0854978c46525aae6c5f92be556de30395f0ab4318f4adb558380be5732abcc4772b0549762d3925ca1db165cabc50df8c1e568286ec60f21b925860da8960908301748764157806e437a084c155021102a60ab80a88387055c420416f82de070aa5fc32f297d57f618f960ca1e701dc87950e1807e4382a1dc06b2875566630d9598aa27163ca8954158c76505240cc3151031444e0289112a75b0dac9d642bd8c7a0af242fc06910bd09e613c95fcabf71864afd4f6780a63d9aaaac31b2aa9530e1fb94c2a5bb01fc96e419180a60642a3bc339264251dc41d54bf8b4a52fab12c7a10f565652b11c5a506561e2caab8350ac4316ac19f883aac3f164c25585d0ac3b0c341a446998d421a62b0dd173028e41fab0cc5a10b79585e37e80d69aff35fc2c15615a49a20c44168567052e233ab09c5bd262620bab08c52724f150362d9940cac1f103c2c6856cac1b1dbc40f560b861e511a365c6cb263d58261a186fd1071581e2768864a8331e8ca0c5605868a16cc06b883b0df25062a55c3452955580e022953e889310e42248582ac03184cad855ff8c4e17ecaff853d274157fe4ac9345054714acad942a185460ba415046f18cfe1bc2afec10d25b1231602e88c4964b4bac59255fb80a20e22a4bc5f7292d3d7e1fb8f5eabf339fc7ec81b31f9533f62a285430a6a33f2afbc5090f81) (q (ReplayFast.packedGroup 6 0x1e44a595615926213d2a99c4c70b054f5e19e9738a7473f349eb8288a4af0cfca994fcd8512186c1464f858662038437785a708f6103c45b4f2784a6593262cc47b2cb525c614586172d9922ae18a94469067023c62c40ad82ce224c455831f106602b419c824306bd02b645580ad063e20842cb8bd910662fe42c2881f0d1e2dfc5ff889316ce03044b84833815a22ac18f88210ade207c79388ab015a0c7c40f86b911262d9c410859717b203040698b7f17fe3f343968b4d2d9a094c5d4819510661fcc5fd878d1f0920ce198878110662f927e6c8ab063e5d62793d7b10e464c82455c16717fa224c5b3831516fe02b418b8fcd17f24e8c79382532ca20a2c5fd81792dea22ac4ca94469e4f2dfc4498fcd27462dfc5d4832d16ce2ff45fc80d70db23c9c92b848717c94e8e5b38bfd17f21a7c18a81bd17fe0cc437183372c2a082c45888b3249e268c9d18816ac2b1b8c3ff8315037a0364b97924d2c2a5d145d497b917dd5cbe34f88a712de5ebab0ac33124a658527e6c31717fa1ffc4498b67062a2dfc0de80ad2ede201419c8be5169a035c070808f0dea3f34129828d060e074400b80b1287a3a027e6cb7f17520cb45d48b7f2e5e2d3404781951d0259fc7e657c386560d3abe0c08f02a531bea7b8c6eaf7f01349ce57bd8b62058ab9bc5750b021142aadc5a3258224ac237856909f154c633887fa815b02b40b35399801a4e7283bc2410e7120b619880e12ab502b64498317015a200c3b58773105a0ce406b940d0b664a2c31f8a1516ce51dcabf931f0dea034c5ec84b327322fe2416c0ad0ede224c19b8b6716fe2ffc5fd81bd06625ef4bdf907717f2082c45989a32a625d144168ba917de1e041299736af7f224c5b383172e06034c5ec80c11f0d5ef67938b7ea497108c8704c11811e3042056c89316fe02b45fe8b6717f23c9c5f284870dca492a40cc885029902b618b83372ede201494585b316fe1d4444997b12642503436c86f50e521be4391893f17fa2d9c5f28b4d037a0384047881917b2115405c80ad01fa0c1c43a825324a62ea4bddc32d04155ebe4aa80f70e315dbe5bf97bb17fd5cbe19b831702b25ebc5a68ba92a360654bb782051bba01b404c943d1162218c022972eaf77224cb8e53a38ab220c240cc31510324e8cb1457b98b6204fc0b157b78c8a1efabdac6470f7d5ece0c98204af630ce41af57af84a630b4bc382c4af5b184c30687328d5f1bd435757ab81f63a02bd4c5b324fd5e7623d80e102015d5e32387f292e3124419886e312e1447ea1980412ead4316050809900e612cc20050b1a162431488f8ecaa1635e740d981b521615e9ea42943300e20b2abd2c6670e6d53362d394ccaf4701b4038822cae17200ca0680d70b6618fcb855531865a54c2bd0ced3224a5e7e0d790c6af1b0c74137978caf3b3aac0d88eb4af370cd4bccc23906bd5e5e2f385ed0e055d9e18e81832ecd5e3e3298bfa8e0b190c38257738b6204f40b15765863a1dcc363881eacf318f433a55a9802e06929c7c6c10e6941de5fc86e316fd3a9e2c788109127059c19b889299db13143cf87692d9d33a63cc81351d4d33662bd8162999f16bcaae48939126059a625c3fd0141224e4498c4b169a08e40e2808f2ec9324e340966a98fb11ec63e4c8f99ae1e2c6674c7d811e3b6263cc3af1ded312e44981c5047208b4078978f063a56a2616c2530581224eba78cd91896224c62d8c7d28e230b41578ce919da5e14b334c5b85a60b340d2807b2a3651c4b3f90b503265c240b185b118b6304463c8c8f19261e340478f2298b741dc62d8cdb1a52023c09a8e9ea0ef0cc484291712ee646542798d1c9127224c0b34ccb8aae460a646c06f2cf1224e6258cd911260b341698b4d011e3234769806d19963f6a646cb4d011e41dc7698c8f00de01b40b194ab0b62324c64687c10f1a4e3a83bc08f032a5e5c037806d20ee058c7e581350b62038468e5791828636f2808ced32046050c8424893989633641669791169a2ea40e98261011e2dfc0ca9797216250f40509433013240441d48f6b0056011c88b86090302224c47684d502ae44741fd911aaf2f065475a5795828a3a72bc9c72508055e460c180992f1f5d045a6578d83c60c1abc5c1e12f135c647694fd7a6a62042793c0e117c939fe73f8f2701f63f5abc1ce7f1cde03dc7635775811e3b02742c98f0cea18e441f4ce983260cc4bba4c2daa3659fca7f8c2d18fa023cb848ced1d0a33a2759ceb31d7d5dc6166816699b343bc625d78304a6336462597712e495e1e32380770351312e60881931896316ca0680d7057e5e1644d94aa98970cc4bb98c4aaf073364b3f81932e125c946088c2918b6312c1969772907319d44c7863910715e0631c87beae1b1b64b86577f8996160a66cd72704a60b0466c972516995df619894f2ae4f5c9c5bf577b84aa0c1abb7c08f2edd5de6491956eaeef06ec105538ba80e4e2ab93cb4d175249660ca913099b30c740378cd9013120ce37785a72e4e4964419577599d25dceb93925929a13a1637780e11d095dc618e948919b3060c66c547f80da51fabb7c1951d6d5db6371870923915dae0378140aed31c0498496a729555d9e02081f4aecb0c7476980712b5356a404c576380f64c8abb0c33506bd5d7e037806d02c551e60379478aebb) (ReplayFast.packedGroup 6 0x2cc20b5819868a201494598192571607600f801901e5606e3b0956ea03b12cc80e58198d6a5c2a458c20b116e22c42b38862a93f0cb4a4f56d98a6a5b62c0bc5b3281a1d2ca3b581582863b02c09c049024560463a684c704bd603e3608d31103d603612d82c2afa30cacbe844c989921d3ac05ced31ef603ec8bd54998ff252643fd580982c2160ac03cf0d209a050c84f58058bde009c12f5803803e00440675801803e033abffc30b2f855ff63c587d4aff70c4ca9e57f983f6072438657f7866e0b641af57f585a20d7abf9c40f08f611ba45fc135117d5fc635f881c913f0d8c44f57e9890e11aa876c36906da5f7c8764cb38b2e5fa2655c4b31f31327664e8cab19655fbe370882a9a471d8469157ed8d1e5522bf5c31b10415fa636297e78eda2072bf2c63b0be553b629494ecafc3003407957d781b25ee619e97b8af3300240908f32a5271244949576d8d1e1a8498f8bd8913f01ac44f943aa6d71d2c9b55761843e0912badc22501614e0e1fd8554a5a7064c14d48bf865e1e649c194be9113222445f4d23824209a2178c61325a508365fe820d22b208f417880ad19d22d9c5fc869f1a4654d48e242f1841a0bc419983192f315d1e15a822cae870714944971d83ee54de02593998c22063a86acf7b0efe431a648c69f2a6d21f60da914e841b21f45fe82f1015a2dfc5ca8bf919225944a068bfb0f620832648cbf92eda2ffa106c75f0ca6472c64891c284130834175820890fb2ff48ac823f05e202b45ca8b7f14222d9cb72817b2e3a2ffcb28940d01ae2fec5f287b70e461bd4394875f01c221f45ec90d508aa4e647ba8e80a1ab064449f90d485e30bc40b35727a81a035c3c0821f2e860a7aac7d58f24cd0bc6178835b22b15c4639380d6ad271a3ca775665849a267c4d088bb118e2144134829f028a1f5294cc04302450bc65a682f102cd3f1e19794f69957491465542f185e20cd41af823919d202b4b728d231ec23b9a639c1b5238520ce0298fc685e30bc4419975a85e32ea4178929918e61d7c5bf819522625c44aa981a70c7a1fccb4955a1a87a010c00c812298e702b46398195011e5c429b5c01104bd4a668e582f185e22d326eec23d2ec10bc605682f128e633a4691cb671a3b05ec86c4ce9815a2e52178c2f102cd3246306877685e35e6c19b929903762d34674970701ae1b641788c9122610bc65d487ff015a2dfc1968195172a0c4c6ee82f099d32dfc5d492592cfe554ca8d81a500f6058c7f185b101c25d1c6918ce91a394a6605697272a36069403d8163003215ec9b550e98022006404c4d3183f607dc66dc04b20d131c60258049051131be6378c70991f34c46478cda9a6343a469887911a5143a63c687991a4d34867bf8ed901ea3f7a449c32b29ed1bfe18681d68cfb1bfcb3240ad82ce224c056867d06ba0c7c69088210b2e4a62690d7d7015a0b4c33e8bf906ba0a0c3b98bfb169a194c8748d212f4143a65a68653230e4ebc29e91829a4356848c340ad815a0cd433e8d212fae224c18f880325165bd406991091fd312cc68c8f7e9a43348433e8893015a5f5c19a831f1006094c18381cb26c64a2cbf3820f042243a461682c32f725f840ae81372f965f942f285d90f5618e432284cb0aa23fa42038f6700a20a227f4d7d91fd2165c88484b31a323e4a7f4c8032a92160c368843519ee3fa47c980f51e055f2e99c97caafcf0c7cbb057e5863e0054abf93a3851a013c14550e9a1d24e8ab87c71322a53486beb867d063e224c69088210b2e442406984b31f323466686970f1a31348633e876f2fae2ffc5fd8ba917f22d346908be4afc71f048e657139f0e5c4c7f157e1a1e25f72befc023002a0332bebc0ad0cfa0c7c11e970311264a6606991091ef53486243929899ef5f5c690849719ed5f5e24397d6afbb5f2c0228288afb70ea487057d98a7614f46814cd986760abc10b8cd9041d084e402821301ad19f633e8166aee3156c27c565d872e102243ec0c12cba11ec485887d0d4919f6b72867d06ba02b411e8bf917ca121c77391b901420fec1f891bd234243c426a90328cfb4564bb8867cae8b11848b8467d8cfa059ab5cc327247a1e342d39556ab0f17ac2f187c28cfb2ff48ac867d04e60b4cb5c467da2b219f4a0680ad06aa0d6440283070b664c8411294ab0c7e4a2c9b188932e8a561cb8c8ed3191a5214a1e804505215d1614293b1127e1434811916509aa460a33ecbfd22b20b4c33e96b9ae8a464aac3d58700925ae2ba2c75d17f519f6ba2867d23295f5e2408d00afab184c36757d386565f4ababc6652ead5f4e2d397d1a48620c2be7c17502e608babe6c5af107d5f2e1448fcd03195f2630b86ceaf8f094c3b887692c714d8e4049362a52b1b842439294af8b178c36757af827604dc0145783ae7601ec116576f866a0c5c1af569f900e5a7aba2cbfb17521e345ff573bae7608caac3d39d019a005c0e595872e7708b43219412ae730c7ca905399a73202aa884d39516cd02c60589108ae5f198424d4f75a866010400b80cc9853023c6144e7faf0639fc07a80f91ee95bd62cb931f0d665c2ab72c08f1699596e0ca8ba8ac9b0364b9d4251825a5b920aac15504a2233a62dcc8d013502b60568167059a0d745bf8c5b175206545a64c5b815a0cdc62d91248cfb1d0c33e8774a967))) (q (ReplayFast.packedGroup 6 0x94cb5b5883812a054258cc09102a12c0658c8b1b248e2c02c40c3c923b161fe87e81e708a961f64df8489137514fe631853f187561ee0268386b0ef61dc8f083b123f161e61d78ef8b0ef0ef41e491d0b0eb0c3cbe158738c2e1b52c38d0fd08a961be9f992a92bbd61b63249594b0d7546c6eb90ceb0d34bbc1c088470c320a3ac33d24716054f2630993c90da96196b6685e50ee9618e3068611051561863078386b0bf0caca85585da5622052484c90911c15a660299698ac271684b09585b989231149238c22a187430c88e81af1d91616612a9858ab6b1774ada58598606095cbbf54558c2e5152ad2c5d92b4931c663880ceb0af162c2c48bdeb0ab162c2c48b22b0a70a3c146831d03195a5e18e9696adff5bfc8d955bfab7e0e22c27d1f124120ef4781582f8c2a0e02b44c6152d11605e17d82f3052159a6021829098d710a4635513b861a0c3c5b650fb85e60a2285cc073201542ce13d966881cf201412980e69d77470c75d81b1036a3ada75dcead036642ca757d0fb1d5e06c40da8eba9d5f3abc0d990b8a1f743ec78781af227560162a18541186d5f8630c8774ad330c7402680512d315e3e311865caf0b445476081b3229d5c86308860d270207e40fb80492e415db62da8166985b01d403b8c2caed317942ec8774ae0f0654894550b861e542ab7bd60b061e21eab6fd24f2a5553a619694e89f9b3f34b6f56f5a1023b240a1901eadcb249c2e056878a861f62b42d14d1d82052480b5675adee0d42b39c59d09e9596e00b9686ab430cacac7d24329e555162f785df0ef52fe61a28bf8a8c30d74800501da03a058a103c1bd040d4e567b395350efe11529c5c17b218d4dae3a88820a54b0c1c152822ca213182c95250d58c361dda65bc75d0ec232da862d1b91f0e03ec773502f8c361df280ec20d060d3fa62a891829ef31f9c8c14d198e2e45ea67bc3452ca255ac0a04ce9b03a2eea15cc2b305ad083615c820c98230c9cac746cba0d2063c30b881e842701049bd40b18162059a086c00f2fc102c608682130d960ce4058831906be02b4a0680d72fee0a9c68c96fb2ba5043610986cb067202c418c835f169a02b440282d12ad6503406b928b0f461f9c3f28c1119d2574c0e29769060e08b4c028bbb041a03c4a0c810d21d24b34b39808f096a33dc7498f03028a3a8a674c5db2df64dac0c74c11842602c418c86cb06720d7ca0687e50f462014945956b05a22d340568c11038a07dc0fa9769060e08b4c028bbb302e0044364937a98231b2c06b831906725c1c8588c8d21d25dac9c594aa8427059c1ae82128f8b49fcb4285828427304405886cb042607940f48167015a0ce4c279549103e15bc30d87c51075084e60886cb281a035c67481670d962d34056984f042600247bc812117293de6809902b03624002674d4612f093046608816698df1b1c614c76d103d30461ae86cb2ca22d3405882392e1202b40048ce9024231bc7469013185206546084cb1a8e654d440e40b18162059a5fcc80525165bd2109c339063620e4306860b103d08360888bba8163083418d86cb100a0ce494596f501a64424a0680ad30a202c4109835f2fee3d543f387e12ad63ddc7bc800917f2098c7994bf98a5632c2109c35d1fd102c606b940d0672084c1af8d190161084e2d980d7281a090c10f82130572058a5ddc74b04bd0836ba78bbb015a2e545fc820d16cd346640282a705660c1c11294aa8163201415382b3060e02c4a554d0d8b4e0384c174c9d8c261df2365cbff015a1b2c5ca4c678616491254ac1b322491b2e0b38c67193a2fe4c14880b06321b2c54a82392ce92a565a68a9517f6194c1ae91870cf6346460886e31a1a464268cc35d1da60ff48bd849117b12a565a68a952f1e470a54aca9518221b8c8e48d0d81b6263c306881e952b3b9c05083fd1a3246e2365ca950d953276c2780ad2dca0484ad04c9183623c12365c3190d9602b400481211a1a407254ac239169a02b40048121152a0d746378e8d185230443718195205e53fc8094c6facfe404cb2d8b7e952b0c64401833305a22a543658b4d011e048405680091d1a028488f8f3517b2124481483fb07fa1fe463783f1218931be00a8047204a10a481686b50d8e58aa633c0ad2eda0d1c6378c67061a3272637d76d192202b41a3824917f20c2c195834f11b249345a68c6f02f6431ca2f954517f53246bb6830b06560d3c46c924d068e09240568b4d192231bc0bd90c721aa062c659939499230d1c1248b4d06160cac1a788d9249a02b45fc8c6f02f63242bb6d76d19d156861ae8ed32b42408abb6cbbb16ce2fe45a680ad02f6083418d9851218e513cbb65851a8e654d440f420d969a05ec056820d06ba32466488bfcb09f08345a6576d969a02b40bd80092eda048480095352059613618d97f586665fd2c18c69f3061612e1019124837f0c2c13440bb837e02ec0ec584986a260ac46d5847827e5102c22c159046d610e0ac851eb08313142c1583fab464d0ac1ec79f098a1462c1dc79f0f52545a9a6c645269960e63c087d4b06f12ec49584f6b06b122c0825833824255ba431c1bd0622218ac18c75f102560be37797f2b05b17949e9582ba49e544ac14c3210d9556ee19095ba952b4a2c1908a94b04f0c841835825896a45eac11c6190ef5608630b86ccb03f) (q (ReplayFast.packedGroup 6 0x37da4d5c7110cfe26ac54d8a8f0f161e4ca5849c9b2660fe44e48df11bee13542698da3050e37fa4e4d93307f21844c8489c91482273472e8e1f09a6390a4e6d93307f218445208c4b0e62263c33a8639139a1884b3c83630cfe64d47118e1b1bc238942ff816d282e1cfca7e4a41900e200c3ba49cd9c42391426984d51cc20a1c6da49c9b2021cc4c84993307f2312c3088809100e200c0b886690be627245238a41324e2734c9c808f147d64e6401869d011e292a4e6c9cd0d3a26fac93c809100a649a523c803100a29fc54f869d1c3e390c26a84d31b660a1c72e49c99392023c5234a418dc22902c9bce2b326b393c2698e689483290404789c4b267380c3989901096133ee67d86e50dde341a67dccfb0dc633e2625cc4b1acd6406a2985810aea6424c73845898eb402c63a83a921fa6402c8ec7ef0aad514e2c0857508a607cc228500b875202826aac72b0ced227e0b6889e98f716042ba95dd2202115a63bc7c9100e201470d8c77323a389263bc7c90f963814c8b8e228d5719fc38886aa98eb31d41d490fd1c5531d61b58809060a1604403857b05fe15d4402830302e20d84c9685fb07923554c4f934d0be61884320900b00ae01f403c8073073a350c16582371a7e351c6b18d5f0532080c0b68c7718ea31ec0ce86e70f26514a805d92d07920ea48058d669aab64b41e083c507920ea4c9890b91aa964c630d86170bb217ec1b082ff06060a4c806805700fa01fc0398d431a8e35646ae8d611a7e18a4c8a8d5f0cfe080cc978d63323e0b04c83592f82da1cfc14c85d711420672c96ce59325705c430897e4b22b20244028641322a64a63948702b20f201c4028645320d649e3818e5ab24b00cc7d9589f9012201c1b5989e92c7258cb1a86a8b247201c40286470f79648602790feb23f201c40287e732395ede40388052f6d645e4038803322d647632285090f79646e71187d11c3538c671787cb1c614356403880305061fb486a5919900e200c817c283205d645e14190d4b22b202418282ff100a1904a01822d0e19644e40388050f7a1efc272829526fd64463c58e6aa6ff4dfc9b9590f8a1a1ef2bf2c809100e0dacbf2590d88324e4602581e7272164263979908990700b407d80969903320c3708c80ab3f00b42fb959eb21710a41bc59099012200c0f497c8b20f14243e359058bee1c4432d59038dc23992c80ce3531ff38ac1d88d66b1fb142ca2d58fb8a9614626fec6411bf963e6404880702e20da430e85f2b1ef17ec2fc8e22ae5f43f4253910ea497492c211972eb1eb011c1c158f38956034c3948f7a9bbb0b4c6ee58f1891a1a7496558efb1de2cc43538b1eb1df1a8434f8b22b1db139c318879ab1d718a432f58e985021dfaa3ec62928f95d1e1809746a6570cac2c5932ab1c71b8c4c558e1862a1a7c9655521863e1654a9058d9867220ea66dc28319b5572618e926d2df61c1a86ed0dd2b923c027decfbd23ee475c1df91feab93475c1e391fea1bb437478a83b123cd43761d683bb1de93ef67de91e70756483a7dec38b076663827afc41108ad0316c6d87e50c721f8c8de98d9018a43747738f5f235a0ecc8dc8fbd22b143761d483bb235a4c54c7440c58fca63640628ee710d70fdc05040c58fc61f948de98e931b21f9406291ad07ba4c52062c7e5057e44c4c6c87e50c72031442d93450fca4564c6c87e50c724374c7191b8818b031447d98e3237243748ac40c580be21ac0ac8fe322b243748dc80f9018a3e1c8e298e721b1471601895c8a203079c7b340c581f200b488080a5035e43647b395dd03a6471421380c4b1d3051c84a58e783ce5abac72c149206563663ee87e531b13ef61fe8fbcb1c752940ac8fe2a6e718d49b958e1a3be0eb48fb58df8c5a210a0c0c03f0301555e19585a52aae61d2c6cc7e331b1499e09a9266b1bb05ec86058db8fc61f743f2860f31b346f48d084d3239515de2bb85d08913636458b8489163d636624a848f19e5635e25a91b8b1ab124c24c8b12b1a7028478a58d18a76024478a58cf8b264f742e858cd8636207ac65c24d117d4cae187932b2c3163264c1971eaa5f14dc3ae85910ffe12ec2ce952f1282250c491924f09b6205440882e5083a2292c63c4830dc248fcc62c719318725cc4a358c18a861702c5fc31b2e0562f61a3976cb17718ec1cf5329a6525f0ac5cc30b069962de2ce852d0b79264ea898765132562d603b9304b1330cc4b0956c9b1320f241de915aa71f08fc9c74c6f864231bab29c1cd2ca556de2c596c8a9a30cc4a6844c9807656da12ec25d0991225e0358896938301d44e049218b4a2482a91c3112a454b2e2c592caa9830caca6054fb8b4253ec2de58a38a16628ac36c36b02e661b2c59ceed07823c3ac58c28b21d60a22c57c315102962b600f8124b157162c51455bfab5e56fc20558a99d8e06bc88d587b8c1e61eac53ca290eba288ac52c6190711628e03e83a4b143005c00680ccb13f19242f94b01879e2c02b44c44d2d11627615f8518a26b06d40d79134839f073c346589b9daa0ebc76b5899a2c20ec48b55699ad320e0ac3cd8771dda61e478758979d963b0c1d78ec4b12b17641d254fba9f62502c49c5c131234ca41a8588f821e0492c46c40506d20dec2f9588ba21e1012c44c1b31bb5621e195898ab0d701dcc3558858602) (ReplayFast.packedGroup 6 0x4fca4e4ce5d03e636124d5c1e72755013e02787f7800a38fa143c0393215013e6de87f7084610940278286924307cc6c5485f9242360a027c04f0c22217c0f989219eca37ea42fcd832a7e35d2143c42508460a1c6bb81f31c1913c6a198d82850f0a1c002838b18ea200c40c82810c2e3974278885e8fef36f40029453071631d461787f721ce13c627884048fef36f43fb800528a6200c6238c75185e24843ae8c450a9a31045648485187924866de82871c211fde00294531006311c2c78805189228fc63a8c2f07162024403857b05fe0c0c2bf81710802184487385f30c7a19a431c82c3188a1464611875d187e0cbc49044d7884610946d981f31add0a8e338969c800b31d400284d70fee189c1518287139a1f244d595f3267613544ac8d41268a01143138a4093570a8c00282871b4e26ac0a28dc093570a8c00282871b4e400c0a48d4e85471fdc31384d7000a149463a98f71356646c32f8959268a038c6e090030546353a4d5c0050fee135caf989c91355290607194851b39272626984d51ac213c46db49ab9896001226bc9c91cb2135c00285250716201c2bd88050afe26ac3e487d10f9e27346b08e67036626446f549cd8c3629024d5c62709ae001463a89ab1a9e06cc6f08df1139a64247108e1f292e25649a2941701c6389415f8dc0935700144038803135640bc00284d71356291c34786173212206454b81491b45291e7018005148e33fe2698e5c948f001426b8cff09a6291c6b04cff800a27346b38c7509a63984a4b895b12b24adc9a2959f289236148798d96935726ac625c4d31c2126ae14384d51b49135e26b80a31c25135e00289c909ae382c2788db1200605146e244d7800a135c71184d51b6e13c470844d79896135c67f89ab09e229b24d5c00518ea189c07188f912be15fc1c5857b0a4a04b428d87d1100e0bfc402830305821f1c31f8e0f1bde525c4d54cff808a33fca428dbe99ff01140028d01200613c426a8d9c89af312c0028cff09a6135c6e08da732423812680d4851b8133fe00287d10c4e31d407188f7126e134c7128de10e7e0a64c764c4b80e23d5a522c6e70dc22914b1a4c1988ca22924e6c7290e0900167098005139a39aa54dc807100a191c15887be951f01a4a5b49cd9c9e273472790d514d927363f389c918ea201c40288190502518c2fa85d90c2e0b643de82b109ca3f044e68e1d1ab639446f3803326e623cc6fc92b703ce0de42148d80939b359c6f681b33225254e54d865c90bf30e43b28c1489e3011414090e9025100164e4838b000a1c3c709895309e23904625840689e3254c70980050e1e18c44e48c7521aa0fec71584f11ab635842fd87cb0cb225649a284d910be3504c908d4289e3384ca0080051c26254c71584ad13923964019805f21aa18c42398c750ffa17ec4e6895b12b2257c95b934505920de442f95b32852163420784f109da2a3c04b8c1909b234dc4528881029d30663fe8d391b6e229409089410b7602b460c4a8f98ea06cc67f84d91b9237ac6ff9309055e01ec32199090bb206947308a8f1cb933fe0d98c751b3a36846d19309055e01ec32199090bb206946da8db3151f3d9410b94492b3e35a24a9ce13000a393c71590d50c62272463a8cff151e1fdc2fd99211a0235844e68959268a254a4e6c70f18ea273432c49538c62254a680c5fb0e1e18c43e584d90cb225649a28d4112a756cc272895299ff15ec3c0857f0716148c4a94c4b808a386c2fd863118ea028c72387cb0cb225649a284d910be36bc87f8dc28e0b202440282190e092a5e6ae99091a912a3e02283fb2681001600289c91cb2393c7328e2b139a380c5478e5f100a4a742fd8c75152e3d946c584292bbe239c95b934512b6217c9d08dcf189633fcbb18dec99ff06cca428d66989720244038015008a4db454dcd67153306cc6f64a97805600e40c681e71b1527364e68966951f642470147578eae380a002c0050bb2393c4e68e13103229b67348e2b09b236f240cc04f21c91fde4e48e58800b1fdc0028819139b435470949abb212383240cc171100e20242f98015031e272472c880518ea0d8c31889c912ce63dc4d588190502397cc848da31be213646ff49ab8e2226ac54c854b14dd20666f78757b212397a002c9c90c2e001472f87111cb100164e4861b12ce185c2fa863118ea0014728865912b24d1442f94491b8e05646c940059392186c4b385f50c620d8c63a867f000a387471186590e7e256c4ac8951268a05b442f94491bc237046c793092dc2085c6f740058cfe27243fb861b12ce17d4318878108e60e2c1b18c750af615fc0028523025a1e0440188050eae152c2a487f31a0e341461a8d01261220a42c785b91bda396473489450366136440c475790062a5c6998e591cd21d5ca5849679cb21bc63e58e68800b186c2fa87f7139231d472c867f0c620d8c402865912b24d144b3885f28920014421873f1b92365c03a89cd0f26341c3788c5f07f608046b081a9148f06cc6f549cd99fe56cc1fd8d60800b18c432c895b256e001454b8a6d2bbe153420c84b28fef18c43c089c907160d8c63a857b0afe390470d85190bf6273430b861b1c86391c388867f0e7e1f2c32c895b12b225449a2816d152e217c6f287f72612370a4e6c5fb18ea2024403880502e217cc4d58e433212))))) (q (q (q (ReplayFast.packedGroup 6 0x27246fc46a98eae1aa2378c3e9013d1aa6354836b015631d4404880702e2356c6af8d4f0c8217cc30d8d610de21fdc69e84d91a8235240f3877f0502352a3fbc7170bee4d3c95b895b0cb218a46a3807f26463522378c7cb0fa2358c6ac991f1a951aa60558c750cfe1c4c3ab8d5b1a9e17dc31184231a921fdc69e934f11ce23ac95b89651236256c3548fc50de234fc42f8d47042e42d242fcd4f06c205b44218d4b0ea664646b046f18e261bc23fbc0ab1a9e108c36c847328a631d418282ff1eca4e442ec861b1a7e358423184d319e235643fb92cd00fe351c11b8c848fef14242a58d630f9634423abc0731ead1bc62318a3c81571c14c968e3f0156001471a89171acd02ae38280ab1c7e1d5c2fb86f10fee39923aac1b30ea91fde40488050c821c34381828704021c3c42f988918ea376c3aac05d28f91bc60558e3f1bde383c143c809100a1904c9440ab9c7e02ac6f78e3f0eae26ac05589211ace1bc495b87570bee31d47028033050e577c4a98d768de3188c38885f718ea05c44ad86592b86377cc4f861b1c221f4496d83e11c1102ae4d589210c461d5c38885f718ea1fdc4ad8959256e4984701991910be02ac6a78d61050e136469e86f11a8102aec8c92b70eae17dc63a80ab108237846f5828709b235cc6d086f183ce63a2055c7570db24adc52499190c4619fc2fb8c75147202ac0b681b300ba2314a3282950de21d52055cde11b1a0a1c03c80ab1ae529262fb8c75060a0bfc1008237118a378414380331ae66434aef4a398bee37ac51c8201118928e67118d97050e01e40558d848eab0804311867f0ea21d54c8f99368eab1d4495b85f70c9a1d5439f8951147229241f087f08eab38946cc828700f202ac6c346f18eae17dc3e486f1322e5edc7128e6706c21d544a847f78eae17dc63a86590f92645c1b5875718ea20242c0857b0aea05c43788a6d0fa239ac9a6991f15363794ae187f718ed29b66b08e672b862a6c6f546f18f92645c37849ab9242188c3ab87110bee001463a8e171be6354c70389ab256e256cae186591bc61f2454d99171c6126ae63a82871af6079c66d877f1c5e0a0426c8da892a710640f380d29243001471a8917808a23d60398dd490bf15ec2bf8649288601fc95a82b125c64b341f0851c8fef35641f099308e0b001471a4601a5b6645202bc4d91b660a04706404f9012200cc3940058fee20244028057000a18dc38187271c050016715804f084a24840028e2b009e108c6fd40059c56013c2118425000a514c4e48d8303ce3d943bf861b1c1a0a04536404f80ae38ac002945311ea013c6fc8a471ca22014300821f0e1118063828de70c0231d44028d91253a52947b288f31b024adc143404f91ea0014a29838b18ea245c6798405008a252c00288f528a6245c02b804f100a4a746878f6508c2217c6b4491791ea0014a298a470e2e397a027c8f500ae013c404830505fe201438187090c8608b247ac0571c560014a298c75122e26ac0f989c91b02254c6b4804f9136376c02781b311ea35224d5c91700ae38ac027800528a631d440488050e7a2b2472c895313564e446b981b311ea34f24d5cd8d1ad206cc4d58d3e92a70e2c230878319e223cc20292b72bbe00f48788dbc922f1c3c00289170e7a396442fc8051012015c5648e2b10be4d3c95b895b12a52b2610c8a418c861c324a9ce2b0bf6189c63a8d9b11ea254a48bc00528a62724701485f80ca118407b891680af39940028e2b28a6117c42f80571482291c72887151a1e0014a298e2b0716217c22f805718ea29045238e510e2a33e420284251b0626ac6fd4a479012200cc104057800a514c715885f148e38ac0f9800528a6272402b8a97884a35d202bce2b08be0014a2989c91bf217ec1c58c7519e2101454b8379256e015a54bc61703e600f401c8d6f103235da02bc45f0c5a31d4479839100ae3d5a523c00528a638ac399885f88be202440381710c22217c2f98a7b08461094523485f8c22117c63a8809100e200c31e885f0d9a29046f4937511e637ec95b8f651b0600e42128cf106f219a430287751cb9290621187131a1d217e3088c751012201c0b8870f1482108c212892110bd29066878cf114f6199c2f94a3d884e03dc24f49c99012200c30b81e90da923d6022894a8f0701942309428809f38ac002945306c631d44048807100620140b8804f007a23d430089c90c221fdc2118c2f188e28fc51e8c4906f217cc47386210cd218dc31c8667188a310c38986911cc61e0c42149c991ea013c01e800518ea272430d8a971482136471c4a419f664aa45204a9789b239524e4c8f50c02013c01e800528a60d8c63a8809100e200c402817113922a5c71b8423188e28fc51e8c4906f2310c34885f311ce1c4c31092611ca6210c9b6863f1bce395c3ca93f8952f272447a800528a61fdc21187171885272647a868f009e00f40028c750e1e39644e48f650e79272630086270cba256c95b8fb3050e35f247ac0051c7e013c002945318ea05c454b89c90c3627343e488f509aa202440388031c86390436686650ce228ec2f948f58b0215ec2ba857f09aa23d472181f31afd2726027800528a6272254bc04f000a514c54b89c9939210945a349c989b2272254bc8071006186c3ba87c90fd2396447a8a479242397a520c6270e2e) (q (ReplayFast.packedGroup 6 0x179c00e8023143a1bc44ed8a07190a1194233904d20ba3ec422284431b3e4a243834d07866253ea682c36b2086007400a89fb0762026c74e4d01a4fe0da47158027002a13640928dbc99ff0cacb094cf989a6393a679c72901ad321654b8a1c98f70c5c4f34c79b056250a63bc48f0b7d03fe096814302c6036407f4a9fa62616e253bc0e11e55272663a89c914ee31dc53b8a898b2a25d2541ca8308d2117c7e74a83a26e11847e94a818b2a29fe2d585d094ef26c453b8a1d14fe16ac2e885930bda177c3668a29140e2804243938694ff20145404a7b84724aaa53bca1d149229dc2f685e70e0628bc4d88a07090e4c6a53bc5ed0bce1c0c2ef8a7b0d9a129c5378a6b14ee1b847328a8094f72a042f685e70e0629ec2538a6f14d6640c53b4a7b94fe29ec5418c79151129fe2f685e70e062874c818a9f14fe31e634e8e5e98ef200c5404c75949227ea42fc85f22d1317e2d4851a98bb0cd49ad4c4da2d60f148ad4c3f8b2a16a42e84a49949230fa625c3af22bd3126b728996988f61dc1dd83d1078e474a622c5af0b05310e1d683b91ddd310618b97b0987f0da41b590dc987b0f1477d4a8186da0dbc5404c2386660d7cc2683171452544c4f34ac98de2276a54cc06927992a5e2418a069527164cac24917922e0dac1b6836f152627342e385cb075638d42c14a939526245c1b58e4f075a38d2549c36b06da0da41b78fbd150317342e48582922f0dac1b4891708e63ef41b485c70b9638ac93f4a7987623c32536c3c918f129261d48a47803a005404d4a459286170251ec23b200d28e618b8ddc939b173c2e385cb1c7e49fa4e4c36b003a00541b484ad0f4b0264201459b8b361e924d5c5650b7d1e961b5836f0b3a167c2d08a81151a152c3d249179356173448b49ab86d2477a4bbc9bf12a7121453d49218a8614bc549491786d238ac2e4927e91db0104b59488f8c7e1c8ca03485fa30213cc840484187fa1cc433d45b7a69e0f042db42a9855252023fbc05f0062223a3bfc5fd0cb91d5633c9793131d1c16b6498968de30c5434f858b102d1aa602393c489e3161c2de449f8b2a5faa055d59b000b02ac24f8005221e31ec6fa44d789d2373a24fc0051ece384cb97910f088210fc18282f921de07ea055ce0308e6001463d910e80af2a6472c404f9cca117c71a400598ea05c4055847328a6001404187053256013c02b90b50c92510c03f989f052a17d430d84d72646085c96d92cd08161394284854b0a4a13c424f8e211b1e31dc07c84631651127e38b8423324a239c47592b712ee246c4ad849f0d5239842318d968d531aa42318e630c4a4fb2354cd951b321f2ca4b449f987a023c24f44f19c3a39547298d911cae0d84019842306f219fc31584630e7e23b453c893489af1c1402b944300fe1924c958005010602ac23982ff0606135c96d92cd0816142c2848dc5058a050ca008db089af05c43828057313e186c2fa9443009e00140558c750e2e37c4c9292b712b637fc6f782b11c0218943e5865880af015c6f880ab009e31d400287053256015c6fc8717324a4adc4ad95c31bb5015e382992b1cb2013c00280ab08e6514c63a8809100a1c5c2fb80571bc218a40d9805d2b861d544ac820124c2519426b84271af23d949c885d91b1e21043868e2089af0a54382992b000a020c055847328a631d44028c2f1892102c292990718ee389462287990a9630fa02bcc75000a013c0558717324a4adc4ad95c31bd9013e382836b0156202440381710d5213c470f84251b06012c0278e5b0c8217cc30d8e5d1bf6079c02b8188809f13c470f8705325639442fd8361015611cc63a8803100a05c436c87150c461bc46f4989f0c36397426b804f0e6e4fcc62f8c5d12b6291462644d789e2387c055870502e21bc46f4989f0c3639742698e4300fe510c32490b50d5210946c1804b03ce0624966850b0a12419414084d68de313c405586a91c3e10946c1870532563944002803308e6514c63a81b3219a364c9c88dfa89e31aa4055847328a607cc4e48a97015611cca2984f08d5302ac239945310be1c14c9580ab08e6514c3bf80050066020c382992b015611cc354840b28a631d440285fb267e239c95b926112b61bc462487f7148e2484387978e8fef17ec3788705000a31d43fb8de90c520174c759465052a1e34c8392388fef17ec378870518ea05c4c4f861b1cba573491c991f1c191bc63828005015611cca298c75009e06cc4e48e0d1bd26464c8f807f2646397491c8e5b0c4a1f2c38a86588d531c14c958005015611cca298c75185e013c4e48e5103664b6c6f4404f8e0a64ac00281711bf237ec0d98617313e376a002c005009e64ac71a404f8e0a02ac23994530d521fdc0278d5d1392352226bc4d909ad013e02789170de224847218171100e20241b58e5b0c8217cc30d8cfe92430dac055847328a6202440381710c2e27246fe85f2922f0dac404880702e2387c71086170c8217ca027c0ab08e6514c027885f9c3e13c64e48df0809f31d431180ab0e2a17ec378804f0cb2256c95b934f00e611cca2984f103e627246ba404f86d602ac2399453100e05c43e489cd10be1f443e78e5d1cce291c02786452a2d217e1b588090b0215ec2ba81711c86391c30b87cb269a3922378c073008a1bc23fbc6a9015611cca29877f9ca2) (ReplayFast.packedGroup 6 0x19e44a998cd0fd231d24a9c0150bbe063487c801d01aa027452f89528f4b293c53386a114dd03562ef801512ee03540c690f881ab17b42ef87a50da225dc00a83690046485406a8d0514623e623d2c36b003a00541b487a5013210123d2c9770bda1e94aeb917a8f4b25dc00a85df031a43e41d4802706d600740118739047a4c1407987a507fe47dc90b91391fda297c4bc47a5803a0dac00a83690f49297e11e93051e1a06bc89c4a5184420aa24bbc16512ee2852525c3310dde0384a664a3f909e205a518c1d514a1283e1828da493e70ed41e78ee8938b62a487c49178b1e12ec09089928b37245c50a4027804e28542cd859314d612ac54986c306d20db4bef8452937f44540d8914e936f0ffc2a94953947e292c3538a308b37166c4d88a0108f6281a2cdc027142a27344e44027804e308c2cd8589138a297a2cdcc23004e1b6453c89530b361684c43898b0b7e297c507894113e65ee496080d92fe629822cdc9bf0b3626da013cd8f12a6009c535823d22f527164a98a790db2161cc4349539846254c4e289be92a7308c247895294fb61f4247849514cd29e65358755145d29d68ef8a7923ed298e5238d9294ab167c546402794d61d540138a2e941f0cac1978a5493e7200436c894112864934960883110560bb41958a5f14c62984207960708d5009e2d08801004e308c6bd84730db2621c4c585bf14be0bb419789411286295492692c110562984207846f08d6219406c84ed2f72298a013c027184629ac6bd872908e61d5436c85ef145e262c19789ec8bdf0c5c6a1402794d61d54517802714461b6461184731af6262c2d085bf1282493441589390f020cbc1b5836f13da283c2d8813f0a45009e535847318461d5436c80271af6621c517459b8b12621a013c539004e279a20ec32f1315009e61189f314d61c8439285df004e00542f7877d025236141b58369024236e481e904320b2416c6dd905f075e1d942678a7514fa166c20e49f394d61c846ac89e713e614e409098cd20aa1fb48194d8f94d61d542f685e70e1935fe0bd8f549af30dac1b48d78984729ac6c78a6b0eaa28bc2d08d7f0db228a42c5898b0b7e0b7c1958331065e250c4f989e113da493c11e8815314e0b446114d7981222b2677a8db51e010a8e29285370546288a535cda9142a5e5c6ce8a6a94e7472c8e187cb239929ae539979714d6149436c8da9142a17044a1924f1af2369c2cb8a29159228726d4d7971b5229aa6d3c9db143a36bc6d34db5875e3c6267bc5ed0bbe33dc3684db38b3e16ea6d7ca1d0d422802539d79714d617b42f3801500461c1c6d79829019e29cc4e681669b5f281c5358daf14525e5c50e8a6b0a4a1b6454b858b0b3e288c2dc894712e64a0c4ea4a73838a0d0c40285ed0bbe005418c823903f607d43668a7324ea063a6d8d66b06bd36be4e68a149b53172c6bc4da7b18a17026d2c00503ed29ae4e48a1514d65e5c54b8d791446272450a85df0bde165c3ba98a70a6e48a2535c9c9096629aa6d1c005060a0be411c81f694d7272450a85e70bbe0dac1b49797152e29ac33a840094e70c6c1af4a6b93922854bcb8a97149229bc5398a6b090614dc9074c5d8472317267bc5970d9d2a5e3aa83451af21614bb696510b664c84ab58027003a33dcc6c878102c6036436c8a1d141e27b454b859d0a5e04d42dd89412ab6281a6d0c30f2a7935f618b8d7c9b3b1d546424d998966483a20ec41d1ec51226244848d31a9364e1b583691b2655cc1d78d97877a3baa6cac7e32819364e1b58369239e29b48f94d91aa520d326c7d82921d9363619092b89a7f11dc2df4a53868a55aa3aac9b11b1a5db42d985e70bbe0dac013801d002a0da401193212c2e503407981a92956521467b8d8f06325ec469f8a490eaa101c51d8a5314d60384afc4d8f8046007407985df002a0634bef85e7003a06a44ea90b10e4a39fa6c6c5b30bbe007400a976d047e4c840c693230e4e02641ae8ebb13a9361e060979c9b0b162c2c48a7c9b070384bf94d81aa8a35da6bfca07090a26c26bec2d306bd25de6be897698830b346204d7d891e271623b89c49af716245004d79900a5ea26bbc3210d82207a6bac32129bd35ce33895ae9adf054c44288dd069935a61ae8eaa9ac71e048674d618d8255226afc6c12c21356601380150245354ea7c87da9a230cac6884d4f8fd21fb476e4d43859a3eb26a0c18d051d340618b8d009a7f009c00e82b3283d34f62cb97389a731dbc18f828c9a6f626c1de83c9232d3446185958e90f70c4c43d95129a0b477c2148f989a03094c166828c98f70c3cb654a9984a60b3419982c089a319c439e409f9a02027c51498a709a21d942a68c7b02cd134618482f30a4a161451498a713f61d9448b8c7b0a9e28544f9956b145e11969949618813f340423284d113f6007400a8369013e275404a8ef489a30da42e585991c4e009c00a8125207a38a42928585314e2854268854b141e16742de8941114a2a6468283fb13623bd404789d49a0b0da464291de95330da41b591d70952477c22e8a0688cb009c00a81250a4a16141b583690c0a28a4c5387ff0eba136426790431b72172c2cc8d05142a0ea42a58a0f0b3a16f44a08943128a2294927888508ca1c3c2548671209a101482c845d0106189c32c8a99029911961b590430bda))) (q (ReplayFast.packedGroup 6 0x380c71f80a11ace1de47158a291cd634ec40487fd100620145178d8b187230ec2288c2f0842108c20d8e5f03de1b543698c0d0c261c8ca958e691cca265c41484cf10fd11463bc80a11ace28bc6c580051bb238ac304803f145239ac40485810aea200c20c845121c207bcaea92b71cb2256c312906b2b9a1c3cbea8e68945f38fc71585810aea02e407d842508a62c4a3bcce2b0ef239641e48a238142359a3bcce2b08b2393c70987791ace0f0c71f85cf32391de631d8e2b08b2393c0399445277e36f426c8e6888b328a4735857b05fe0c0c2bf85250ef238ac22c8dcf0a3a13ac96e8ded05960a6465f83c5078e39649538d6688b31de45148e6b08b2438c72c4459800a37647158e13100e200c31287cf078a134c26a933b1cd236f44ad828502162c940248c9d08b11de65148a2f0c9218ec72c8a230ef20f446b38a31808e4d023bcca29145e192431d8779144739ac72c87cf1bda14942bd82ff060615fc6e7851d059613ac14c8cd3028a288c3f84a2f8a4a28a473580051bb215ec2bf8a2f1cb217f451895ab12b249845198dcf0a3a4f0496e8dec946728a45178a310ef328cc6b380051bb239ac72c85fd2b56256c975803102fe09840a48dbd00a21de2519c07d28a128c65148e6b145e39643e786250a4a384c2bd857f07a20f2c6b38e3f00e65234ad38293074a399472f8d9b0a3a641495a89591bda49841018063033128be40488070c1e4ddc9714a298c8a28a4a4a8d6694534c546e78e13323e051c7274a23a1d636f250ec80705fe201418182c3058218e4c874a15900e2014bc04a07802a05cc404880707720eb472c8e2b0c7a183c2f943ef800a37641d983b9075a38fc72c8e2b07de569c6c5817d1cbd280631f8807100a4a6c3e384e507260ee40628e5893f717643de49e19c2600540028dd91012201c70180a11ace06d40d78e591bda50940b9863d2bb2366c2f993bd0c1e39a471589e1219233e24f0ce2b1cbe16042ba8e3f08a203e41e18423162511667158e5f000a3764182858105f215d46c581fd08b207546354353890a0d4a4e6c3392f99272618082f7051126ee33d86391367636c33b49b19dae3b741da8ed88b37048459f44f5802a185cad8436d86da13d47c984231f1113d6213842923b10db69058f9d084a478a1b4c16b0c1200fca8c40238f16545200ec5a5100212ec2c385b912824934495882f105613d41768c18802b007450a89c9139a26c400e8a150b3611cc00a836d06d2008c503848708f628049628a93019a1b0c50e459b93f600742cd49218932624a2f6c8e318f500762da801d02cd179e37794fa8b6f16ac41b41618bf616da04fc7112595009e19f883c803b26c4013801d013b16cc990401d803a027c0b28c8514290076517801d013a17b40b098291446179c11c89ba8bdb027c50e801d0bda248437189e09243027c0b280270966485a2f6c09f02ca285401384b3263a027411c89bb150d179e0b28a15093262ac51789d513c1007604f85e7003a281c50e8165142a17b404f8c85145e630498997ee8bcf009c06b436f866626ca00ec01d004e1e04b33836e8bbf0b3497f436f82ca28540b084993182250492689e1145e0dae2d0951082c3027c50e401d8f021f2404f809d02ca2854013833504724c940e28977190a03640b28a15013a0c642f385df06d6007400a836f282605840ac89b30a46063c49081f513db02e4abb49e78932275619898e292f33f6cc25919092ef0cd411c92a08eab14dc923409f813a0c6411f9759003a005404c85e7013a0c6404f823f2fea26ec96b8165142a1d542ef82d3031e5e8400e80150132293451a8a333196290c4ea897912ee28ea4eac54b1ae526ee04e83192fea009c2f38335038a5ada04fc165142a1d5400e8015013e27b451189bb136228bc2a185a10b7a25044a1924d249e281ca6889e1013228a404e88e513aa279c04782cd1a9608a24f6c165315628524edc5a118ed26fe54f94a69377288cc558a2f0a86491c4f6409f813a08fc00a86c1317e63346c0831927020a0cbac409d9362276c04f89bb317e28040608165142a1d5451785a11af6027423989d50a721a94aba85ba9377059450a8587004e26ec06b8a2e9377059450a809d143a027cbef836d06d212cc503859708b21a3cc6340d58a72170204fc09d08e6059450a809f1452276c50e86f131c2265c2d08927145e630454b8a22813f059450a87552fbe0274239836d06d228bc2d089db1452162c18a85bf1286493c06a952b102a1a3c50084a908b227ec2b7809f149126ce16690ce92f328ec6bc89b292ef1fbc52449539d6606bc0da91428f4b26fc860452d8ce21fe2151c8e50a5a5372068c58b29ba1bc204ec0d1013a059450a836d06d25f7c22984550f4a16142cb868f0eaa17b415185bd1286035692780d514511e961b6836908a633dc22a45ed8b42295206ac817062a276a068c9fb1362059450a8495148e0dac1b48a74813b059450a80d514fa03541b5801d002a0da43d285ed23ea477404e8f07076203422f6c0d512a617b42ef95d70daa27ec524831b0bce19e43f7975892a7035400e8015013a364c4fd40d194ce293c00a802301a23e544dd47a581aa009c34789530e66298c3d249538d1e009c4a9873901aa179c2ef867692a703542f385df0cee1a3c06a85e70bbe) (q (ReplayFast.packedGroup 6 0x197e00a936c8c030054411412b802a04aa2f9c0150be500a600a80288a7f0d8cc6f4531a5c6178c20b44d7876a4f1c3c144c981f24d7222cc2cf25fd03a631a806b274a03a43bf44518b161684b0985bd05be6172210c58b0b4228fa20dc04927390fbe404880514810e862c7899285e3375c16281a485934934a68428780a261820ccc63d2eb9055e0ab88e9190505f602e91c481c75b7c46d4075800a376c6e881af1a91016e67d8c8118fd013e4f080751cb2016c71a8e130af615fc027817d0fca1fbc07185191c9e0e841dd83ad1ace28c4715417d809e01d472c805b1c6a384c2bd88050afe05f40cc82871c9e0eec1d98d671c7e530ca15867b18c614fc25585190a6234a2143c0751cb2384c02d8e35009e0664307857b100a15fc4398e6b050e373c29184f318a9066671583ab075a38fc2108e4e82fb013c03a8e5900b638d4709857b0afe066431c8a1502fa0acc1f7851a8333013c03a8e5900b638d4709857b0afe066428c852305920a1ea3d8d67076e108471f41999cd60a1c027805b1c6a0bc41d0819887df437c16443a19b9e39ac17f8303140e37b41658299184d0bc6143804f00ea396402d8e351c264fdc6f68c530f1a4fe444c92eb0aa6393c1dd83ef1acd0b269d798fe850f01d472c805b1c6a13940be8e6b09ce06662a98e4e82fb201c40286390f79013e03a8e5900b638d4709880502fa1394071804f1bda648c61d9911186d038e3f287ef1cd6139c727404f802a01d472c804f1cca18dc0be84e500b638d470980051bb220244038803100a28dc61c8c3b277a17cc73485f50c1e38ac071889927f20a543cc87c71cd5013e03a8e5900b638d440286d91876380c178932d009e1b8471f8731186905f603a8e5900b638d47098c3302fa3994316828711f622841648ded00d60664178c80518761bbc61842c98af615fc9fb85230a361f9c54d4287a6e60e4c6f6806927ee373a0bec015186601d472c805b1c6a384c0028dd91012201c2bd88030afe18dc51b8c39277a17cc73485f50c1e38ac07188f326e637b49fb852331b62a6a071c03f25d61d940bf407580b638d42bd857f05e2393c1dc80751cd61464273817d186501d670980051bb201d40d881b51bda23c46b34075850e399402d8e3505e2393c1dc8e13100a01d454d8ded3226176407187c1052a0acc26b937e81c7016c71a82871cca0bc472783b9000a3764313857b0afe139428d937326320b240188d6680eb0ee431380051bb217f43e487e10cbe39a44ad895925d64d1426480e3289236f46e78d9b02160acc03a8897028237b427288f12b66359a143c05b1c6a0bc472783b90c4e384c0028dd9100e15ec402857f074237b4321828713220ac447887e10f8e359c73484e5036a56cc9e5894887430ee40028dd90bfa06c403583a11cd656ac9e593f0874301ac0028dd903620ee431385fd0c7e644c3e498eb0336256414a934514010bc65118e13050e1f9c54d8ded02fa016c71a8627000a37642fe8031077a644c2ec863f1cca57b471f82c920de56ca164c0051bb2202440188f311f24bac4af893d0efe074c38787110d9e397a143c17d00b638d42bd857f1cd602846b383bd050e373c29184f318650a1e02d8e350142359c1de80051bb200c4735817d0c4e17f4326836302d6200c40282871bda0b249d087c912ce0bc414a83a127f24dfc72f889911421e2c3c292eb0bae342434b893c85930ef402f80051bb200c4313895912be49849a282c9118a56cca14809709ca03844e08d9a85e3016c71a83bd000a376401886270bfa201420d84510f220bc4ad99347268511469bf878b19850bc60e9864d12ce1f241de80051bb200c431385fd06c605ac40187910f0e56cc47988f925d625444af817f0d2e1dfc1308e5f0e1e0bc220dc803100a34243c68cc08743201c40186130ee90a1e0028dd90bfa016c71a8e13100a0abc1de8627187630843cc878d27a256ca0bec0051bb206d4511405b93c2384c22c8e4f00b605f472c863b21bd05f602d83a102fa38fc1e794bb1acd05f670984591c9e016c0028dd90bfa05f46de845125d6256c4488965145239ac3008e65083611041438d8a883718940028dd90bfa193440488032b72259c32d99050e1e53ac72f4287800a37642fe8419087e397c0ea86aa82fb00146ec85fd00b6116472785810aea444c30a88471cbe106420d8d8b08ae07540be889112ca1aac73282871c05106e02d88470742110471f83cf1ace01cca1643a1800a37642fe805b08b2393c5148e6b1c2616042ba83a10836373c36a84511b7a444c30a884708ae4faca168d67001200c49f746d5911a4bac930895b278257346f68e6902e61864c4f4451800a376401d8807100605fc26482611cd21fb49cd441b88b2393c02d8a291cd6384c0028dd93146142c2ec9467222639a46de95cd25e213221d0c0a11ace0e846e7979100b611647278a291cd643ac8898e690bb2211cae682930882257c6cd92c91b150e8622c83a11c9d016e22c8e4f145239ac7098e2b0ef202846b3841b0842396402d83a11b9d016e2288625000a3764304803f00b6173c04b81431b7a155c3e4865f12b64adc97583792bca05fc06081d304c225ec6c544518c4a00146ec8609007e200c42e82c925d6257c0bf95cd0cbe098473487c90dad10868648e028837) (ReplayFast.packedGroup 6 0x5ce0b9989e99071adcb2c4c7787ca523a63ac0051a8909f613e8008984f0104bd34c1186764a92535c2fb2d6120a619d882892bf0cec4af4a2fb05e5a62515c2fb310928960f4987e943f0c2c60842a5854a336250cc0052f1928462d196ee94170c54b144a03800a41ca474c2cf11d127dec7c8fc893d3001485b49e3800a42ca4eec321303103b618280ec93af16bc530883a93a716bc18d8339135126b612d874e935329ac9904955867255aa48ac3290ab2157423788b7122a0b8c92f48139006609a3dcc30f0b2254223c7c343060d1e163048a2e8bd309340df43a58642309a0bac5a129c9004e00985e902cd006e2ca85d0802705944f789d302e6004c00d817102ea44c486c81af01323b9a0bac3a5068e05d440182dd0dba0b6a3adc1730026006c0b889d301325e8236ec31f1e4d193e19d82ca8be31c2c44943a5aa420e922f4c80318ed1786471923c89af169ca8a43d5aa8e17421a5c1fd0e5e07d2174c09107a9099e23084d682d3024474e40258e1a1cca010c02114560cac01240218042282c3dc89e9064e00960128d43143d00ee2d5961e804313944fb85ab004a17a42f88345007627f441d87c31406277400d8021135a334c07980e11fc500ee01d8345100a289418785e90bc217c40bb8a1902d2005463a834b11be25cc4d6964f140505a601289e31906287c29a96f31a1100ee1a28025143e14d440289f7144a0c3c4d4816905d60ba419489dd135a27f450c835111b6237445d924f10a2280c32789e31906099cc188d09037e204c3ed803b0c061e143c786910ca660fa327c487004a287c512835111be25cc46d924f11520c3c4d485e90bc205a42f8817704c200544eb8c7512aa204c38e87190dfe53bc01b87530eb6193c36e95a302fd27f62d5956693ef28940128a1f1422162c4fb8a0b312262da4fbca25004a287c5088543265628ac4fb87b913d127de5128025143e28442a1858b18f623844938d54804b289401289ad14320c3c1a385e90bc2004c00d835111b6238492789272a7a27f44fb8a11074a274c04c808f1a8e19dc2538f0d090e280a6a3c013003602640b9817702e242c412482472e7e356c6a28c358362351a4fbc58b1b01009661a834713ee004c00d80250042059c2a684ad0b5a587c04c95be93ef26b40b98013003605c44fb809b01223acc4e94c35986a004c00d87ef0ce227dc04d89d3012a26b41a381670b5a587c4fe848b1da61cc47864c358026006c61a867113ee026c4e98d85812a3b9a61ac0130036026461a4d8186a6280a6bdc30f2cae20526bcc58f0eba14a4c644d73a56262da6b3cf152146050c82a4d5f91c235664938d288f730cf40b98177027e1ee26aac5bd0b3e280a6a4c5972fe113c629b84f09a875bdc5124d3b8fce5032694c53909e134263ea94f906a133ee255873c99f320141a2928a8fa71e043e94cf78ebe464a669c01b0042503415996dc998712146d94cc182b24e5a65fc31531e1321641887130b7d320e512875f143d32061e0906a98ff430476081af222931de19b831b251531d6512869f13ad31ae25696a0874b0e942f08013004a17c43be812918d628944f1801300361d944d6809913a6023c74d487b865621ea635c12113c50e966358013004a04a44f1854d0a9217840098387003617a41d2809b0b9e04844fb8c7518ee40fc1e1903498ef0ec41db903698eb3a4474783ab1d2531ae01280130246278c0b289ef0616048482a85950b5a05944f785d10a7614ac4fb8a0b095a280c50c924514a628aa62ac4a70ba1314e2ca961f09561afca864c379c264a2a61ac17302e23aec4e94c3391c662e2613c23b1abd308e3568c23107a15bc2bc92b905ee1a32611c2f305fa4ae42b9868c94871ed45214b1588f2539a41fc6fd107d124e31d945888fb11f458b8483162911f624a849308fa2c9a610c0c116dd2b5ec778ad715b61a7456f4c198b16300a592d08b2052050c76c4b13846622441164a9f950e5cea54dd44312ed2a5e08195750b7d2a4e6218ee8951b08ccbe78950950f005c00680ce94fb407c7fc84e9203529e6048815294eb55d40814a6f8a5e16f2535c12b1075299e2ce84f094c7131c09c851c94c31ed43d785f288bb200422e845f10ca267c4154a5faed600449a04a55861e5422527c5a10b0e213ca894a4d838a08b494484f503e929262d598d8948f5aec0824a438b5e20da520c31f104128fe2d58595107604ac41e41578786055a0f8c031035e0174ae7946483c7078c0f88306947718e43a585f2946f16ac3844a35904215bc41d928b114128ce1da849b26be50a2517c03307860174ace4a299ece515422a4a23864256ec63792b90d6a17ca095c63f25721a0409547a78f4e588250ac03b0cba256c0908f58940f01e49724a018a9a19c43f849e1861e5a424e0c30310060be400282890ef926763058d5493271f0c07387bc93231a0c0578416802b0054b4b497b802a5b124b3c0152f5d259600a983a92bf0054be3467d802a19f24a8c0152da123ee00a96c281db005407648f9802a5812474c0152e2d231600a966291430054a0c4897802a5892448c0152b6121fe00a960090e70054a8b4829802a58e2411c0152bfd1ff600a962a8f0f0054a3b4783802a562a3bfc0152b011de600a95948dab0054abf46cf802a2672355c01526f1)))) (q (q (ReplayFast.packedGroup 6 0x242427044db8ec21382215c1211be90f4e1e9842b13f10f4e1e98545140a136c21589af090227fc33984ab135e0d841b18dee8ce728144d7848107a61f2450d865111160d841b1921f23fe19cc8f3488b8b9e0d841b191f723be19cc90944fb8ece208a1e9c4db13fe13ec1e9842b0b5a28842a489f9135e222c51388fd068a283450284811be523f64d7842b13f2024418787ff06ce0d942c78a0d145a0cac2d289e51be1222e21589f90b5a5c0c65982f311f228345168a050b4a120447e44ffa3ee52bc78644fb87a616b426d842b2c3e299429d84db137a10ac532809106c20d8c51743d3943610ac1e989b91396270c23f8de3139e1e9c4da85ad06ce0d8c1b2834514a620f4a0589c70db21e042d1813508d624bc27f43d3943610ac53483d309f6222c5428a8b0f4e2962445c5ad0856222c5388a5d153a0cf46f993351521222e2d6842b145a0d1452987a714b637cc52b43d389f6288421589f9085629a41e98a0d14a628b21e9c0910a6604d41e981511116240a27dc4fb140937ce2d188fc9bc7169c1b183651bc529a624b848714d123f61b3836306ca14cc1e988fd258224ac236964d09ed35961cf92e50bb200341c24a2f9e2a479ca5d91fe93cb0d841b18e331c4e52ec6b249d98c8a0a4a26dcdf709b523fe1c18381001a403226dcdf3083210ac1b0836706ca26bc2c689f9091602441e988ff120a248c21684db09ba03043a8812113b2279451780a11dd937de215853b13f10f4e1b0836301220f4a6fac0911add37ce4d78df308560d841b185cf13f237be8ef91f7012237ba6f9c42b091627e26f7d4bb1e1937a60908d6e886f0d0c51f442b886e12b450d89af085628126f0c781126510ae21b84a71bd213ec21589ff145a165421b84a706c20d8c4ee89d901a603047c883d91f1924ce09a8a1e885710dc25389ff1bd2289c1878591085513ee19584fa886f10dc4998a89144d24ce21b854d0a4a37a44998de1144137ae17094b29bc30d845168a27068a28fc184831f13ca1d8409084e1125227ae47188571b2124ce2a68a211bd20cac2a38525141a0d9c1b185a50f165854a794437886e14942a68de91bc228822f6c25327ad13eea7b89131bd510de4d78def09f61ffc6f483670b1e17b42d48a2d1266286cb0f89ff0ba215c4ac889eb18f6281447185a708f638ec21b49339bd20c3c9228a0488570d841b284910d3a10aca9e45ed941a13ec51685a51bd214ac3ff836706ca392c43288db30e913ee6f4836706c61e9c4f58a53281a28343c0852b026a13ec2f689329bdf37a46f78a209be3229446c834c9bdf14f46f04ded88f253326f5c5a706c60d9437097e89bd305944f84de78dc2121ca664de5b14255ea6f1c8930dc2535262ac59318a937861b083670eba163c9aa960a89c70c5c9b844e189c2156c27141f1853207c26efd7b9295937760f089e29bb725440b14b23964611dc5954d598b8255d43524d2f838a0bd412c81f71b16012c0144cb7996e47ac1d89202996f0f241de91d6949737442ae8a4a934f071411d8d30840b0cb40ca82048bc317844d343a18a72544c1d089970ac6356265accb7196a1d946974dd9809260040924dd5887e60ba33fc653011e53bc38d8151020606e40db87db0fb219fc36f80610c0e64ba6e9c973114621e4329808f0d4a53bc0ea81b89ba30cc424286ef131537263618a7a93b716244ed4dc7837a3e12009c3390636165c0094dc5838a08da642c2fb25192386470892711b2493419585a10b163214ac947b98d3a1ee26e1d4f7090e4a5a6e0c121171926a639f87cd1ba51a0e30986830be5004e00989a893a7004c4e949d78026275a530c01314c104ae009812a9447004c5114a3f802628fa6dfc0132fc93556009988c8f8b004c3e249678026259a4b2c01312c9257e009895e8cfb004c33e49518026254247cc01311f123a600988e8918b004c46248a18026228244bc013112d21ce00988729053004c41448238026208a3fec0130ff91e1e00987868f07004c3c1477f80261dfa3bcc0130ef11b5600986d49313004c4c446cf80261b3a49fc013127d180600986008be7004c2f94029802600a20f1c1e30319019e03393fa9423014c6aa475b881e2842009c0130eb536f60a281491d3d36de2d492cc9b6b42f46da9141035e3c5a6dac1b503623af26d9c69f0906162c9284dafa1a63b840d7912e986f44c486c81af1dcd27be8e19131036243624a9c9531d6642fc0d9910a804316a42a4961e802730dc0b3801302ca00844f74c3786ba30da6d4c58b06a530de1ab835b186d369e24c98e081cf0c740734da5910a367646e83509b370d044094d93a88662724bdc73b0d021cf215dc18312f50ad615d82b5060d05c60b8802903961aac80481a88da317ac3684d8f80fe523230ec61d103113261db84c88adb1e8412d82c4886f1644207856c815f02bc21b93169b1708ec94449838b161d7c4c188e49b031834305881c9aab0a0c8344d47802200340a04d45862a5902619c32b0b4e20c461989a692bf0b3c4af4cf999f25c2a4e0c8071381078e00281e2804716840114c438776310a536c3c114d9350e17d9746947700147fb417782ee28ea66cc71f2211298e2d88a6299a70c64bcd483f868620fa2efc3330bbd0606304818081db0bf40764991887a2642507c2f9141d) (q (ReplayFast.packedGroup 6 0x40c080871b038202440458629018e2f244338d5110861d4c5f94dfb8b26354453f940d0fce2fc45e48497237119fe6fd8dd086c30d8433f436986c20da24b1c36112c51a661b0869890970d84425400b86c2002a469c36111a524d61b089348baf0d842eb484386c2210a424c361109121161b088449c032f5c4b68b649bff61d492094d09bfb0d14a0680d70db21be45f18a5901c20c74bbb89929a9b12b46a64dfb97ae2acc5be92fd11be21e45f1965f1bf3023c5a54db381c21b946d94dd19ba22ee26fbd8a12859295e11f8a569be7051490f4df18c160c6466981c5264a25dc358863d2d4e17cc40382a89bdf1534a9849cf8632273a6f1c23f2f6137460b282049b671a7424889850e320b8c16f92549b530d040b14d73895a1342505c1bd141528f61a086c3063a071411d9627147a5a7c50780cb10465bb45464d57812260d26a8c593094e35362a68a7e951719c450096db0e6529c60488f0c94bb1004322968094b7173c78a49ab8b9e479a483c25912a120ae35380c1132a265c4838927135610ba375c6eb105618c42354913865206f4b6b4205840a059a465c24d29d108161028bee909f343448994d0840b2fd4102884f1566585c402833714ba296c5f88a8b047207145f188cb17e636a4bb789472cd625ccb498b4a94b7585c52d8ab294bb2acc2d98805066e59449988a5d0632071411c89f9060e097c8748a69ae822d2a52ed61714b72fc45f1859f1b4e2d92484c3151b65213e1028bf51566242452e8a5b0472213a52eca8b14b627e411c81c50632162c19b8bf717c62fc45c985a10dc248fc18998f1259610744a08bd70d1e2e9c92692891b460b4494880c901960c1c3c0896704b2297416349f9847227e252dca5b16c924261028bf5047a29a4427c58b17ee2fcc2d08543109e491c4848ba694d32acc5fb8a710b1616842df8943249e28e45c98be30626205c3478d4d16ca29a4a3a8bd69a9b28e411e83192fea5d0c5d381270db21072534c58b0b4216fc4a1924f14722e4c18988170d1e08f49998bc90a82024440a8751128a22144a3890114d21b6439a864d07ae2d2c26c97c094d32d945c985a10b7e2504926841d10562e9c3c082d10fe62d2ca2f98dc840b2fd41028a689197162c5f98bf114b2126495898c0840b232c1028ab316fa2fcc5f884993182251c4b98be30dca4a0c5a54205919650343c0820517e62e4c4c1c543130508162d993210db22acc46583370409351618083170b664c8437a975b03a252ac007965b059a5f2a4c9d69f1325081618b880516fa2fcc5f1859f01c236a44a0925325825fcc5eb8d4316ca08fc36197b1188259ac5d381bb040a2d2a6a1c315140933d6b7d901d303a097a465c8cb17e2035c36c8ab316fa2f8c24c8da901c225044a3925310f225cc10481030e3606cc5a548cb8b6663643d180d726622acc47c86f5137219ac4658473090a123c24a8d0b19ea1de41bd8d552cfa1152465cb7d15660cdcb28970901ae350c2d998d90f022e9c5f18b93049a03845a5808f29d2040c42a88ca9a870b4c6be872916fa2e9cb838b4a94d329a45fa484f8b162fcc52c8543109d296652c8bf2953b12642478d1695230c4cc784a8b89322fc2542c0a12e81296e52d85a117ed29a65348bf694e312145f14a698b162acc5be8dd117c5292e2428a4a94cb08fc6be4a5d833e00a252dcda717e129664728b9294af1b0c9994a438ea24d22517c6532a3a5502516c6ef08ee534a513c7a30b6d28861908a3e943700442654a13ac6e0a2436493ba82830cac9219510822304440a04a0d8a724cda502d447256213c24ffc111047231746a1814180f605024fcc2d32edd27c631f8803280e574cae495fd04a6561a4f2c4830dc2621a4efc48331c123864709874939f08fcbfa49cb86fa55ea4dcc6451371271e30c8380938719b439e49bd8d7263324dcd2cd074e01e4a5549ad8fe619ac4d685f2935f096cade474f90065ce4afe831f0ede15c42b786b90d5a28d445082fb0e9e20dc37c877e921b1ea43cf85f292130b34bb74673898a5b3a1e9c6f518450d861e98361142511c62d8878302c50d9e34f8d4486c314e41b0436586161d84339834c86c71be4521436187a6284c2c3836106c60d947198e271c960f6c4fc89af012227921b2c3d314260d942d0890886cb28b41b283d302cd0d961b38a0d0b5e0f4c509836306ca26bc4dc8a1b2ace4c8450289df0db2167c24280e108e224342e049b9935e0f4c50984990b82250496089b929560364502836306ca167c23649b986ce28341b1940d0a1a145c8ff492f8b1635cc47248fd8b66004a1b3c3d306ce284a290c7ed10410d9e47e85a509ca0f4c1b083630b0e24bc2908e191c2a153c1f483671a99148647e892f0b0e169427283d306c626e42a78e2d0a420d9c6ab49b991fa24bc2c385a506c626e41b3c5bd06c20d9c1b18941128624ac49184f7028613724dcc9b91c5a0fd46a849b987b60f7c6ab49b5936a0f6c1ef83dd1e1d26d64da8ef907e63bea4dac3f507ee47e2290c073312a1482497c5870b4a2426400836706ca3d8a47ec3d306ce0d8c1b28a13145a167447e8a670f022504b3392c112561b6427b812d295603642388a0492070cf416790ce91fb0d9c1b196732566299a26dc12109b5222e11c85ee87a705941e989f08ce7) (ReplayFast.packedGroup 6 0x131428e43a182420e82712c2172881388e12f96fa996f1e7c6fd4ac9996e2b22710c5d90ef9385e7868fed01ea3e62706c13d02b21e0c702c6ab295133c624a8485091e33c26ccc485237136062bf98fb009d34962918d250a39355e26385b114c6148c692c54b25b6500c9504cb382425f023bdc6c70ef528362c3830b065616845064bf3838a08ec0fa429b832a0a6a4e6d4ff2aa62732504c58b0b3e1b942dc98c325051c2e095870b047e1f4c4d3c5b51ba11f4e063870b025635dc3b389cf18de5c6c4d3823f0d820c6c19b835f1a621fac3f681c9271e197c504853922390ab615692d48e17031c2da87d30d5e1544c148ab30b6a1c2c6cc47d397e62acc2da80c730521c2c131812b0fa62fe611c968297e759440958339018e0c6c4018e0b0b66503406b93311c3227c43448cf497e34c4c1b54bb98552061c411822e953b048482a4129803200340944a6b828640ca433d3112f811c2e4338a9d1a491abe29c853d1a4d10de41187388257031c0b3843702561c2c3578595095616b42e895010d7e2074b81831f06122acc5dc85532afa29acc5092cd00122f8c5c98bf70b4e0484826904308be5f42535c45708aa10449a883f30e7a1ccc386821f05ba5c4a385c4ab0b2a16b42e895010d7e207465987670fd21cf4399882304811abe2ca84ab0b5a1744a8086bf103a5c0c17b82f3275220ec357870b0df226e43a185f3127e154c6c084551eea1012095c167025610dc5dc8ab3018e54044a780d314d62f5c5f1847b1f3129ae55980c72a0216542568a6b17e22f5a535c0c7063e4ae43978a6a97e3253c7068bf717920cacb808d5682572acc0638167086e54044a780d3018e059ca8089fd0b2a503406b86f90dea63cc0958a81063e1c2c5f8881d0e8617cc6c082410e792fc637a86b90e46231416b8f728e17503447c87df0d7210c2327c1a10c9d03a601f860901d110de5f88bb90e16031c0b384371c0a2fe418f8bb9281a1e045f98b930ec214f46844e05a81a035c31f859513ba16b46598d511c0a1e744509407082256340e084cb28464ab2406c7610fb510de5f88bb9086e1c2e385880c886f2f5c06381670b56209c5dc8ab31c2e10dcaae83210db20d4424888df12e62fd45b24e1d9356477a70bc0c702ce165470b89dd17ed385e1228a6a98471e0468449a786421b044d38d7686cb14f409083648dfb1bf461195670ade58243d1879d1c2e386e3bf97e69c3331bc4504d8ba50a0e9419086bf1b16012c51e90689c2f22849874e1584b24f9a706c30b1725381606b940d19663812705cc6f1c0f035ca068e058f3a19f2701c121029d38063b081212a5937f63a481130995098e2c48bd68373023c32997c10372098c3ed4dfb8d8e1ad42f94dd18a723fa2696c761024206fa68ac59f01c21b9458a4cd58c8e1f1a668d29f04bd316e69694cf19a12fd63508718974f1fd44dd87fa951723b49bd4175891e1a740ba4a6b9566034c4a78f7a94d3212449a4a598b1616fc958952a8ad715aca0e4a1b8ca61f6a504cb7d174e06545a547d397e21f4c5fb496b83b60794183494f97ae03045b24867893234523e9cbef13ce2df2063c0c717e919fe0508eba82070c744c940c7840a19fc08180c71ba20c3c433835111b2236c926924f17ee0cac50487d317c6253c3c0896b288e2fca4b5c6d909562acc1878a8b17920244240891581423c32433cab313fa2d945f1835111be25cc5f8869f090e1c6436c955e8cff040c6e88e011565040e55982051ba2031c33f810310ce25ac36c830f122925ae19d830f17ee2f8c5a5808f248a0d445f888df095608ec4b588a325421934b54491597ee5f4c5f14867840a031c33f88670db237440818915061e0d3c46c924d129f2fdc4a78be2941320345f84867840a031c33f8dd10206245443384ab0d8608ec39c491586560c9c66a4867840a031c33f8dd102060c3c1a78bf111b24934406cbf711262f8a3e9cbf709ae2f8a0c3c8072601040e0e28103064e2e9c07398491725040e1878ab3069e237442888df12e6061c4fe81c50206039c5f88bf31696219c5c986530db21d7c3e94103861e2acc1a788dd10a2237c4b9818713fa040c5f88bf317c62d2c4338653090e53bc36c880d0fa71f4cb334103830e0c3c559834f11be25cc4fe81030db2219e5f88bf317c62d2c243928282070c3c1a788df10f2236c92788d9118627f440296670f022fc45f18ba716962964243808f2e7e040c06c8a6a830f1e9c0c38327174d061e1a1940b0f3a16acaae867d31b61e9c6a889fd10ce163c5598d512a161d4448a818718b629a248ac6c903f2187c2208dfa90cf2acc10c80a116960d1c0478eb31dce061416a467f818e374455982050cfe0d0411d81c513fa2f5c5f18bf708f6169c195987522f6236446f84ad249a21e45e4883125c21a6a33fcdd1061e2f5c5f896332a79031e6e880c716fa245455980d70db20ca497e88d924a62f8cb248b64818f19fc6e88205018e2df44338915a5fa23649268bf729a22f8a433cab306524bf446c88db11be494c927887917c6038434d8bc91aa2163c6fe469b81225ca2063c67f1ba208145be8ab303a6031a348c8c52819070650d8386818f0ca420c830f17c628245f8924501c21b9424392fd17ee245492888d911be542c348869b24a621e44b982090416))) (q (ReplayFast.packedGroup 6 0xaec0fe50d1aeda08fc17e81c9046b1c24ae98234a10330dc9d789eea0d7241c1834a718472071418c8a709f9f067c62e42a7854e3f3a622c805188941a6abe86749fff14e42e08945110a166c0a74fd3872e18e428f4fc98ade4f72755c301022e1aaa6c9d7b91681318ea038d92989f50f47ab828e9827313c6318a4b1825397e20484030c1e263a722d4a11ffe5212716d7b92e6611c22a0d55116a50ba62a082e8898b13143df48e591ca2e0a6c9ce450e0d3496262877491cb2e144728b70835b06b428d405baeda0c644aa805b038a27e411c833519a65fd42d8857f0cde1f9c512932518ba334454dc1630df64c22512c1591a4919be18c81c504725fd44fc83350afe16c42448a2502b219bc6928a5712ca29c653d8e5f03ed28962d8833518ba364c0b1466f82b22a6c28d4489863207144fc83350afe16c411c895520d20564692851b0f525adc94e95f51f9207dc008818e80b719bc2a5805b30525db418c8a712eb208fc0508c6f09121fa43f186771042207c31d85710ade07bc29181591c591226538805b18de1224afe876f0d6a24343f944898cde152c02d98292eda16d418c8a712eb208fc2448a249873611c96c4a718cde152cbb6805b30520b4c3f68d77091216d4512c4b71d5505a661b91b9144a122202dc66f0a961494bb689550632016c11f975905a60284004974102d1016e337854b2eda255473585b5096a0284538805a82d330e42cd81689d5702840048f0d209a02446e0466faeda0c647f597590cde31bc7f5976d06320b4c3a38eab1ac21b046bb85710ade34c43b387eb0a3207242f986410e693aae3378feb3052388e2da8d0f2d051d1e3cf90808cdf3facbb683190cde5d62358c01f00226074238466f8cde3fac835976d14ae19c416983192fea25542da8eab0b3216c419b86b1141e1cd4711870d0d0e54ca358c6b10d7a25944398fd30fe2201c3a38583060e071c20b4e23941e1cd43868e230bb63f22835d76d05a619bc18c8feb2fea16d4868866b0cca1f9418c85b1066e3f4c835851ca1a30b4c18c89551d56407c25786c30e6a1c342ed81c903f607dc065818ea1835c740fd466faeda0c647f5866f2eb1383686087fa8cdf3facbb68319066e16d486884b312aa1c2464184b505a65fd4337981d021a51fc0ac8e0d0fca0f8c28f4e0d8b623aac8648e0d080e0e6435583070afe2eec28e466faeda0cdc2d885b521a212d425982d306323facbfa8163027204f458f80cb21ba1f94337866925d23f4c28c50dd8b6a434425a84b32eda3fac1698eab2f120f947ab983d1cae07e2759ceb322fd435689291870362431a868cfeb22f64336242849917cd38362d8837b06fa3f4c486942114c6383428e50c9900e395c5074cb7903e32dc3fa50818f521f8484050c1880242dc204500d8ff240343fd50bda17a43e285fc74704ee1df285eced9035e44a24d9c7a9136542de02398a4a167470c77381b32261427687c91b1036244a2845c277060d42066fd881e9cab19a451185712b221fd4531876f0ece4b6472a4feb9fd638c2839c5b52eda08fc7f584b31a1e46e2837cee731ca46f2835d0e30a3141a611c97b919a1418640b8313172d41767ab81f49537500c54d505b8bba179433b5035a1a2147a638c301038e31c2817ca872859407e39d897b0e19406ebc589529873305461d8a4f1871403630d890c9fdb0c647f64cd1866a0c649928c5d19a24a7c94e93630cbd334619a81c52e764c9400c8cd0a013411478181432139401e48687f89fdb071411c8cd303ea3fb440c4ff7af4650ca7f6c1fb0c2e07d27f5c35d2ed93fa60c38e568aff15fcc0883069fa71314c088fcfadf617ca7e4c90d17765bea433c1210a72219c2dd485787a20f1477542658a7204842dd826510ae25327d6d88f284134e63b78fad1a713f16200804708113ef62d795669f671cec39c866510e53ec618e92769f5b4e8c99c4f978ae2590a7cac69d156d3e4e3b8866b0ff53e46322863908113e369238b409eb3302c1b58b848a6f14dc5f44f558b3e103c23b846c9e5755346ed4f0b81962c7a759d01f09b2457a3bdc3210ae21314410877b2571366e0e28d9a9d5717942ec87a90efa1fc274dd17b1fb603e47694e5f80964dea702d3651cbd2c6e1878c0a962f484c388921495cb2b9458d89d5162d2c7e70280c900512c7658e848308ee2c7a58ecb27091a2c72722c1c903f51e3e40281c50f1d02060408e45034e17641c44e8f966a0e8457c4e698f5e2014734825f2df62982734c5d90bba176c12f933c81eb3e5c78580f51fd5388e7348e23277139ae24c849526ad39a62f285eb2771399e343981e99df574c41e4ca19136396264fcca1193e1d946774ca18ec21d746504e65868a1ac435e89d68bdb0b3c2f64e638b3e2cb2730c57120c1397e59a876515f139761c4840484eb0c0413a4e5b830a5b4cb714e5984a60b2a72bc6c90d6e17ca702ce0500513956b7d8e2a9ca759dc8bd4e4f8b0e6262724c3f307f21152723c587189e491c6124e458102524c2024e4194ea170271cc75d09bd343e24c8485091e343a71bc87303f938d6050805480b71c2402d92169c671fc414287f89b2f55cc5368d97239d38c629c91bc9c5f14e49074e2d8b6a12dc2448e169c5719a433785f29bb70d046ed4e29a37a42540a38ee69c4f) (q (ReplayFast.packedGroup 6 0x3a3c9b29192988b394c87c461b816e016cbb6835d06ae16d45508feb0aae420430d947f1eae011400b84708c37079c0f490b307e60fe422a861a98730d748de4c13808e0e2255fc1db030a4e3205bc0b7157d2cceaf0904c957f016c0b4854b14252a6e2da84b3163a45ea0b4c5b508fa609205bd76d12aa016c18c85b506ae0d743848a9b02d260a405b84b3163a42f484e80a107fe2afc72a87dd196d186e58e91b882d3016cbb6895515361c241ae8357063205a4050854b0c360ff41f58b33190638ac2d8983c96672c74717416980b65db44aa8a9b063230dc859800503b6184418390bf02d22cbe2a580c50fe905a62da84b502d1186e3fd89ef201a186c85f96fa816f07a40ed80b7103e57f4409801118712b36bdc95a91c592afe1cb866903e12a6e5668abf15a6161c9ac89d493db0cc457145998dc6341a257cb071666491c59742a98012578436b8e8f26ca417a0f8c7a90c9502be31981f080b75db402d80af055212bc58f86c31b46372406483350472071418c8a3d01e20c1c69797f68a834c9437d83350472071418c85992f7221cc16c8da32cd512bebb680af04720aa46698335038a016c18c85b10a8203640ac8a710d7a12bc2cc88731046199c1cb89770e760684b55847305b2147c50c852513da2fca2ccc1872d3e0b622a0c335264a2a6c62e42a98b6a5db402d80af0b322c7c18c8239066a334c36586b718260aa42a08976855307140d090c90551150623983190b6a1adc99a82390bde0564c148cd3066a226c94e82a7059609644a880cb14f657d428f85252e8217044a1924f16a2150459f4c138b6a5db402d80af0b322c7c35b831904720cd436581c5301643340658e3f20d51ade0ac85b13052334c19a8239038a0c6416c89d714325a7c35b86c903ea395caf1884112a2298c2638523072e155a58fccd3066a4c9462e864326125ef2420c6cf12ee333cbda46cb838a5e8c0e28ff720b9110e37a90de815f1b2c057805b2eda2104a3f8319066e16c4c1497b902c65fdc09e94852942538472297671eae07f4364843508860c0418285831a4a0a42535c5b50aae284e29c918290835db43658337015e1ac4420810d02b2049480848418b62058cbc4813d1e151b2e365976d047e02bcc14805b063216c419b947f219a5ee40b1967f06ba04b409e94a129c23d5c5098fff13de21048dc4a139eae284c62746cbaeda08fc05783370d621b2c08690cd06ba056406c81250a7239043daca6b21291b2e19b85b102c60d7409e8b1f01965c4a12dc37d080907ee8598fcb12a502be36581590b325db418c9073066e0d7c057805b095e096ca3f877b0d965db4839805b015e16640ac84af04b617bcaa1974103f5096e18c833706be5fdc12d86b1021a4dec3da873527324e023dac6bd29e20a9c1a583010d5601dc165425b8e761ce4c5a860b0cce0a9c12d88728d971664bb6831920e60cdc1af85b1015e550c02d97b902c604f4bfb81a50d9650cc7ab80a10ef607f41fe90d503f7615c609854303f51b2ebb6907300b602bc365477b900635dc9c797650ed609cc33380148d970c6419b835f2f725fdc2d88163027a0694bc48ddd2f42550c2c38d93182614e49238b54895f16d48398cf1095e45ea153c7b30f760a9a262c4c50a3d16668398e2284eb1dec29140b7900607a40ed80b70d9507ee7c68b54815f016cbb68319015e043413a937b0f6a07ec31b80db2ff107eebb6805b015e043413a87b50e1216d418c815926f651fc2cc8db10bde311439081fb270207240c785d90e1936c62da976d0632016c0578275021a4dec19b81590b321ed4384835f28fe607406c86d92fee3f6462284730e4207ec9c086ab050601e46bb851f0a4a615c2e0894125825d04c2d8c631c8e3142631c59f29cd3116384873d203e1af43208e5c8f6b0cdc2d88319266a20ec3d787b519265fdc43986f52702061486f4599895e500cac4863f18c6407c732873c84eb02bcbb6947f066e16c4086981d063216d411f87090966343c11a933510761a04b7d8e6906ba05649bd82751649096e12d82ca872b18d41ca40b7a116207a057c0b72eda0c6405794050c6e16642f793350e1a07248604599815e18dca0280b700b65db418c8c930b321c340e481f703f654dc19b89d7941e0c646d8459986320ce4bd886f513ae5c8416c40afaf7202dc02d976d0632324c0578fd9305a166405090dd2eb2447c16c8c450e420fec0fc90030a3d311618c97590e7a1af436083550b62058c50c94e103ea0c043ba82908b33016c05b976d192616643908e9a8b335db419b85b102c604f4358805b0b6a02dc18c975905b202bc64994ff0db2283c39e966b08e612bc0e486ab0e1a060c32081f9009a101c292901b0b8225049268b55168216841978830815f5db402d80b719260c642da85af06725ec441d86f90dea275c16c87af10e65d940c2873d03f202bc2d7859902c6144c6224c9386321c24402833906be08d416c81c91925437e19c89d6a1bb31dc868c641203d3f6694d863f27a53f2e1aa8ddc9f733ee47ec81b11f95394e88d81b122e90aee199818683fb394c7ed40b7a1a25db411f805b063216d438484b31a1e20142d78339266a20ec4e68235111e176c34393e9203a0c640b1830706ba04f42868517016e079ca50909d0812601490740b7816e) (ReplayFast.packedGroup 6 0x2d5ca3a8b8486070c0c57742c9931608d4164976d12aa273402d8b6f1417553c605498b8b120cc44c5823505925db44aa89cd13b6292c02d833701a629cc34580d904065ee454d8f70939b016c4e68b3915c2398c52c49cd80b616242d0833113161bbc56c8a59165526fe5b68a4f16b1073e2c48b6b039e2d6a4d9c93b15750b26bb685b113660b244df8a690a6e03842a18ab8937f483c6799182859326cc02d80d31416273429b859f137e03844a082c91579282e02d85c1141603645468a729417016c50585c112824934a68847714ee2af2505cab10d163e824d9c5b12eda0cdc02d85250b8225049608a0b264220ec36c850d295603644d98a72941714942e0805b046a282c546c94710f2250492694d1157a361c5b74a73928e21e4558868b0201282e4a188a915622d8c5058bea94d314dc4e6859f137e4c84533c9410db2299a4e6c537139a150c6044a67a58226ca521cc992a563192516ca9116e11ed63da8ee6944b17f41de87f68887110c20b4a159b82002481149ed86ba30da0d6c1ad0a31277e333873a846b09e411a47478a723e8211ac05b046a5db42c480d313be16842df894710f227b43a38aa50d4a2cf24f6c5890b4216fc4a388791282493402d94d115621a2c082808f1691277e23b8f7b137b0d747c34747954a03045ab468b81822d8a23bcc211579110e3458306846b08d413cc477091e2ac211ad76d0b6a016c29c83390d62034c2d7883b0f5e4c8431f93350636200c11a86f50aca110c3bf8bbb137a0c1c49f9671295614347d092250852479a11ac5af067220ec990863f266a255418d8803046a12cca038689241e633490a83070a1a441c13982791a0a42dc592449586421d1a174c49505d127361988a2c8f0b06bc3c241e38c2e078a4dfc5891a7d12be257972c936711dc63149af936619ea23ece6b08f9258e6878b1c92af15ec6c047d380b61f4a48bc52714cd138e2cf89de89b714f426d43338666138a420c52b122d1c2e02d870a8ef71e844d746b787be52ea353c06d286519ce11c976e88bb169c22e466f8bf628522ffc5ff12c5186e2fd8c80803b149c00e45e7941e59aa2bfc341151915961e9831f06ee1b542b8881f0d721dfc53096ce8a830c3c5ef44898a72179a238c54329f50dde18f86d510410dd61bb837514d10c0e56a8ae706062bc220aca592a561a9c2b29468874b5d6c79343038b422962153c2a717850aa618f8773103d0a9e5cf8bbf0503150c0e7c5a1137d061e5938ae90dc62cb205bcced0ee217ca040c415039d016ebb6808104720c6402d80b73052061cbfa85ef0551061e05b98292eda020419a8239038a016c0c38fbd1b921b0c06580c913ae16c43c184711bb60a0411c8319066a0d7c33787e71aad061e05b976d010216d424486b7163d02debb6808104720c6419a835f038a186c05b89cf030e150409f8a710d7a21cc5dc82a703420c0c16540b78102186c7de976d04720c6419a835f038a016c2bf86732c4e278c4eb969f108215045f983a50d1e208c0ac80b930aa25dc6f894430e76147c23985250b822af44a180b7120a55e45584673aeda020411c8319066a0d7c2bf82d885030a0455e457f8102186cbb68319066a071451c857f0ce60cd411c85b1144a2594538467381025db411c8335038a5dccb9d461baeda02042da805b163a2fe2244c23906320cd41af81c512aa0b4c2bf8cd1066a08e42d884890fce2892140c5870a723a3c9238aa8816f619c590408180b65db4040823f0b0e0c6419b835f0b6a0a042f785b10c3614e405b8673100635846bb97650ae209cc3b58015157a255ca7d96130db21e043bd938f0aae18ec28c467380b65db4040823f0b0e0c6419b835f0b6a0a042f78a9b0c3614e405b8aa1157a16842de8943249e332c4ab94fb2c261b643c089cd0cce460c1fc873922f61a3c36188731646290c33949cd8e761cd450c91831f82254a4abc32f13d9186ebb680810b330cdc53242818012016caf0976d010208fc81142758dde2bda0fdd75f189d02debb6808100b614e42da8339047e16bc99084430d7a0c64bd88955266a0b640c281f9016e20ec55091830aae143433694ab28fe07ea05bc5af266a255a040c281305216d425980b7216a5db42cc80812f720564bc385b106de09d2040d0b52e5a546cb3f81a50aae003403d80808b33016c14098290b0e2c742da84b3016e42d4bb6895518de0cdc566815928fe0434c5a951b287e0e242a58d9715c912be85a9471055e147a140c0b700b65db414084af066627342cc861b2f71273616682a8895f5db402d82810a72161c05b9553139a069c25797690c7a2b8c5398aed166e2ca424189d495c702dc571976c8f5b06d48634281816e5db418c8c93196e0cccbfa87ad199e01dcc5a861b0501333ebdc8cb7aeda02dca8d81a5002e003419b847099275db405b82d115c70d5454dd51b1599186e09f986a8b331b5c747936523950a069da81a902d338843f940b780b6186c05b9829153502de30d976d06325d6402d8587016e14e430d976d02d251fc14085ef1926550c4bc8ae315da491c5784281816e016c1544169816e186cbb6805b142605a42c3853905020fe48bd82a90bde324caa184af09062ba42cc8b2c8503016c30d976d016e2a841aa8953196e278c0c18281038e1e0c8084cb78dae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25144288885128e25cc4518879128249341b089e72efa05d4699436197022e0c1b08b3c82eb05d4bbe8c0096571684595888b16732adc55d8a91154d2cae2c48ab713aa2a92472c27910ca14bc08085b511ca276c11f83192eb235dc2d0852f0b1216e44a0924d297e2cac3f69182965714bc2da87c10aa248ac593c78b1759276e11f83192eb235dc36089cf0bde1544c078009038e4154af0859b011e3c54ae580a303f1239643285a10a5e16242dc8941249a52fc11f833711ca276c5d78b23175a29944208b8896470714a79893905be1b6421082330d1e29c24edc5a10a5e16242dc8941249a52fc11f89db16e62d04198808f10625d241018e4093b752fc55448e5863223940e282bb13b61af44398823034225da4edc1c5047e0c646d18a7118225d62472c9cf0b42219429785890b72250c9278941249a08fc4ed85ef11ca5df45a8808f230645ec7e08ed296431d44a8781192f822cf24edcaa52efa2ae2432c10115661c2c4a78ab313b6251c43c848f1bf20412276c2cf0ede5be49d187fd12ce433a235cba505db200420786e1252253dc23584ed05da219258fd4bf16e653445d24af79a7206aa56bc7f9058a0b0c33296e085030cac1938cc8846b023c7204101aeda2b5c4aa810117c22b5c11a828102022bdc4b185a1155e161c2df8941249a016c5b08da717be2f5420a8fc717452bde140810117b52b5e140810115ae2f6c24c805b17ba2d84c6089471ba62d1a56bc101155d299e95886f085030a040808aaf0e8f12145ea4281850208d40808fbd17c228e42c385a1096e2aba140c2351f7a0a040808be0850308d411e81010b42161c55782810b0e17bc25bcb8f10ce2d1a140cbdd05022e8a20ad7b9027e61341688e24839f1d44188927c8203040420a81cf12c5105608082352ada16d4ba785b502021054259805b01a612dc06c8f9906a603045588aab15721d1cc6043538b122a8c5ae8b6306a61d1e533809c896f10542da84b3020252aca06850d1c5d105608081cf9f7a08d2080d8bd039e258c0e78ad7082a030402d80d30b6a04047cc84b70a961d1a080c0c1020230242a18ae59ab22d52080c0c10b12276c4a18947120a21e4b068b4f0d4255e408080d92f722fa41408ba4882b2b5c20a81cf0b6a059c02d8ae516de08d402d85b1068216242d089d316760b4c3b7808f03f63b9a572c05b16de016c11a89db128e251443c88a312e622144288b6904022dac521836116752b5e0e78ad7157a162455b86a1318e2ac256bc05b1545133ebdc813f0666088454c4415839e016c36980d3082a133c4c5c0c114e63ea2267c05b039e10542678b5d00b6262c5728b6d13b6250492685a100b62b5c5b48fc716c52b962d0805b0b1217b44e9441595462b942d08477082a2ce2572ca591575133e0e785b500b6034c2678ae515cf03046554ae5957a2ae42d085431365133e02d80d30b6a1b4c55184b3054f48547cc92e70d3a2db20e7c279039d0996188824d1a45073e267805b046a16d406981cf054e09942d0847715ee059a132c5b502ce16242df894710f228e40048ae504c90a9e02d8b6f00b62d742d085891472274a0e7c05b01a6133c11a8589054e073c573847715ed2b9e2c48ae701822bda58ec28116812bde11e8f7a95cf2ae41408aa8839f2dbc52181ce899f133c571c59f0b422fb2267c2350b6a059c11e85ef15c2016c06985890b7e2b8c4a189471176248c43c8009099e2b96060960d0b363d12267caa715422ae4af095411c02133c26d4ae38b1216d40b38235047a17bc02d89d295c30b44bfa82f527ad2b7e19d937095bb50f4bee4adb955203045ad49df8df6277a56cc2cf20c92b5e5d58cbf16b524263728908840f0cb40ca8206951b54cc0144a77836a5d22337cf8f1e763d747b68f9b1f1218d41d781b10cdd29ce35094c89417002482a49d39546123c2d74265954e2aa45508311049a05ec13245af95462cec4338b58846b08d45bc8a0b2eda08d42d7858530ae274c5f04a0b846a2abc5258bd4939b0d747f1499789323124378482b8f0204fc1b745af846a5db42d7882b12aa2f82415d76d046a16bc41585b100b62f542cf85bd1282494c55780e116c206f45f09321266a1b64bdd8ba29057150c5ee46e38b3e350a2d7c2350a720cc4a7d86ef17a90c0e371847085931bbc238423584f208d42c4976d059216bc41583030182105464a86a1132e325c4aa8c99318e322a4cbd8c112862414abc8c8a882b162420a4303905616bc02d82352eda2bbc1818955132d20ae2d7805b16ad16be16482352eda20ac4e685af12aa282c4c5c95500b62dba2d7d76d046a0b244e6898b2a9e20ac02d86d301a616bc2a18c068b5f0304aa785c12aee251c06c89731816300c2d7833929565ee45fa86a12d2a080c7b7498b80b62db44c58a438a862daa4c5c5c11286493c5b58b690d3a262a4e6c82b00b62b5c4e68955157927364e68abb132f54ac4cb892731822ae24e6c05b15be2b74c608943249e262e3ae93489057016c2c485a113aa16fc4a1924f10562da4aa78c0290572cc4a958ada8593016c11a85892eda0b244e68a7312aa262c64c8a4310563192539c23500b60b244e68b5714d2150c64b9475191129a62e08943249e54ac5c249cd95de2b5452c859f15d1262e11a805b0592209c181805b16f6) (q (ReplayFast.packedGroup 6 0x52ac1d28aa8883f077c2c481011566034c2ce852f0b7a25044a18923001257846dd8f451b7212ec20f84dc86db04845c9429ba49e300c5cb9551180107d6196829a83bf077c1b681f52ed91a160ed89c88bcf44a40d991b08b5f0c74402876f2bfa31bc35a8a3483eb03fc19c831d100a04042da86850b5e071411c867313f21c04b9f89e30bce07d425989631456036c5438aa1282631122d7c10101fe1624559852f0b3a16f44a28851110a25044618aa9026a50345508781054205442d781b305a603148e146858b122acc297859d0b7a251442888851282230c19c8a652c2e50343c08aa9026a0a840a88aa10b5f06540d9968715d90db60ef858902020db4559859d0a5e16f44a2888515fe2bcc09a8e0286db077c1b6828d0b3a08e418c80ff2c2e2ce470597f686db040407f81df15661624297859d0b7a250446185b331b22a945548aa10f025caa0efc0ff100a16bc11481df2ed90a26402831d1e4e071c19f82532df606140c188c512ce599c65094aa83bf03fc2d7831d059a378c146833f0202077ca0689f101ad077e07f831d059a378c2c4852f0b3a16f44a1924f04a60cfc40281010b6a16ccb288f2718e217bc0ef81db05160a243a885512bf60db423986851f2a2042342cb31166a130456845b9970a63c45c045af81fe0404559852f0b6a594400495e10aa24152276c761306513064a28851128e25cc32992832e1a5a1a246c63f132511ae0e58ade85db094c19e8813038e0c74b7d84ec851b040455941758a5e11920b8cf27059e1a1492d96d2829b103c01a40ff81fe5db209bc33d059e094cb7c831d2df61ff48678137027604b497f808f029a0464a8782891382060c0b88f2681ff05d407f41c3826a58b207fc101157a03fc23b848f17ee14bc57240ff957a123c2c4870b0b3a14bc2dd8941258203fc0e1828d13f230145c38d1517d90a365aa848f0b12219c5ce41c38b122af4385852f091e16742dd8945110a0a3417640bd913e02f406e81c2851b03fc2c48abd0e1614bc247859d0b7625144288885051a2d540478c092f8204640a88d01025a1d44c1c836e851b1624385852f091e16742dd894510a222144a388a318122d5460281b9173903fe2c48abd0e1614bc247859d0b76251444280ff139e0bb207fc337047e162455e870b0a5e123c2ce85bb128e21e44a18923063204042da828d0d8235846bb97590aa215bc4ed846b05060a140fc938120aa02e46a380ff214511ae60484bb1c022e72146c589157a1c2c297848f0b3a16ec4a28885051a0bb65d881352c5a2d52146cabd0e1614bc2478c09051a08fc08085b5059a2d548a697752706452a146cc0b125e2e7213cc79929b505d6146827910ca16242d0852f0b7a250492694bf02ea11ac1768adb1ab22d02176c46b01a616d42468ae70b12168429785bd12824b0492682ed128512362c485a10a5e16f44a38879128624144a092c1249a200424680c12c1a36247cc8fa113a23f0473b8091168a0fe45a48fa7081e1bacabc88a509821a62246c31b0b4216242468b6b05a2274c12995fd0ede25c2246c5a10a5e16f44a0924d2efa2d5c11e85ef0b5d11ae2c485a10a5e16f44a0924d12864b0435585890b4214bc2de8941249a52fc5548aa306362a842358aa5047a17bc5539851271511ae18d85a10a5e16f44a0924d297e2aa4bbe989915721e0416889e715422a8c55398511a390a360ba88650a5e16842c485bd1286493c146848f154654ac55d428d90ca16242d0852f0b7a25049268943258205d4069828d08d61b4c2468a5905db2da41768b62891b262c5b6446b90ca05d423585a10a5e0a3424685b91472168452c89be891b1684297828d091a16e65b680c11ab22d4a246c5a114b254bc5b5446b8b4214bc146846b0b1216842de8941249a53445f5954f16c511ae2d08b5712762e12146c9b3154505d6472848d10ca168429785890b72250492694bf2582250c0ba88e5051a1b342358baa8d9b08e40e283190576613436686d9127230041768be88d9b4c944bb8a71034237ea146c86511ca168429785890b72250492694bf051a219447281750d9a168429785890b722504960924d128627fc4ea82ed16f527fe2d0852f0b722504926831917025df4c4c8c010f020b445a78867172e279e1298af68d9b168429785890b722504960924d12861aae55b82ed156105d64728175091b12342478ab682eb21942d0852f0b1216e44a0924d297e23940ba86cd175e08e42d085890b72250492694bf2582250c19b8b2317562eb434e89f90d551b362c4828d975627545b941758b42219429785890b722504960924d1286239419b81010b6a05d4445828d05a20d8434786ab18060bb45f546aba49e16842c4906105da2a445c84361911608e40e28319066e368c53d8a7103ee0c1c543980300963d5c4ff812309662c92146c88b04722cac2d0852f0b1216e44a0924d06321b2c146974116a50a3611c85a116462e645488c0082eb21944728b2b0b4214bc2c485b9128249340ba828d06c23d64601428d85a225144428319066e094cb7c96fb0ffa1b340d5812d027604dc355828d023205340478b3d13ce2d3a146c25305a25be418c828d051227040ed8f268d57283c7938c712cda1aaa1b0c5a10b120d845168b8086c3279c4208b9682eb168429785890b72) (ReplayFast.packedGroup 6 0x281c25b44c1b0f2311c54944b78c824b6c118448f8ca6354a232c40b0c76100a1b0d1651ef610948bd42eda3423e1c21291b8851b503414687c284f32324103409d8b76556c4a040358046161ca068781006a14fc2ce814d026a0e944a04035806a02745d14171813a008c01a810104f204acb79817084f3008c2d98035013a04042c398d900121e0413c859d029a2504495848f174509e6559870b06da253c0698f4482e32e3c5d18933176902760118035020205c413c809d05522f6c5eb8bb50a5e0bb2154c3d301ae503437c87b1118a1dfc154409d900a0c7c793809d059a503434487b7118a1b5415486172da509e6011965104f10bb64908aae84f300d408085b50a721544004905502eb04845c74171aeda615c01180350202031c297814d1286248c927965102e205d45ef8bdd0de22d8426082890ea2046493d417597b6585c5ea8aaf16f22d1c0708747046905c60119651020200d42c480c6804700d45f0817502e2008c01a8101025614bc1318cc71976248458142638a5e1684197879904f2156cb09402384c6008c297817106c205d401a833d05da0c7c12982cf176a161c69c8d6319fd0bb62d08035176a2f6c5c7830b2fa21b845ea402382e205d401a8bdb0b0e05344a0924d17ba1e2c011929119c5098e0b88175006a040468b8ce504c627946854171820200d40ba817105da161c0a68941249a52fc5d142ed9a2e331419782630a7253ec3708d0a82e314fc1b081750636200c2d0803517b6119425b82ed0ede05c4afe44b78b0e2abc24c84b688cb161c01a8bdb029a25049268bdd0f164a445ea4361b0ae040401a8175018e14bc1b08bdf08ca23845da446599ce15042324361820200d4063814d12824934a5f8ba3006a05d408080c717be00d40a68943249e250492685a117b60dac37884ed05a20d845b088e916f10d86927803517b61bc408085b516c22abc24c8b7906c21a3c5c78313259513b62c482cd16c219cc5bc4279a97e04d413c42e7aea258b20bac58705ce00d4080817517ae2f84297814d065633fc4a6878b0f32238c5ee8ba331722e3c172d71b05c905d62a08bd702ea2f82173c58709da14fc2978035020216d40a68945110a177c32e971b05ce2ed232ecaaf171e32cc5a345df8a7e13b401a865d176a05344a1924f128249342978337062e0b4c51c8a6517c22f7c5bc8b61297e6264c578ba30f021d44129836f0bbe1fcc9d18a3b0515197629f852f006a2f845ef8a4f171d13b601a853f09da2ed40a68941249a00d45f08bdd297e5df45d18b79047a17ba2dcc1cb005113b65ee814d1286248c2768b8e8b132f745ef892f171d14fe080803517ad1376666848f826a49e208fc3d31aea35dc6378e190ade047a20fc92b2be10e964959278851b035c37a9617281a0d1440287430e9635dc18381d12ce20a321a9c3191bc50bae09a879924f10b9e19b831b0ede0b4cafe97391afa25c4396872f0ade095412b87f30ff607ec3bf854f0c8a1014887936f051d0b9618f876f2bfa0b3c1298970854f1d94c1941df92ce376a0a6c59d14dd047e3b388370df217ca07fc31d1e4d00d6c5e976d01fe04040ef8035023e0a9c18d80d3091e16242da82e51f3238f471d894f0d161674297814c85cb035c2598721185223e2153c0c70b3a14bc153961705c90a9e069848f0b6a12cc369898b054d0b962c4848f0b76251c43c8943249e250496080d70db20b94a958a691b0e2faa172cb631b062d5a08fc0ff03be00d408f852f091e04042da80d30aa2483c7d084b301821a2c1a9961701c22d5a14dc9932eb60744146d65b295506e6ae987070c86177a08fc1010b6a253c0698539017b15447d04035aeda077c385852f01fe16cc24785b5063200d4a0680bd18de4cc447c87870966207c3ef920e817b0274a06863f0e1614bc08085b50aa2483c25983191bc635dc4ed93b0806b077c385852f01fe16cc24785b5006a585c25980bd31b2334c3f3920e817b0c6407f80350f1e092c0ef81012c2e08e40e2870104021c2c1a281b9017a264ca0640bd8b1214bc247859d0b7625144428943249e250449588c3129a0a3414d840f05ca301c5d78b9b026a070cb6c879129660a8408f811b09fa0bac05e41b98b121c2c297848f0b3a16ec4a28851110a251c451894311160a6c1738c0716a606e45cd42e7928e25cc4a1924f0d3a5fec5cc94ef167d0b962ce97fb31e22e645c482df1bd50a2618c8288806b077c2da83a509661c2c297848f01fe16cc01a98d9241e1f9c8dc40358b121c2c297859d083e103c26e82e705ca00d2144c289059a3d6a26ec5890e1614bc247859d0b76251442888851286493c4a092c10b7234546c180e11806285c600829b0db21ba43768f550eb6205c40a96670d461d443a987810a7e25642608bab03861974b4344c186320a2416694bc883f1624385852f091e16742dd85b3068a2fa45f384c116910e9618c858903be1c2c297848f0b3a16ec4a2888512824b0407f85b3020208fc9908de3281a1b6420f80d92fe63de41d2441fa81a52ac09682b32cb6351c0a880cf2e310e962c4870b0a5e123c2ce85bb128a22144a1924f047e1c2c297828d18822d240e18ba4851b2fac5f495511721077e555841f03be03fc4028589062e0a342ce852f0b7a2504495809d281a1e04af8812d026a))) (q (ReplayFast.packedGroup 6 0x62f40cd836f066e05a408681630ace0d745668445032202842a591828323460c2a587ef0a1628544a981911591159e08685668bef17942ec877d2ead159ec5e819b06de0cdc566844509bb12247b080a10ce227ba244cc3728be42ca0b4d8bd03360dbc26e815900ee0b441ae951b1296122203bd8bd03360dbc19b894b0312111461b951b2f0e62d403b81a90ada05a226ec5b1317a066c1b7833702c65ee4237835d290a2a6c244c189088a430c3f7895288df62f40cd836f066e16c40b1813d2f72066c54d8189013230dc222cac1182e292c60f436f95e6326c5258ca281a32d8c0688bea853704d43c884f8840f126452241b996b6265c5d5419b840e5db40dc805b03360c5c45a823f00b6269a104c48501c211ba0dcc1b900690746616946e837350342d980130336201406b81d103720a6c40280d7033606e436c8781041212641b785390b8225144288b6b2d822db21b7c539132e2fac1b78297865a20aa0e8c1d1052e066c2d9801305372a8c0de8abb1572159c55441d181ae1bd418b880504a60b34199975b03a10a5e06b86f5281a18fc0cd831705361ebc53082970ef229ac164c4a913850a5e1ae8cf3052d0a6e31f834505350a5eb848d99091106e60dc8689066508266018b69062a06f4600829706dd0746a5581d1001e5f2a0cdc03501ae16ccc6c89090b32574c34387a3068a2014ae483011afa223cafe86d924ae5c2416989551f62095412585b5040a1e040cd8587029a2adc4a08947118625cc10484830e3619348598aa084ab51fcb454209959653a4582419b8b6a0814c2c85870b3a1e040a689411256066c242849909b9066e3c087c92372161c0a6894712e625043a787190e3617dc326925306023ec412a81250a5e16d425a8445075258dc13b81fb2166122416480e111aa0214104813503351d3e495852f0b3a137446a874f026a30aa484c0350b6a25542d998d901ae0d146be888f2bfa1e0492b88b70b6a08142c38909026a0dba484c14d083e250246ac0e12ab522de1a28d7d01ae25542d998d913721e8c99882d311f23e4c37a8cf32e221dc40fd8d550a9d22d61a280d7281a574c31f81c9132520ae0de859f01c212149cf88b7116a15744938cc28acf0c5414bc32d0ffe2814a4894470ace1e044c6899911aa599c92982972c7d1d3e04782c889e3162c164436f975e2eac5d2890916b50dae3c88b0a860753441b54207b17a081a164c48501c229d466142078592081c18180350b2e5ce46048abd317e1d3c6024303840e0b2401a85972e7262fc198836f1572161c1818ab686df00d42cb9739317e292c29b8a4b219a2f9c5f885c085932f0c01a82071a7a14e4164812b134a2c443c58e4e85930dbc588858706620b24586436f80b614e452583310b4233ac63481bd0b0e13c4c4c875512821e0465e9253067a094cbdc813f01b25ecc1654207840e20ac1b749a59496161cc4c878b19d520ae5558a4b176d0dbe5e18207905626941b7805b0bda26cc37794d11496268c5518aa91166081c55049b38bda0b4c19b8a9b09132e9492c8b4886df269419880c70a5e0dbc377858729f50dbe55880c70a5e269419882d3066e098c4d9859909122fac5d2858b2c2605343c0894308b20dbc92796e1315e1d44bab49b3818e14bc2d089d3137d269655e8c0b0b162fb42cf848501c22a5c0478b54905726cc4d2805b105526964ea80c6933f1e2c3cc8b08905720aca68899f134a493c49389d70b82290c2a1925d1571275e2428abb157222ac551482b8a6e2fac5f4858b0eaa62644158ba493ab0cc429789d50dde53444d289270b82121455c858708e1275619889d5029a162c5f549d592824934a798be8937f26fc2e049d3928249341b5c36b17cd270655b8abb0de22a8a4dfc499183216f24d9cbed1366016c0638abd0a5e1214070823516a926ce2cf8b6f1812350c605474f893263044a38879114625cc5aa808f2506194cb3096a4851b1d3c146498b838e52a2244cb6d16de2d8c2c5848892ef12642428c8692e3121465649598b162e6a49dc5a11cc52486020939c91cb2dbca5f8b5a8b5f0d142d748e189062cb2431ccb9149632ba22dc24d065a218c22d48c9a18e517c7b0945d118b461c452ca951da5222e0d98fb691133b6476e83c11da9207e42b881e90cb0bd4a62485790ca215c2c44865877e0f2c1e68eee906f46fc76f81b322592096782984f07723bda40fd8b31e052056b5e98a490273b8c81881432121204665a91ca8edf1dbc67e8d268217042c9b7480dadea36f47fc81471d151a2e31f85f2891f0b341298d0127464ce40928a9906de00646eb436386161a2c1a642eb891e0d42154c5a505d50a36154831f01ae0d8c37c828c896f12dc97147b7aafa0bccb7e8455127e20ea3d8c889029d1e8629e880c8f0f599441745658a6a15920e6c1cd25451dbe29985351a0515963c594c72ef9095e17d830104ae2c4a1b1c3630ac91d6e2c8869d0eba3f5c93d4753897638e23a3c40f0dc237b2376c75128d91bae18f8a3e8dd319ac35e873c8dab1b6401346cd8f42094c3b496cf2a1e4e8cc4746c7918a588235ac76b0efd13b6276839e8d571be45134699838a0cd411f83190d8235dc4eb8d308d174a04136465d84a60a422efc3210d8e18344124589a3b648241e38f048a7f0b7456f82da89db) (q (ReplayFast.packedGroup 6 0x16c426788fd0b6a155c1cb844706ee0fcc1ff8b0f0a4615f4229841b300d0dde130801d05e2200c267837706ba45ea1bbc261003a165c18b882111fa200c1a0835f042e08441838277213a0d62178c59711fa200c18b85b5104255243b986b306ee0bc42ab843588fa38ba178c261003a0d04bde813d099e0c5c1cb84352d1a1114251967906ba08dc1808add05e25f2a21ac261003a0d04bde813d025a133c2928507087a10e421a835d2372111e86681fb09062ada21ac261003a1114202808303fa161c49d85bd2d7e25121b7c483160d0a0e130801d2eda200c267859711fa0c5c2d885b505060dbc25a88212a921dcc3b586b3086a17cc2c18397097214e47268ff11c9647fc0fd84670b3e161c7b1444589464c1c118436f84c200741a082832f7a5db44018597062e141c21a931e850716d4130801d096a0ea4078976d1006133c2cb88fd0b62106414185392a921acc21f844702b20ddc8f38fa121460dbc31083970072487c8ff8a8f2bbd0dbe7e992e9098a146a141c5b504c2007425a84731006133c2cb88fd062e16c41a083f907da0fec4109549086a111ca99895106b20d6c142828300a90d6e1af8217216507ee5f6858703f50d662c38b55163a2d420ced3b703390cce7f891ff08c2483a178c37d08c90b36241849915610a26602849911c109562ee85d90f8d090e842835d2129081609b80c683f72fa45d28537248d074655d8aa31a862ae20d6d0db0be5066e3bc85c282e34b1c0d64137b17e00d203bc31f2e05007603b8b712eda05c403b819b00462a9400e8d3d03a21f4c2978243128a22142978b8704c62dcc09b8b3c83a314e40fd419b806a5db40b88077154a00742d998d90f460cdc1699321266220140e88e572b920c047d88255033507462da801d12aa16cc00982f0803b081455281d1003a2e0a121c9770b8100765c38b8116fa12643c5801d16f507461218803066e2e1c5c185870eaa2dcc166833303a25ee2102c0350b6616d40098243040a1674297835906b6162c0a68941128624ac4918b8309761d4c14d811905122dca1adc5b300262e121acc5b5040a0d645758aed15de2b542c38a67316d0d662da82f1840a14bc0fd424380b6090c0fd8aeb15de2b542718ae883f707ec5c242438a862e0a0fdcb81132e2d5a0b8c17100ee5db45b885b5006a22dc18b828d0b664c8437c940d068a07ec10289931a8a1b0c1a982cd27622e14297859d0b6a15449129229101e28145c141fb80b62e145c18b7b0dc62d5a0b8c07702e22dc401198bf170a16d4c5f8243040a07ec2c5814d128a22142978317154a2e1c5c182630f162dcc22882cd1641090ec5f81fb170a016c5718b571a862e0a0fdc5b5317e07ec1028599170a162c0a68943249e2504926831716ae2e1cc578b1f0ea2123a0fdd8bf170a0cdc2d882d30b322dec29c8b570b16167c2de8943249e62bc3a881fb03372a94b928b3c82e301dcc5e8b7482d31d3412f407783362a9c0b4819b00ee5db40b882f1006a60a45cd870b1732090c2978b91172e282459f42f1863216cc92b933131b216cc1a28275900a59bc0e48cf482e3066c03b81690e1600d4bb6982905e214bc02d823f281a1e040b8827517310bc64ac814c84eb00d4361852f0b6a251442887d90c9a1cf42548555034b14bc8c14171847e0c646f18a570fce0284c699741012230520b4c19b154e01dc01a85b3033605c4bb680130b6a05a4102852f172203842428235167d05a699086d9266a2e642a18168832306445cd4171833605c4553419196b2369c5cb4171833601dc2d985b514a6035cb2886d902ce16d40b88013040a14bc0b4cb5917220a5c5c4407780ee066c0b48afd0b0e2be4198827508e105a65ce8a4b172101de0cd8077034a05a4c14802282d31f4c0b4858b03220532121c49912e106960cd8077317a0dbc0d282d104862cfc17888c9230e06c453b42f18fde284a0d2c19b00ee069471842b78a72479c90f910320ce47fa0d2c1a5034f433455341a58a4a17040c8c941249a0c0c5ce418988fa635a0aec7a51ec25e1203bd8bd03360dbc03b823f0046295c050844506b202547694077b17a066c1b78077317e008a091c54b200d01dec5e819b06de16d403b820502460034086815d05a20d740d28d4712f24f54a65908522e213cc8ca415d801a05720b4c86315f5057622284dd0bee06a2091c5b500ee08140cd852f317a0dbc19b816902ba60740ac81230b6a08142978169129606242228c372a3662d4808856d1c260d6c15b416985a20d740c484452306431c3f790d5230e064c53b415d83360624222815d01420264338807113dd05760cd8445031201dc01198bd06de0cdc61b81690af605740c881a70ada11bc15b84a905ea0d6c80f81a305e10adea2b802308de12a4202837b0efa1fcc15b88970ffa1a24399446f9b0a0d6657a8ca51496329a0d3c5f7034d06463358665260a069cc50856d0be61de4b7e87310e4a5fd417b90da82d3058c2fb96e080ef62f40cd836f066e040435881690a4a01dc007810d0ace5ee41ac835d159a11144bc982d04be0644bd080a10ce212a486e8fc483230014886818a80ef05a4292819b0322056403b84af1296062422289530ce21f9433282930a3d06462d898bd03360dbc19b816308de0d74a428acd03125e8422241698b62) (ReplayFast.packedGroup 6 0x17044a1924f0b3a0344196831716b50cb629785c1128224ac2ce81352ee2027213ac27508de1c2a0efc25903bd09d61a981a504ea031c99a83a1180e150c8668baf16da17044a188bb04c909d62ce832d04ea24bc6d38b6a86a716cc13081a50b6a0d4c009896309660024599435387422aea196cc03125e3002150c1c506323fa453d416982d20a5e47e803484f32ae42388aa082d300741d0801d02d209e40638955180e002436b81210ec2417a13cc5b3003a06942978275170a0ddcb2898d90b822ebc3c08941049a0cb409a885884eb153c60341f58b6609d20d2c137052e585cb2880d70db250343c08955018e07d41a9823f1a7606920fac01d068e00d40fa8b7b088e2a945b984850b1602720fac1f515462aa413c8aa0852f04dcb0b801d01ae1b64a06878109e2031c3859335052e2ae45b58be9180e2e0c5d68311090a0a8214bc54313062e1455d8beb16da0a5c5d744f1ac2e0074237c54f08de301a1b5c7790952115a173c36b166d070e674901c813b04d4297859d0b7602744a0894501ba070a150c7ff049a0cb42b541f58a5e07d45a48b3b052e2d020fac52f011e0a84126813503e90a865d784f1174909e613c88ca83eb0b9c0fa41c3918624ac44282a109f213f40e181510986022c44f456b81c206f42b588b08b3f08ec950459984821cea153c925054d159e17b96b6813b167404e4551937250321adc35b18121e445d8454f8b3a34a42c3876128d660ca0cbc031032d08262cf8208853714d414d45378676558a28bc58f0ea50b2635d82c889bb1694a9244cf8a4a215a262c00512d50a9e2c782a6898314e4bec416984c2007208ac11502d112fe064898a8973001455f44b586762ee2247c58710cd120e3708dc288fb2b6c5d1419183222a9a08ec761097e0474a9644718ec2286a237cc79122d119e97c8ab88547161c2ce8aa715720a8c55d44518c8a5162223cb8511fa2dd221bc1870dde1b84575443586520cac5c3441f978652fc5cf4393973a52fc5c443779806126455d436f954e12145c8435f81da1a321adc799164d0d661978746862f2ebc3788baa81a343340688be685e33b9c63990d8856f618c33c428ba35a13cc8e642778e4e08da107d5a50e6508160d08e58832f01740d79263032d07ee2e1870283a3392433d41b9b0f213046238c43187901ee03d803483130edc8fc40bd8ae2541a03dc261003a01ec05e8a392ed901ee03d80bd1a7a02f452980c70b3a5034130801d0682035c3c085b50b0e059c18b82d306be14bc10f85bd29562504096841e80f702f42da8261003a0d0403d82cf04a623a40b3831706be4d8c4af835905160014107407b817a01ec169976c8223461c3d68ed282030114b34407b84c200742da807b0ce6059a03dc0bd1a7a098400e83410b6a059c18b835f022201ec0ac8217042204040dc80c50fea06242a780c707f208120c4c5b503121fd20dcc0bd04c200741a087710fba1fa40dc851f03f6031a0dcc3171b7e0e8c183827713d901ee08885b502ce0c5c05e8d3d04c200741a0807b02c65ef42b780c7122e250c0dc81d1056e0c0411b82f1282600349f59005051d0adec3196cc83a318dc66c949b1e4a1c0c3fa83f907e6170a0dcc751037101ee08885b502ce0c5c05e8261003a0d040e882b706b20c0411b82f100f6504a15bc111017a526c94e82b7165e351a15bd3391a81074608880bd0fd238c2088c261003a0d042da8167062e0d7c05e8d3d022203c410b810113de3d5c1ad411184c200741a081112f7a02f469e81d1018d04462da8167062e02f415b82bf0ff20dbc6a381112f950dbe2da81898a96062215bc0bd0f9209841b780a1290a01bca3c8f5706fa152c4f787f90a2e0ada1b7c0bd1a7a42cc0804359a7465f2a178c669293618f411b41b9a49e0bc413181b913810bc69278587181662bc5b741b98a5e06e20e8c587029a250c29781d10372098c6058c05132e2dba0dcc1b9175d0b368bd97451fb50a0e25489df0ef20b2421b42358b725cea102c2052371083e1298317041e2a62102c289219a098c1b78b04817b02f427285390b6a15441028c3902cd081605e84e5134d07ee29c90a323fe13cc91541d1a49e2702080cb53169e2d242718b3a817b5db405e8205017a098400e976d2c2e08f408098bf0bde08d402d81fb0b3e45ec24281d0846b14e408085b50952332a05ec5b50e1608d40808ab301a6253c35780bc846b5db42da82350d5e154461c8dd0846b1c2c14182f101b20b3411a42f1af72098400e83412f7a0bc41418359281a143429c82cd241d0d662c385b50a720d642ab80a10cf63fc49078f15243e03e458043598e1614e42c383a9059a08d471d8e3d241e07ec285850d0b3e47dc90d806508d2119c31892171ec60e4c94f929d09461d0447b8775242624dc90c87cb181210743cd42cd859a433455b42f185061c2c23982f101b208d629c83590b82250c927823513810d6629c85c11286493c5a98b5111562cea178c2832eda098400e83412f7a1c2c1788539237a0d748c142f1825a5ee423985250a1a50342e08943128a493c44283592c5a2702141d76d062e1c2c2cb828305e22084aa487730ed61acc2f9815906ee10d47e98397088b10247e2894a86ef5db4385828305e2098400e88030b2e0c5c41081590ee65524359876b0be6)))) (q (q (ReplayFast.packedGroup 6 0x13c45b48b5d15460d4446f897301ae1b64a068781068a0db42ca86eb09f24cd45b285351a121d4440e8b630d1e595227ccb5909e22d74242835111b2230c5ad832705ae09348ac9727048912162788b6916ba2a8c1b68a530f4e2d9406b940d16b61b643c08135247a287c46e8b59110a54845b6913b29c62d846a8848516bd13c65518b5d06da27f45ab832901ae1b64a068781068a2d8c07084f116d60d4446c88db24a622ec10582e305de52446968b6d0dd62d62278c36d16c627f45ab80e116ba0ca406b86d9281a1e0452987a716ca2d6c09a88af2479138ea06879d01ae18fc70d88f889bf0edc1e191ad2822468226ec93109b9133e150823d097b02b418144b384225dec4a844a5840e160a250c5d92f891276846902d02863b7a0fdd2df03f511de23b8be089372d8434f8bde89332da45398bda891f118420f448b8c1e185439e445b80f60c0a0bec3bb006206bc0be860713361fdc42e885b25d649840bf943b08b64fe20ffc64903fd081619d87bb040912162998b188027004c3b74471802632d2237c0131465099e0098266888f004c92544218026128220fc013093910760098bfc882b004c25243a180262ea21c9c01319ad0dde0098bee86df004c636436d80262d9a1a9c01317fd0ce60098bca865b004c5ec432180262e5218bc01317f50c0e0098ab485d3004c5a642e78026315a156c01309350a8e0098be48543004c5bf4297852e36745cf4297802605945d442898db2592213cd6810732100213ac07d00de1012077c0ef12cd08e613a8aad04722aba13ac263178a12045ea4263891611ec5e34259827e219211cc48b08ea2ac2104c0ed0465081e40388090be50316062940c83eb2cec0608b4683bf051c84241cf8b2a288a0d3c34328150646308867482d3207c26781690b120f0c8f04169879e62020a6c0130dae204209bcec1229603ec7b9412781f23f5208ecec1228e0f0c8a540d58eba1d8460e40b18eee1af469840ad802602c204fc7610a5228ba042c5292c164d4c28b407b802602b201ac99f05cd008e0098c8e803b5ff44bf8981249a22eca94882e802701ec06a85a1010a027c00e976d047a00d40098aa716b2008c09b895917360c5408e8b93029a16fc4a18947249e21e44808b91102e1a3c4558b9915c24ccc5c48b8d083a1a6c36c8469024e1934174414d806a0dba08ec035010a2d64bb6809f026e2e6c18a801300462a9c06a801d047a14bc210868f023a4ccc5428b3e823b00d4bb6809f026e2e6c0428959029a250c9278b5911562e62042c0352eda027c00e870b00262e7401182630d8602145c4409f823a162c40580d50b4200d400e8013154e2e5c0c884990e1616fc2938941128e493443c839326562e2c011809f18ba0364b528b3e823b00d45cd8013006a008c2cb80d50b0e2e5cbb68b912fda631a06ac03500262e7205dc6e1176d00d629c8034813f071418c82bb0342395c042cda3013d00d601a8587010a16842de8945110a293c55d81212f822d4a04fc33b038a0c6453d83070196032412c89511f9e00a2042c03500260e8460540358b0e5db418d8035317e027c2d085bd128a22144a188bb1282493404280bb0e16165c09080d52f8220845a081cf167503565548ab71f8e2ac205dca0d0b2e004c48b894112864934491841f0636161c06a40858b6a5d3c2c381690e16027c2d080350b2e00742de8943128a22a445d8923110a21440d3976d0636021441084150ea22d941b695411695021601a84190e160484be08b5102425f043d087611c02136c08e973502a61f5431285fb097a0214045986f2bbe274459d88e711de212c18888430d2602ea0d3c169006a00745598aab317e2adc20a894510a209e20b4d76d0b0e00d404f85a10b2e16f44a18923063603569b59832813f62f401a8013178662fc55e8c05040e004c55e8c05013e12642b1848f16a903461a0896703424a3c48382ca813b077c4b381171bb50076068809d003a0e845c240d181a2004c011809d026e165c06a95490b0e1a3c5bd98c71701034600e80d50b42034404e8b7481ab02740098b8681a3357cbff409d8a7203440b48137013a035400e41a581225cc206ac5a10b0e03542de4169813a16846948941249a0c0a068c09d01a2007206ac941249a53441d08bea81a316846948941129a493447194d12ffe2eda04ec01d07425db40098023013a62fc605409d8026302c04e801d2eda004c14480d5002625044a192c1013e15a46028bed0dca082204fc31b0026008c2cb81210b0e248c29c936b09bd02760098abc80b70d14b2883211c1650343ce81f480275db40b480d100b6027400989f9052d027670582968027004c06881690b66071411c83190672201404e98d901ae334c80e87e504561b2c4628b3e813b05a400980d100b6031c2ce81a5034e0c643c7824b0402256413a85bf1282251c4a288c310f2214401a8b9b172e2e645c882a117121e44a599687013a0b7c04f42a1838a08e4380833905422cfc05c86a4852f0c643c781c504721c04402940d055a334a13ac05b0546031a068c29700f6004c0d280d104ea2d642718b9084eb01ec5cb40d180f62e6a009c5b301a2004c01a40d186a616cc13081690402069413a89552ca2636406b80c70f021b6429780d106321e3c66994371a762a72068d0cd0a5e) (q (ReplayFast.packedGroup 6 0x27d42d6833d2c3e149438d858f09762e3440b971f059e094c34786970bfe0b1483b8969025a056410080a1168a1bcc27b808f0bcd040e0c9810305522ab419c89fd16ee0ca497e88d901ae494c1448bc682072ab419c819313fa2ddc1948bc9101649bc1278bcf0a6a4bf446c88dd068a503406b925310a22f1c3c086d90df21f54070820b0ebe06ec0818b8c849f0ce44fe8b7706521e9c5d08bc7026a03841a488d9281a035c92988c30f021b64934419397922014405926f06722f341a281930f4e035c5d0940d0c7e0c9c09a96cb0f02236450f88c3171a0a7c125824d2b922d7a126c58f06cd064e19c8bc9179a2ab42d58bcf06a2236446f892b12e6064c154869f06ce15642ad829b17422f1c24386d50e31064e5e48339179e064c3af8b8d063a0d1406b940d0c7e07244c94193979e14d419c83450b56559468440e395560cac071413181320284039840082370e2c37883ad07724582084c131049e046c2618108822b0e840b383030f9201ec1a9832104d20cbc08a82a30b4e20bcb32875f015a0cbc0c987612cc9045603d832106a60b8c18980ad032626844d188c711660454150882d0545064e7e382a2822b01ec190831105520c4c20e8d9b022a02b4401824d06a60cbc134829d0326317406c82a306b2379c196840d0b2e602202dc5af00b509ae03c94ca832b0e840ca82a084d30e8418b878d06a507de37488231f65070e7ea815920f5022e2d38c59011506f62d3852e815b02b40b340b5816a0c1a060c34d01820dba08fc799117e0b8429740ad815a1072067c1c3060d02b622d80ad037a0e84190824d05460c840908699054262fc196831b047e5d640048d770ea21b0418180cf122234341a9811f05b1033e15080e1047e22f4135817903ee07e40e380cf2b96043473c81d9811e0ba20dec2a907420c8405698bf018202b418198bf01a607640de84cf2f310766188824d03b21a3cc668751001204846b582691ada22e4a4f87ba83b30c440ec98bf065a0c4412688a7115a235c42a82a32a4e361c2af85610f770a844679617065e0d4a2f7c33d058e0b0c0ac8c84815b02b455b45c184764b422dec7e90e6510b6207847b085906262de85c1031217bc77c47ad9a6a533c66e478fa472463c389917881ab03543c78c608f3b1d84603479b8bba27ea0e6c22d039a08c23c7c80b01aa1d9460d4223844652723c4c1210a565f02060c30301820cb23bbc1d30e171c2c5e24773884a4d3c33084148edf18240bf47559eee3ccc0a28f4a8ea70d345da474f82422e2a3a0d6f715751c6e5e88bb310f62f4a385c34d1559150e2a18b170e261c5491746f1a2fa312c8b446efa10a460c0a290228dc712441a68f388d931b5c00495e11c0a40c2359d19923460ec476c46afabc21a961a681748d3754d471a434d81820aa2071c30d01c60d32349c5a90a92006a344c58d2ef2236a339d0a71e32050c82c465d8a9a10222eac6c90ba9181e3038e831fa206bc7e146078c0e39f40d88e7a8c0f06d444545f78d0e115a2f7c5c1076a3c3a2f3cf0d08c23a222eac37b274d016602c84610baa123a2efd0f9226a324475c45c18b7a06241e583b31df506261e783cd031116fe8dc91c3079e3b9a2dec825309e0f441dd91f2891f0edc24745bba38206c489745b9818a4fa22dac3e9295d168618e865c85230a4412982da8b3b179c76c40e785b6039c16e458b876e5bc22c4c3f30cf5161e17997048ad716542ef454f8a9e365c53689f28ad346748d984251f05158ea08807d2af5153e6cb854f07860eac77d454f9dde0edc8e94543a46e48c438b921686cb1764c32408b865614f4090830b2ffe1d84a6083651bea35bc46e8789011e022c428986f0fb507262d582fd038a0724677940a89bb1374a79453982422e5a297c32b2ab114a62ca8a408a4f1514c414517a17652ac27fd31500fa5234b3344f9a31a34648c34485a64e4f84524442b8a9a129c00d436d82b208ca154c2a9090a2dbc1b6816515462d74195830b09f22d946888b6b09fe14942a6842a89ff0aa427c8b6504c2002409084fd8a56415227cc2a906da05945ae830b090a2dbc2d684fd16da145c00d84ff09f1145e154836d02ca2d74185848516de0cac55185250a8e10ae2158b5e89ff0aa41b6812104c2002455185ad2c3e12b45b08b5f0a760dcc048903931ea3a5227ec2a906da05945ae848510f62dba278c75d0b1e6322154caa3090a2dbc2788b5d05520cac27e96f716d913f61b6848516de13c45ae8b6309fa2da45ac8595063e208403b92b90ed62d843bf884f16ae0aa42788b5d16b212145b796b916b6588c5b2813f040913f69228487061244eca8f85952ad10aa628b8b6506da2dac27e8aa30b5a2d8c1548b610956587c2a68b5f012212041c684fe85532d8c28b8b6506da2dac27e8aa308f60aa42a684ad0a56483a154cb63154611ec28b8b6506da2dac5af853308322d641548373059e61a470e451786da2dac27e8aa309e22d742428b6f16b254845b6913b0b5a17b42a48b5b2c3e5b2c5b088d911b61644926924f2e3e1d445b185a72a2a1e045008b5f0142634227ec36d09e22d742428b6f16b2548489d84f996d249145b142a996b612145b788e5134224b415444f182ca0db2242c36d02ca2d742428b6b281a1e042788b6d22765242278c48516d6) (ReplayFast.packedGroup 6 0x1c2c79a41ad8e625a1209bc1ad10161c3c04e80ad2a025484105854d0142099409b8009053657846e08091111104de405870f013a02b4a8081ad01a6082c132854d2a420024144869b0b2a059405081030cca1fa43f1872d0efe208412e82f70afe04dc11b428990161c3c04e80ad020616f421841ad82061afc0d6873284cb202c387809d015a15340818381305e5eb4218420b90161c3c04e8a89015903460d08240813b082c2ca809d0d721ab43fe86c10d7e0b9408185ad067a002406980d10ce21cac33295d7261a17443bf869b0fd21fbc12e980d0ada2084b7082f70afd034604e86bf04160b9400481650d82040ca9a80d104821cec6358dd5014209946e0859b0e0a42d4858426581a64084799901905123a2a11bc0092bc20a72068c2650416027435f86c101a60b9400486b90d5a1ff408182370e7631ac6ea869b01a2173c3f840d1846e027435c86ad0ffa040c401876710361dfc25a81cb01a108de04e82e50d8254d410586bf01a6002419e85ad0b2a1ae435687fd02061cbc2e8854d0a420284c178055046e0abc10b8162846f0bdc19e886501de08da14ec24120450996105809d0d7e1b0417286b90d5a1ff43fc854d0a9260bc3f987f9001254d405082652bc23a74045809515410a6e0698f351d1a40ac812828987921c2a132c0a101a60024132859b1e6a3a34048870a84cb034c047867f1a9e39c496e8d370e15082e04e86c10d7e099204ec09d2a020a6a04ec103013a62fc0d687330956059a04ec09d05124ae204ec09d053a064c3b685f30ffa040c161873301a6082c17282f505e60bdc18d800902ce0b14acc8241034208dc43284ad0702028402a80ee858b20a4120409d813a0a262ca8288813b55240b3810325725524161873304160b9425685db07020bdc34685790afa02040c585cf0482034c162827d0142015404e42c584820bdc17982f50ff20b1410b815905810b1611b82bf02c50b0e14e820b020619ac39886650be60b0c120816701da1654218868d0fd215e42e842c38cd6199414e85f30416040caa498cd047a0d5c16885730fd21f7456b83010d190a763b3877b0ae22072105d84d0416059a0d6c6650cd6040c6a497030ece0bdc0d6420b82061cd42ca843125721fac3f487dd05ea0bcc17b82c506da2b5a081c80b0e1e040c056820b0537273c0b3420b8206082c144c80b0e1e02b4132c2e50356002418180d301823d12105d8bf02cd06ae090832082372054b404103823616544ba81030e3e1fa421841038a9a046c34995012a42040c6a4843100121c8ca5181ab1b821c2c0698f32835715340818d49086260bc08d81aa8207040c10587232aaa5404120424f8852109c81b420b82361a4c2a687670eda528c3f681032a0254844bd873d0be6197c35f982f0d5605740d58c0f187630bc6068c311b8e2b1a0d5c0a10a9d046e405870f041602b42e7872110161c3c10580ad0956540425698f30e16165495c82f303561db41c087250e52046ca519403291a16a403e8162841706ac3b3876d0e421c943948803041616542559501095a4ae4c79838105ea0bcc3858265023615241274265a946500cbdc411b82363134378424f8b8a1f7c3f682c3058a197c343927284171ca4c26816683571c840c9d8cd0862059a081c76d09f5022e0818bd10672022c5e79521171a05945d9830b03262f340d5820b17a506ae19c808b179e040c5e88165176654845c68a530f4e50345e48de11741064e0458bcf0672040c5e88aad02ca2ecca908b8d0b2a540427182a917a6200419598b911b6238c482819317921a4c2a484ab1b8200245e280d30eee2f1c2c68d6b1e76169cb0784cd0859064e0818bd10672022c5e79521171a05945d98aad0b2a138c5e9832b3172237444287891689022e19c819317a6022c5e481652c462eca045c10317a2022c18f819317a60ce40b28bb30656200c1a888d9249a2f1c2d396b929a220bc5d08b770f020cf409f97b90356294472c408b83262f4c19c816517660cac5c698b911b249340458bcd11262f1a045cb8d178e0ce455681651766040c5e895010552093c5d097b901b21c3c0c98bd3065662e446f88790115093e0c98bd3067205945d996b9178d064e0818bd1067218045d9940d068a1e043758b8d06a22374428819317424cd4a768bc88327040c5e883390c022ecc2ca89dd05520d4446d88bb068a1bac1328b8c8207040c5d981650671040e081819317a6093c19393351741093e0c98bd30206093c5bb8a532d1e2f3a127c19317a6040cab696f7179d064e0c9880b24de14bc2d38bc68327064c1278b768327064c5d0833902060d043c68bcf0a921e042d48aad101649bc5e392452fa62f3436c961f178a25b45af859f0b824b6cc214193901649bc5e385a706a214bc46d8781249e064a127cdff178d064e081813f104e0d1c405871b2c162e344818bce8207040c5e9824f178a2ab45e3884f16ee064c5e4834710160a240e2804f0b4a202c93780ff17421e64297424f849e2f340c9810317a60d1c4058bc71bfe2ddc51e82898e362e32127c10317a6202c937820a8327040c5e9880b24de064c5e6820ba48a2f1a0c9c339155a040c5e98bc9055225b45e284ab2aae1e2c5e7870f06561694b0e88d9249a20c436c87991742236c927892b0f2e1e04405926f068e))) (q (ReplayFast.packedGroup 6 0x72e2dd90d2838755f49714169a01205a40a281491d450696324863d058505a68228ffb028e3a4a0a6c1690816022a08ac115229504f676781af224504e621396fe823b04845ce41158e2a454a078c705011502561c6808a80030ab42378919000257aa03eca79011500d601a8ab280f751e4ba540238dae166c06a903080270c0403d80130b5a16cc078401380f60c04011844d0d861aec35f8013011612a403e834131420254966816301b2106c49082c30e5a0b6c0d2407d868217943339769314202544ef81631eca50cc10b821108364e7416d828f00223aec191825f01aa3844183407b804610f42278013011616c403d8667072e0a6a03dc6bb023a1de2011c013011612a4011807b28ae01f411e813d00f23174c50407d804601ec009808b09520d0408a85ad00fa058c13584930e6501f61a0809500fa0564a6585c0822b008c03d813901e30c0c07882d080f7004c04580231f7a0e642549443286605340e181cb0606059c11e807b022a0b64bc282e683970e5c2d885930a8e298c476840b1bb60dec21d85110949070e009808b00463ef41f381c302ca0ada0e1c5b12c3e059a0a6c0231f7a16c4afb961f0e1e0c0c056807b10160b640a6413da9965e9496641398b6626e441f40238272004c04584a9027a008c4fe97112cfa5ad2011c13d047a04e40118013011612a438787c105b604ac1a08f75012a059c2d6816308365efcb56821f03861274592823509e6072c8318447210d08d676b90890286409a0e5c4f308be423a0e1d239235646dc86b91c7233e117c223413d8272008c1a0813d0b5a059416d8f75012a058c06c841b034b070cc0a9016827b04e4181807b05b2585c1684023947a362c11d81c505b2031cb9e87c1027a06940118115212604d41c941a58476071409e80cb1b1628f4009808b0b5a376c14186d704b904f61a081592f0504e614d801301160694254870f02720df402484030a8e0c0c056807b10160b6436b8471035640c209cc08b0cce1c3c1a082f502b204f409c8783282608d40e5827685eb022c0d285b11bb6131c28d8547060602b403d880b05b2002436b847110250a6e009808b034a16c4254870f03120b0c12d85470876112c18180ad101601ec16c86d708e2384428381b7aa66376a0d2c5b106820104a4286a702c504761039840812b596c6a380cc80270254009816505b5025638780ad060601ec40583a9012903c603d82d6812b13042ab86d7001211c40d590528027402c08e8095002603c477391b9076e46b2078c0f10752500c44a873a823b1c3c25580ad10160c0c03d814c812b0ea411e80a105b6047404a83a9002603c444a823d05b602842df4095847a0b6c1d480a1012a047625597230605025604a8ee709be46e204ac9b10b160a6c8d14013812a0ea408e8165317e08f4b0b80c709da008c3e082a3075215541c6801323f9047604a83a902560d040d283030b5a058c6a381b7013604720dbc0950682069418185ad02c604ac037811d85b604720d2c1a50752028416d82f4834b025409583a9068208ec05082db023a0ea429980911d023b6c2aa85ad0956058c76c965b1a8e033419c411d812a0ea41a0830313fa16b425587c1006a058c8db8ee528b60edc8d54095823a08f416d81a5060627f404a8ac315962b1456796b915a5025618184ab06820ea405085b12f7a04f410080951d023b640db8b2908c2118c76b95971dc106de04a8ed9025a0ea438784190a4e195c19488871dba39c4451872721c602940db8ee11dae018c22f8420834b047411e82db03490ca66a583a90cae151476e8edb21c6140ca108328867303e407b8e70834b0ea40d243298d6655c476a83b7232d0c060b29617056f045418b411d823a0b6c16c816508b504761d480a1023a12ac194411d86825ef4bc181c505ee0c041d480a1027204f411a84b72e060adc08e86c8856f5c0c19c82c306ca0ada19ccf673161047673f804d02390ca618182f581223b02172c09501150626204818901150b8603e94ca85a3008cbf142c58ad23df42118f7e8167160c0598162858710142a7808a837306e4045429d86e6022a14dc3cf076e4692144c32f0f0d007629a878b0b4a0072132d2bb001106b6bb481ac846f600cc09420b8d8633ea0d6c20b246606b491d420b84161f2c3e8922a841748d43e6921e835b1f3c914415d8d42124438c41378ae215da081c5a907a90276553834d171d0156405870f013a02b40b2805481033e44b5e4055813a202c38780ad2a420b5409b880b0e1e0274056820b035a02042e780548103202c387809d015a1654081872b0cca1cc495c82f30acd015609b820b035a1bf4405870f013a02b4a9080090956540406984ad0b2a040c99787fb0ff21db41c0815d25720bd4050947300aa172411b890d01021e0c795423781420024a6c8cd5046e0a6a0aec13710161c3c04e80ad0ff24cbca9080092a021cbc3bf864702ba166c819420b90161c3c04e8165015906b6405870f013a02b409b84ad2a4200242e7820b014206b2105c20b026e202c387809d015a173ca8081030ff24cbc3d4877f04821cd211bc00901a657846e086a50cde3df41e28f80841704dc405870f013a02b425680a1026e202c387809d015a548400485cf0b2a138c255950101a612b40d687f904aa53641c081b91b82) (q (ReplayFast.packedGroup 6 0x42c476087ef03be3b22168c2d905a1155631b867b0cee526cc6d85548ad313cc83d45578aae4572150c2a123bd158628985608acf173c8de45138a260eec1e391d68ac3296c4d5855f876247fa267c633099d0e5603583948ab7156c8ec8eeb0776473a2adc55b078e0ec48f8455b9dee0eb478141d983b245a22acc50f29b1155e76383b122cd15562db81a72869153e1e18f1c8a8b10c42238ab08a771cec13582c28a670c6c922429185220b72296c4ad1dce46e41db83cf235a50448e14529b02e396228cce97076a3a42261c51909860f0c1e08edc8a33466476c83c92361130e76a83cf233512b677391a1078646e21e9c0772e06352435f83d30f6d12a625483ab076e3bd2254cf010786475a24dd1e523aa0eec779449983aa1c72241c79d1735107620e91e307a247a220ec3c9078e487205ac0b50b050feeabe93be87431d3c0048c9f20610dde2618c5a858b46dc77283b7235504e62b4813905890d5677091b5076e46a21a9c49905521a8424d432d890620ea190c3db07050c6e18682a886330c64c7a81752bc202441318f0c863311cc1c085d907060034c7a930d03564b8c2e78268862f487c1e7920e86270c4c8f3920f07863c52189c31323be0f3477a431386520f1c78642e98ade15c417441ad912a06b497142e9a6fa146215dc09102a10a8e05696a084d3140c13483bb077a487a150cf0d076247da144c743304509a678091f72406173c1e891fe819f0c8c06741f98a9a587a0f8c3e907ce3aea0eccec90762457a0cac3bb075a3b0a060c2f3285d02e622f84611fc102c684284e922e102b625684a90a5a05ec05c80b1015a0a84adb845b06060c5c19082e905460cb4189875f011e597ca7a8876815b02c422d83030e1e02b420e831b06420c5c17482a3065a0a84047965f10ea21dc96089231a1a0d4c1e9933519f206ac1bb8585303502c622d83030162107434c80c08163116c40582890632585c0e2826905760c5c19080b119ed02e62968055095212b422d817b06060a244e783192eb2076405c82e9011e07c40ca8fed07410656181833705d2023c0ca8eb5216a5714a388ec51d3e2a6c76884f3018d07c629684ad095205ec02a828903b202e419b83192eb2273c338845b07f60f9487486cb2cfe51fc294835503f21c8429985b1307a07c44394533a532031cbb581ab14f90d560518045031e1fc4a4285dd0bb25ef43e341d98a5a12b4254817b0512273c22d830306aa447c11b81d9074306ac745435586325d64181835505d2023c73786cb2cfe06547b5428988b60c0c060c0d301820ba41818321011e39bc7b08d7f055109a613482a307420c5c1a983210ebe169c18982888a5b12b40b340238012008a062c0c50cb914a6b4594ab00820114a3c8e6503f1149e09584211e29148602a89fd0a9a31ac3388def13be35cc37b9499265e02dc64e451b868216b4b74451781a6071454f45139dea0eb478045079e320f1477a45039e2a3c641dc8f0089f71ad41c644ed8d8e1bd401344c38f5a130c3c58cde83bf13b487181df1da513de0a38f4a89db45c41dd8ed289c7138c76383bb22cd138e1d983cd1d89137e0399432871f019423084cd071d0e1602383850bb2525226ec13718bd133e033829912f913369af841e870f00341c344c7861637a2261c7910f591276256849c826304c40a644b98f6a57ec0a6417b82f612de0b2830282f705940bd423f8a6a58b20bdc2e9096e12e40bd823e898302cc079423f847e0aa225bc4b904c212dc11f84c1272a076426190e9253206aca3044c39ad23ab2260c4b904c212dc11f84a9014202441ae8ead28c606ac74e44b988b60c8225bc23f096e034c1a689bc896f059419644b598d615346f78d730d02123c29644a58a9a315224ec547187d125e18a82a8891f1d0c345448d948e0d42241c48d107912065ea8be70f722faa23fcbe92dee2faa23ac4910d3a53ba1d4c58d17c1025e1d4809688e30ea432c441f8752107a20ac3a908290de61d4837887230ea41c8438f87520e3a1ebc3a90ba5022e1eb808a811b023404543c7878e022a227c65501150f261e4808a878b0f1404540938126022a225c4810115111e23f808a888711d404544378a8a022a218c49701150f0e1e1808a87830f0404540898112022a1e6c3cd01151086299808a877b0ef404543bb8776022a1dcc3b901150ede1db808a876b0ed404543b38766022a1d8c3b101150ebe1d7808a875b0eb404543ab8756022a1e8c3d101150f3e1e7808a87970f2c045441b8ca2022a206c30b13d50b3e16786cc822b04548a74001876a00020fbc23b03ed01661db805881d30ed4074440b87821dca204c0f9091d10160da8a2487ab0cac26e43bf87c6145a0c8c63d03210e4e2898dfc871b14a422d43738dd6116a1b7d52108b50db60f284b886cf00344e5436593da5e82074c1b101d10056103801486b3081c3e24357840e23ea127d049049e3ce21a4d4af3176053219cc12b0c02031a194c3bf01150c1e8a591510e2e453a180c53b01150bd60959549018d0b9e3cf8e2685b3217c27484e721050b4683e885f09d645ba0c3c187156d0ade350954a855b110c2c1429b874e0622048c091011509de329848284bf192403f8db6824f452c0938ec084bb348419c97ab1e5108f62798ea0830f10dc0c386e515e1) (ReplayFast.packedGroup 6 0x142491c85010a9216a42728d5d0c9a508473992db006e3af46da806711324bac0bf8261011a3c6c93281c2811b1f2c097408981120f3c2039214811310741e88091011202341e7920b01ca16a472192db227a1db4423838320a2003c00681430a62172c97990a08edb16a427283d1079e482c72182e50122164c21984ab0b06143c55b85112472106c85084cf02861cfc82890eb2445039696e913d0c52516c6b28a07294642842208fef24423e7410180a501c90e7e972839f0bb20e1a20ec3cf0c9a107420391dc8643011c19045198a323a4a3b3d3f50fd243f414795e08ebf059409547038e561c0a3a1c3bd076a3a4a397d203079e3c02390c31b2fa1157619d81cc8a530b7472c82da89c70b7429482da8767138c2ae419d833a483c78a83b723fd05f683a909b20f23aa46e68dcb02fa42b20cec19d079a0eec8fb419d9e020ecc786416d88ae1044381412f8e7e133a072c0e5025e0672072c16d108a21bc072471da7d605a224dc49b0e3912d609190e31019126e24d83bb0969126e76283b91d950ec620383a886e72284b33436986d20dcc90f83c923cd0eb6390849b075a0ec2395d667034e4f62394d0990756427a339c083300e0f3c33942658b2a099238ed17d1d920ef48b445c78b8e45848be83c71d951bae050836288974c341c098f507061764af481888887112c2218aae8d8f1bac363455b8b5a1732229c59308a615e42e643638ab60d8c2ad871d1dda0eac77c43b187623c4a392cc510f323092390d1fb09360f1c77f471d8ab60edc1e191d08e37381c33d435f8be6208c1af470b8ace46ba383c67b135e1b2c81a470581ee2aba378d033028a4252375c6f107961baa378c6f107660ca48e946f18de2476a37ec3c524051bde1d783ad243d1bce1dc91ea8de30eb48f946eb8d8e0ee41e291ce8dd344840d78ecc8dbf1984bed4447888e112c55b46db8b264a1a36ac613257d1b3602892f48d971834c6d87f48d8f1b1c8ec91d1076a4782363c6c723e20ebc90446c787560f048fc42efaed250c203ec2ef00f915ae2b5807c8aab155403e46c1a57a01f22b0c56100f91296252807c8a37146c03e44dd89ba01f2276c4ed00f907e60fc807c893b127403e40c5818a01f2134c26900f91aee52d807c8a43148403e425f84be01f2010c02100f91ad6460807c8d67535c03e46ab98aa01f2105c20b00f90ce619c807c826f04dc03e46a5987e01f2081c10300f910ae215807c8bab175403e41c9839201f234dccfb00f91216242807c8037006c03e41cf839e01f20d3c1a700f91a66355807c8d2f288403e4693935601f2346cdef00f91a2e6a6807c8d0f354403e467f94fe01f2337d40b00f919aeaaf807c807700ec03e465f940201f232eca3700f91966629807c8caf2a0403e4655b19e01f224fc49f00f91946b97807c8c5f587c03e4601ac4201f22ffd55500f917dea82807c8bd3540403e45d3a71201f22e8d3a700f9173e962807c8b5316a403e45498a9201f22a3c54700f915362a6807c8b5716ac03e45ad8b5a01f20b2c16500f912ae255807c894f129c03e45cd8ba201f22e5c5cd00f917262e5807c8b2b165403e45938b2601f22e3c5c722be0f2476443a9875201f22e3c3d1078a3b0a2e2d0d5118a0114a78825303c5170616e81148b7f171c03e45bd80fa190c2c988910bee17ca2ddd45928ae08c22dbc45f0c5a116a2d9c07d0b2618dca0285c30e0d07ee03e85930c6e07ea09cc13902e916c66b385af2f2a3aa22d7c149028e3ff22cfd03b212e05148f0459780e6532a153c2a700f9101e2e7807c8373101c0dc458fa6c25d522c5cc75186a356a2bfc07d031211cc13445678ace01f20ecd09509d246b20cac7152321048e0ec8123032a456a2bbc53d1d65152e317845f00d6116a091c1d9032a0f1c76240eb8a9603ac0914571829a157e7b390b089c7138c76483b722d11576763917307a2138cc5d91748a0f117c230915311363f5227bc91d08e1138678e9215076e481226cd117035e3b0a268d493258e59fc0c444cda9e24e6439e44bd815a134225ac3d122d5094612896748933586c07d84f71eed116e266839087530da41b989ab0792487a1b9c3d1078e47aa1b4c5071e290d8e1e683b306523ba2150c4a905410bbe0bd82d30a9a3e4c25a42a78b9e0b0a14bcb290f162cb20dfd21f317647fa0d5c34506e5059e1a68bd481531694297407d897a116c0d5800902ce05ec8114007ae9e16b403e852b02420bbc05487a71082302c0038c03081a24a4ab7858d17be07e455d80910606054a054c297054e2eba03ec1bf0a56048417780a900aa16b403e85ad0a56048417780a9081a24a4ab7858d0606054c048842b17461e9c1d443038616220c44288bb11ba3642177c1350f6217a203ec121081a24a4ab7858d0a560cac00398b917b62374252888500f906fe02a84bc81530c0c02a8ab71552001c3d38abc800f0c2c090832b0a5616940a098b92fa20d8c29784c711b2236c46f88dd0db61b7c370816b00621e4c45d8923021225cc44281bf2ade13840a782ef0aba163430481331086234c1b4888d11ce21c41bc82e501220f0c1e49343000e1264054408b89b2022a289c51323ce157c78a42ad80f20b0a05ac0b5055915be44986e1252d15b67b9914b01ee3f5216cc24106822134108816283bf))))) (q (q (q (ReplayFast.packedGroup 6 0x2dcb5e85d30b9a15e4c5280b70cbe18640c386710ff2015406380ad01ea1da40b4844d03020a8c0fc826b05a107e673f83df05a106060bd82d482d319c41d782d481eb1de41af40b78ce2015405685e50df607dc39995a5010316b40fc40538ce201540c380ad029a1004b4080730b2e179439981f7286656940fc85790b9d009600a8671030e02b40128d470b5a18bc029865f314a04c2029c25501ea2972012c671030e02b401283a72d1900960c380ad026e4e141cb865f0ce257bc0b2834105aa02dc13f827326c500563388187015a0bf4012865f010218640c08189097205ec02980f5072e056c16a8ced04e600541204053815a061c04080250cbe18640b4810300a505a608680a281eb351c051405380aa031c0c38671015a0094040818103124b1c238837d11da014402980f502d213ac392847b168d12e633880ad21a20a8a238c187015a009432f80810c32028a0c0c65f0c3202b40c380470147174c2ad4081804a197c17e867100aa061c3e480ad0e1e0534200807301464b1c0408621072e19040638557054650cca3f943d04820b54a3c800303a6098429584b9030217f49a592f108e106062cf9209084a060225ccf891f363db47a68f9f0c1206c41cf40818ce202b40c38401029a01cc012865f05fa407c966817b0206090416a815b19da1dc41398014804b19c40c380ad01021ea480f817b004a0534200827928660e9c7ab947f04825ef44b28586804b02043d48671015a12e42ed8615004912e60408021015a443c33887a9203e05ec17e87e1030e304c1c48189021a01441d397bd302e0b52040c671030e02b412a8a5d0b5a18bc609808107110bf60c380ad0ab6061c33887f90d1a02b42c98e0d074e12e488f81870ce21fe405685931c1a0e9c322901f02f61a3408d85df2f7a0bf417984b900e63d5c9978e370481177e0c380ad0ce2383434687f9074e51fc25c44eb8c0e3abc2ef84eb01f203dc736463381a63e622f7c47304d1110e22191ff0dfa475a221c6f708850fee3a98aaa85df061c1fd807705dd110e37991e683eb0084afd868c829307d455040f5829203d407b80fb1d0d052673a8f4302923e7a160c7c10c7e1ef43a582c0846b08d4221854c8b6b481c90d83b71e451526558832b0b6a2fac03b8549172210dc04884c68b6b1f24195880b08fd153623c8473047215345f581650a922eda2a6c165176e0cac5ea858d30ea2954c2f96f711b21a3c3a88be9249a197c33887812ea61cca2a4c0550bd212745f4831b2b422f8a27dc4fb0d8114660c3801a88f3152428c847917cd152628c847909222ac228ccbdb155e121c5ea447988f211ec55b439f8c4a196c9b0806686ab101c90942c58b5a058a0c3c407030e1fbc2a68549058a0d5428c92131e1a0f241cf91de8a3314641cf84568a330f0c1e08f1888af3bd41e791ea858b061c2a684070fde028429841878a9a101c1628549030e62ec2da84c286ab15242da4319a13e0f0485342c58a9a061c20382a10a9a0282131c40723ed08f66a39338846b110c68982631659061e2a68777080e061cc7a930d30d2211c18c8518830f061c2a684070eee46e48e183b52359061e43593f50f6a08d46ca854d30c20134307886b0fc6101c3bb81650a92056c6a38159293619dc1aa863d0bde138473f8186846b19942a4854d30c201349fa886b0fc61fa42e48407046a351c0ac823d0e5a39fc3b38aa105ca3a3211ec457017a10444d6423582ca152409593f50a9a21ac3f184070eee18cc162823d04691dfe31b93fe8ef7132ca1047778a9215341cf47298e52426a3b9c539086257823b6c5c90b051d0e74a8e9707723a421cec411082617cc1ce802883035f6c95781808e5f16a42a385cc8e0b395c32a4633964a0edc11a45198a3218cc82083b7208d1a6e5678ac507aa2b4a319c5190e860f3c81f44e18492371412343af82f61a6a1d5c3af09c20eac1e09202875f477c1d792128ab32ae43c58abc8aaf05ec39d452d85b614b22a7c5ab065914c62a7872f0a620edc78c454fa42647dc1de8f0c8a630ed4397450b814214b2270d1df23ae0ed48f5441d883a155a1d7c3af23ed107620e83ab07863b1220ecec3076e456a013c805004e160cac68e670d220e1e1bd85d0806f00dc09784e0870704bc01b83831dfa3c1c1da8f1687070e0c1e783b724010e0e90883bd23e904be20380371e3a48141dd9224806f00dc78e8383078e04ba1c1c54f242904be203922481cb10943824037870600dc09780e525b647b41c3841d21fa36d220ed2db22821074c7e93ad214a48e4033889925d60e7c2d485010286508487e90571f464414889802d0bea17640bf92e304c204a220ed2db2282164c90e83cd242210cc0e19239083a516c17a84eb2149107631985a90b061444852829900ce227449b81431352415c875922c870f02248f6438391fe47b2097ce511c3e183c6df40e5806e3bc478b80898c1e0e1c44a403781123bc46ae80371e220f2c783812f1e3643ac74c89c70b2610cc0e1923901ca16a42c18511028a3a92097c0371e220f2c7838d5d025e48e40e1864525c600341c141c38b2610cc2ac412f806e3c441e58f071aba193447f859308664b6c75e80e509ca16a487e85831b6a14440468ea481cb0bd4a2d84eb1d4900de47f839f21fa3ac42fe850b1d4a) (q (ReplayFast.packedGroup 6 0x3c04880fd06024c34557829d0d2503f620380ad001e020c1d480ad0956003c203808308e623fc134400f815a028420380ad001e1cc425580fd06d1010e55d834d17bd003e056800f0086101c2f780ad0086003c2038561095602b49864043815a028200bca530255003e2e58407002e02b4a5785ad095623d400794950bc6105c8178045074631dc39a810d0b06144402186ee821b12ac40182f9060a0d2cad24017815a12ac47f85cb080e16b425580ad021a0efc97490e3217662ec31d8017001a058cbdc82ff024a143c20b85eb0f7e1f9476041258a3a623c25a410d815a0ec207ec8ff0a05039e225814c81ab62ec28940cf8b8e048c31d899c8167061c05080cf016615545d38513289e0d7497692db21760714b2540cf830e0ea40c387eb0e0e438c28940b3830e02841b440a385aa0564bdc4081830e195203ec56b20d24a1203dc4631fb900ee22f84691fbd009e01380d70e3e5a8c1a2940d007605942d58805015a02041d38393041a01ec16486b90c2a1af4191807d080101ee2d5940d01020e4c1d3802701ae1c7c37a8345100a02b42768a611a8e014c03d82c28103009c06b871f0df21bd4b518345281a00ec0b285ab2c2e20140568163021a02042f98a610e92014c52e853b0b923234260408181ae1c7cb518345281a585c2d588050d72185435e975b019e4cd4a3f853a8077009c2d59617002a02b401d854701ae50341a296a3051a154438f86d5010213b416486150c2e0b0c051828f056651fc0b140a381ae1bd402195d1311e007c0b84081816616ac0138015051a50343c080d70e3e1be436c803b0a8e154429281652c2e2014056969b0f8602043a484490db60ce41618083191a03cca55812d01460544440892b24f2168c05a40b38b56009c00a940d01ae1be437a803b0a8e0d14361831d10e60cb43a481c702e102062d584ed2b6a56949c987c32ccd014e2248388807716ac05685cd004e00ec06b8e650df21c7c029403ba81a00ec0568657004e56942d58015279217340b2961701ae0d14b5186d90e3e4e4c029848b0d6210040a695d1074e058c06c8577010101562a39456804f585c01385ab0cda13b4a498015015a035ca0683452e221bd4247817714c2064c0b282db00aa058cc0e810d12960494c29939918fe03548aa4055a8f2351c11e8159024e614c3644027804e01542a385ab2c2e2014a06834501ce058c2e4981d021a0494a9d80b301e601b43da40e7868a5034073802700aa02b439e87330df21bd400a80fd0bd205a42ea85d102b217cc1fa810b0e960974262813682d302b4a06839300aa1ccc37a8171001e05a20b8c5ab100a105c3b64169815a01542a3802701ce03f42f48551002a4ce40ac948504ba622c09bd6370d91046e79b84231e7d03f6056873d02f6585c12040f59c2e03dc07c8e7681cf02b439e817b2c2e0904056873d03ba07ac0f385e900aa151c39986f90dea16ac4028015281a0d149f3854f0e961b5c80e85f31ae258f45434027815a1cf40bd9617002a009c12081dd01cd009e056873d00aa05ecb0b801505b61804159833f0a8e16ac0b185c9303a54ec01340c5970a2dcc4f08b74816b2e945f589e1176d028e0408ab9170603845f4408185522efc4898b8280fb172405a4055815a1cf40bd801500aa4cd416d80ad0e7a05ec2d583450e66585c02a86b1266a04dc0b8940d0f5e1bd4530803b0cae0054120836d010201f430f8e5b06fe008cb3d8eba81032a2c88f829b295501f636b97e12c6e0534021813080ab02b439986f92d7a1544b3d8188802b02b40c38671002a16ac01d8a530d321a2cb2896bd0236014c32f8733106a26e403d80c480a75af497a9680802b00540568187026e0cf4ac880530d1a197c159805480a701f4029801480fb19c40c380ad002a16b431781372b22176408d40558ce2061c05685ad02c611442224053815a061c09b867100aa16b419e95910b9a014cb5e8fc50bca1eaca2b865f08b21df2029c5d30261005600a80551576005455e8187015a16b42e68585004a0c3c5548d7b0ea2197c3c081bd156100960b28aaa802b19c40c380ad002a009402985a905ce07dc040814d0b6202b439785750b5200249b781f504fa1b3403e82d9097902060298021002a02b40c385a9004a0b9c0fb872f01a613741cc85850ce2015405180f502f650f41a097bd043e1ccc34780811e9e3e6c0a28f3c81eb028c0c38025015a014c26e83df004200542d482e703ee1cbc06981030b0a19c402a84bd0a421a3c3f080fd1f163e6c2698fa4814702b40c380550ce20054012805300421cbc2c281030f5213741cc85a905ce07dc05184bd0d1e148407a80fd82ca020207ac187015a0a8c01085a905ce07dc39780d30aea0d04bde82250eaa02de13880088147020c069817b1eae5d74a1e83412f7a036410f87330d1e020407e80b710ee028c9278b53092e205a05bcf2f1eba05147a340a381a606c40408f311eda05147a440818ea60d341408a5517bd014e04080ad002a0094029825500aa028c05b84bd0546277c4119393040e1d2cb9f40b78ce2061c0568015004a014c52e825500aa08ecb6386fb041d028e3388187015a0054012805314ba095402a80a30476060434694991312083a051c671030e02b452e89df2d7a028a029c671030e02b432f80530c32) (ReplayFast.packedGroup 6 0x66431e833b0411043e35386b50af202ac05040c98142182c7e480ab87fe1aaa040c8230cfa07ea025c5ab0d0e3a1200fc081003e0f6c086401f810202ac00f80c90096173c2bc8581021e045c355417386a249acb1d41178c92061c1f481f103ae0b6c16e92712161043e04080ab0ba2007c064804b1cae043c08b83e903e2075c0f541178b9e15e4355410f894e164c3979456819318ec1ee85cf0ba2104471580a6803f02ac04084a7003e0f741f38452803f02ac04080c906f6043c1cb8649003d043e2c985f308220daa00fc081002a06ec06486b700963aec16d837b01560df42538593003e5bf4a4181770c8a0cf44b38528803f020400a81bb01921adc025805706f602ac1ed86590eea0df43bc86450736043c00f84cb022d043e75d80570052043c08bc5ad0891043e16d8113021e219414840c9810202ac02585d130da254c2e7857907d21aaa055c4df010205cc0cd80c90156129c0db8241022e05341bd844d10461cca08bc0ab033606dc120808102e6009c00a80c90096129c1ed854728ae3aec02b82db05ba0cec129807703ba5bac411873304a6164c21e87790c8a193c9b4811683bb515c3ba97690f364b3413a82ca836f0204064804b036e05cc06480ab0102129c0a6837b089a1cdc41190b50ae105ce040804b015603240cd81dd049205cc0dbc54728ae42c20b9c081094e032402580ab033607740a6843b06f623b412481c70b2607ac12f94570c9242d40b99309036d07ae12490b083bb129c1ef83e9008204c20cdc4df01020324025819b0a8e515c75d81d786ba42c20ddc4a7004e155c0bd86410506407a0cdc04b01021aac12f8364819302ac04084a70b260e8c1ee83e7019105e62c985f3033619d2064c72f1bc902ae04084a70156032431d83e70e09032626f80ab009602042538593029a061c2a394570192170c0bc80270bd25b9c32085f30e1a58f4b1386d682f3015c75d818721620d740ee81eb0a7e091a064c1ef2161015e02b858a81571adc025808107ba164c25380cb01920f6c1bd843b0156515c4a940ab8b5259741cc82071519012e0408593000a012c1be8f67037610ec06480ab0b520e6454640ab80963d9c0dd81e1220210ec040823903ee2844419826f0c3a0df41bd83db0d6e02ac0028179040a51640fa81d7002a1a1cb9f870883eb082c68082d318ba121438441798192164c1cd802902f220320ebc0ff05b506f62c985f31cae3d7a0ddc04b010208e41ed86b70156129c0de95dd118905e608981178b5a160a025c081047207dc253823d0736012c7ab814c809717641cb839b009620643228641094e08d400281790716061c08b9599272a09bc13d81bb093e07e4be441bb830e149434784a705b6063c05a80770e760904063853f0c9e168c0dd812d055207d437f81d7062a2f020fad837114d063e1c684a0822f07cc2e784130afa059416e82db0306286415594b90051012e40c84a70ba21acc7cb804b03ea104c0c7818d030e00a41378ddd022e0aac19b82da847b0204253823903ee08d42f986170ba208f42a392cd3142129c30b85d1047a061c0c2816505b908f613c81f4846b164c11a4239894e164c31d83dd0c2217cc11ac4110b8607cc35a420f861e2eba0fbc08103ee0fa42a39457216508360f481e70ba107de3ab84a7029a02ac1bd837d2f0a3d94a9f81bdadfa1aaa040c081046a06f496d90b9216506f60fb835d037908162f98c83031907e6007855683ef08d404081f7217207e41078407098507e611a90b9010207dc0fc818706d107e611a90b9010207dc0fc855306d107e616d813f046a0b7416d90b9010207dc96d823903f2083410289d91bbd08e616d92db275a0cf4294423581024b6c0508952841f02840fb808106d1083619d852883f3053400782470b8d06f6050808125b62312040c1f725b662ec1d1863b0b5206f43088081001e19ecbd0800f016506f633c81bd0ced02060fb8895001a0064c5d90e325b6164c10695d50d6602041ce867b0c1a05ec0fc93eb09c6142a106c3a325b65e820fbc20d317616a40fb420da1fa1adc96d895283f353649d685a90b9907dea0881bd282907d6a19814c838f431c43e8ec0837f10dc15d41bd830e18ba0d6c1870cfd065620183628303151c26e405d8c520174baa8515012d05de2c98207259a17cc00c84112efd05c697a84f882d345ec0ca918682cf064c3608288826f23a45c240b18162460a092c4830eca1d745cc40b582ca05a40b38027026e04943e4800f01ae503431f86f5275a02d46a485e907a6123c49f860d1bee0b0a05ac13702ce009c09287c90aa64cd405a416782ce2fb20b4c16717da009c0078ab10472024448a4167801e05a42f48ab102e215340b3863282e304940b28549176d05a60b281250f922edc195847e826f04dc013800f024a16b4317853d241e15345f64137801e04dc2d4862f08961bac00781370b5218bc22586a5024a0c4c3e48073291606b209bc00f026e62ec37581370b5a18bc98641378b5a003c31780e7089652bc363412597d200860108125002a061c007844b0b5a18ba092c015030e003c0924021802a061c0078a530042112c11a813702d202840734169801e22541d190e30e3904de00a8187001e1baa092c3490dd504362d686aa81fb003c25840ad812a06fa007c0ad0956))) (q (ReplayFast.packedGroup 6 0x461402f84a70b1218444c7917708aa458c8c48cdb006616dc8c58605274901960c38099003e106403297850cf6129c04781768103185c0c38099003e02040c58f672b3203240c780a68103061c04c81650c2e206416d82dd01022862065c099114901ae04c8ecd03e601ac87e83f3118901ae00f80991d8a0324035800f01561072064c2c3094e03c2035ceb500d6061c20c867b0192129c7678ec7301616da01fc70f08e6065416180c9030e19ec863807d09b21824bed803f11ce4d1437480a70c42032c7628eb5274a152a065c1af2232045cac140c9830e036c4c78ecd22421844bcf4087894e115400f8099058600a401a82dd05b65e8430896af10323774040c2ab202101f609e90c6805300d416d82dd04a6129c04c8593048e092419d8029290e01f42c086b503de1aca03ec2470676094ca43857b00ae16242e64035813200d40438247049200a403e837d06f60204123833b27d219d4270863901de0b1a040cebb00ae08a4419407d806a021c12382490052020404c801f094e06541618a1d045201f404786c880530cec2538219042e06840cf8c83097e395c2f9838706f6032c35980290b023852043c081006a129c00f84190192049c0bc8087020105e62538099003e10640328643033e0664032889b1cbe06441f990c71faa452c8a491470dbe1022093c4a7013205e4032889b024d05e608a8099003e05e40d0819f031a066616189f7038d063605391512e1e452a0bcc33b2f0a31fc29b822f0c2218e407640c98102023c25380c90102007c20c8177a292017c080d149229616dc8a940c98132007c2538e5f00ca50d432e854726160fbc4c785bd00321dec161408181323b9a032d785279e31fa01ac4a70132007c20c8081048e0924064821f1cbe086408080351db201947408eb708c218d422d839104ba23cc0f392b71d763ab41f997db1de900d62538099003e397c2a3821d043200d475d84a30b725a6c3374035803e026410c8101094e397c2a3821f0832079c10681e90baa06f412e85890cfa1b3c3108ab70b3a20dc01a80590e2e3fca080ced7224e06bc0d990cb234a18442dc84a28193020412484a70132007c0648ed7234646a40808115811e2ada080c7150e2646948d381e9057a432c0d79126819302640648ee680cb01ac0328eb7042e3a02064c4a70832017c04780c9236a040405c8fe108b60e3c310863109ca1f0c8e341019c1e020412482470132085c10d8daf03ca08341be84b310650326047805f094e10642db91b8810304042538099003e106476091492296017c04080c922a50206253914b003e452404c8ec10832397c2a3811507e602048a385f50c225a6c019837918fe455c47385070c624d14ac141159d82017c8a581c72f0a453c27a8507060e11ba080c4a70132007c7609149229604048a9943529fe263cbc2410180be1064064c45f0c5a023c22d4099803e02642d680a128fe059408a816329560cf406481870a8e0b6c09587c10202091c8a4856922ad04062d6809928fe04540b182ff0b26032487480a10a8e132c2c18411021e43c40b2833d030e0b6c1fa83ff2cfe0bcc17d94ab02025c0c3868fcd0bb227bc02284cd1eca08345144115814216b4355810f013251fc050948506fa52842e88165003e045405a86c304820b3208ac0a107fe043c04c947f290a0df4a5086b508220594b3782470e1205a40fe8ab6820307e4b7385988183061c2a940ab802a199c33681788133043c2c980a10e5e030404c80a1021e16b41a080ab02ca146c0b1806f28f252147ab837d08aa1ad42c08101022a1de40d089ee822b09240e281ed056a27ba080c3ff08a502ae2d680a1015602640368f57042e27bc060c0c10193043405040c181320d740c382db013203240d080c08193061c16e82db04a60cec050854707ea043c06482492c2e1de43de8c2708a903269368e572e6d0306060818705b6178c2ec869101320b74129833b0142151c09583f507fe043c00f804108aa1ad42c094870e4601dc32587750f02040418485250192045460584f117850456b119491178103260c38c09180e555c5df40c1830e0b6c2df833b2e99026606480c1008e007c08780a1291202644a583f506f608c403788230cfa0584095811505a105862c9872e822b1574b8a40c9866a0304023801f0192043c2c980a121d2522404c894b07ea0dec1418c5d046201bc0c6867d188a3ee40e6851f05a22acc17a80f7089a57443aa40c182ca043c06084550d4e146a060c0c9022a03040368f5721a9045e88c845f2245030608780a1003e03242008115030e030416d833b0b89030608a8231018203243d2945503e60d0452641158142007c08780c90802061c03894330d6a15e408a816105ba0d0408b82f704662c4c43f86c522aa15b470241178142007c08780c9080201c41a0818705ba151ca1986b50b0215e4a1e8163022e51e415f822305690586038943d1eae058414789c90c262c4c12b90fa82c30b6c19d82af02c50456087807128661ad42c0943d1eae028400f80c90802151c0c3889b0442089c08b811511e214fc13f919322ca461c8bd8f7b232a05a431287cb02c104562c0828f0c261a0ca1c87750c8e1c0403b811506ee455a08bc18705ba17041418539202d0326087886b0191043e25380a081930324040810f0462) (q (ReplayFast.packedGroup 6 0xbc85386a71f6a099c26f909a805f11cc18c90a71d52014c0198419267e198420a400188e60c6485383710082106401480011d520b0c01980f91f6a09ac85586230c36515c017400188e60c64020810d00821064853847306320fa484d800108be11848558fb500da35c4842404188e60c64029804107d211e405a909b08c20162020c053008211cc18c83711f76100202cc2131f69014e754805900a63d4484280f91f6a4e4483a860927863ff401983c308f202d4047847b06f223bc10a812102fd01667548aaf084642a40298f5101a607bc842405381f61094557404d88e601341909099275e0c62026c47321361ca41da94c3214d00be0d9907880230fd475483db2136017c1f6909f07e6429c2a38dcf0b7e004420c825b005e03ec07c8f511f6a4214b44942121521c5c237845f2156087cc0e815f09964e743a693e6805f00441bd83db07ea0fcc1f6825b08323aa405e8ffd005e16fc84d805f214e189c84f8dcf0b6e01648558fb5009a014c8548717210a105410f891f156e21840138097305a0062026c3f3214e0f6c84d8627002210641f6909f07ea3aa402f80591f6a16dc855804d210a087cc0e404d8afa0fcc85383db2136189c008841907da427c1fa8ea900be16dc85585bf0b92151ca9d84cb215e17942f587450e0642b438785f90f9613dc20a401187ea3aa405e8ffd005e16fc2e483db2136017c1f990a70c4e0fb484f85471b9e443c83a81b50bfa13248368fb52156399c2c1804d01662584202801106fe1c3c38b81d309961b44854404d9d5203ec7a8804d26f502f61f6909f07b6426c1f990a700a202f405980fb01f23d449e18fb4817b01442df83ed213e373c05e80fb1f5a3d4205ec3db21360fcc85383ed213e02f4854871712c241d430e9094817b01442df8dcf311e1122059d10f071241d430a89610e2e42a204ccea9080e428c04c83d0814f029c059864d029a428c754909f079e012403f80bd20f20324014844d27d6002496790a9299638cc85787170e661f3c2958d2a8193428c75483cf278657ec7148fb5215a03e43e885f900ba00c430e9074817b097c3558dd881673aa484f83cf0a8e02cca2b90788167427c1e783db213200cc2a3804900fe19346e786290b9216fc9f58dd9311e10642c1861b299626442a140a79d52029c1e880ab880e428a053c4a707c20f64851909909a642b47148285046d01fe0da81b320ea425483c908500fe27a204cc3e101320f6484c83e51d5238a485185af09a6509c8564099a146026435b9099078a0e8c8534099a1463aa41e383d12132429c049c2870b61021e27984e72145020621987450c3201f60e0858280eb0eac203844280cb04ac24f80c6807f4fe49ef8394806f1e2ca4840358b4e02d200fc4d70169006600c810d006a00dc01f801f15622adc2aa89bb2cce1b8455e401f82ca00d400c8037003e0264172819d0aaa0eb4789843f084201d4095403f812600640b280990a4e024c01a8099006e26ec00c801f00ca00fc03ac019003e00d404c80371376147c0b285550cf601d430784410ca219dc31e81df048e09240e28587308901d601a80370cf6006404c801f0166048a032c035006e155433d81650032026400f95c10c7a019421f80b3019d01964dd851f032a61ec0ac815b09c239fa01fc03f032900de00c803502ca026400f8189037210fc220803700c901ae210812a80cb092424d403783720624328962f063a00dc0498502806f002455b95e1089e1d0c82783bb208100d600c8099003e00d401b403fa70a61ec05e4037801e067201ac019021900a625381608033026400f8037054e101c0b2804b06f600dc0c38099005200d400c80051ece20cc7b281db2dce03fc2de82db2165006601b804b005200d42d6837b0a8e019401f8219264616f41f780190ef500fe025802900ca00dc01a818701321ccc01f82db05e1019601b809912a500d61bd80990e76082c39e88910abd00a6025837b013200dc00f825b030e00d401482db05ba094c19e806502223d9c40c8ddd03c6278c0de80bd1d56068c46240658b5a02649b482af12ce01d436d404b806e026400f8530807f05ec36180d10ef100de0b2803f00d603042d4800f030e007c025940f30f618e401b872d017a142c291813f05b500de01f806b030e012ca0786390c7a4fd406082ef006e026463f82db04b20a42025c03f00d6007c04c800f054100fe0c3867b094e16240b28029006a0b6c01b80990102012c2518065022a00fc15881a5014e1e3a01fc1870052129c04c801f0832271403e868f007d012e0c3867b0b12059401a82db067e012c30580ab010d01f686386e90e2601f2055c2b10c0102060c3867b02ca00d416d87810c02061c33d854702ca04ac0148035094e00dc04c801f010227149fb907f09e6459a040c065022a061c33d854702ca04ac0478297030e128c33d81650052129c2c480370132007c86381af022e069405391910e264632032c1870cf6059401480991da500de0c380810cf600dc0b28028806f061c040819100ca00da040c099003e003c03590fd05410196347806531ce0204007806b30e102060c381d080cb1a3c0328611030e003c838806b801e0fcc0554065830e162433d819102ca021a01bc06b022a01ac0c38099003e106438780cb00ca02048b69121006e) (ReplayFast.packedGroup 6 0x4aa005c00d07d6487c1ef91e707ca483c0188073000250f40988f572866415401591031f42041c0b5934f11ce1bbc1ae812b0266002c0528ff104d607fc91395c7227d00c600683e500e60f7c1f580010052040ca1e81311eae50cc018802b005e23c401f8145241e479c8818fa1007a44fa01fd04d207a403c7a29015007b11e4212862903621c3c30d40338b1e4eca018cdf320b100be37891bc801b028400640119fe213a47f3400d801a101c006800100221934298802f00623c341e08ef50c9a14c40c3855321fa13942848f2325b64b8c4a98ebf24ca0234790403180020f241e791df275a486c01895e7243100c61e783c923be43f487c81b5030e154c27292db011a44e2017c0110c9a14c400680010bb200bc1e483cf23be444c339402f8c9a14c432286490c8217940278f0d1e3e3afc79183c10e2a3bd40178f210bf21f2c1cf804b25de254a017c5d90bca061cabe87750aa60e042ca86c108721412008c00100223c3478c80310c7600bc98684a88063004478c800d030e3c34018940f095100c6006818700223c6433d8f0d016a0a4c74484631e3e1c9c769402f9e1a179431e86370c7618e400c8ebf1e3e3c042da829908be13cc01f4011801a0044909802f27ea601a017c00d05424eb490d92db227222548ef803300020b94c038067095a04a444c90e704c24bac3b790f880230034008802f030e0a8433d863b078600c41498fe508c647bc39391648063061c05a867a805f0edc000800d27ea061c0a19411208500461e184570022211c33940118786115c00681870002154c298804f0b521424280942121fa48d42248fa722164b6c0088382801b0034016c19d062600b4017803124260f3478c403187a20f2c786402f833a0c4c01683171e2900b6c5d85a90b9a164c9864011a286180c0ea80ae801b00341b480010b6243ac028830106d2003c0278f152452487c1de82e5012247fc55b95ad025e1c449138d8f0962528c89f81c309ca0234915400d801a0e2c0498512801b00040178011005a0034974402fa3fe62ec272800f0cf61f2478a80011c520b943f287eb245648a439f92db099e44fa016c00f30c219ec06a85a90b6238a43f2988f0a3900460a38f008003000484f800f0022129c01690a7005e426c974867b074600340c38ea921460f1cc309098805f000484f8011094e00bc75483bb015500be000909f021e0042016c001213e02ac000909f0022129c1e283b907a2426484d86b71d510046000909f005e004475483f1213200b4851803d002243c47544011805a020c2d88011214e000484f80830132426c01681b92146003cafd90ad008241d401881b51292256c975893d03a642141218248808300b400890a70002427c04180990ca206e2017c001213e02ac00890a7078a0ee41e8909921360e1475440118002427c007801107fa12c2016c001080e427a008c001213e003c6e784b107c60fe48428e29048609241238011038a1f9416e831d0a7d004684d90af0a3e021c0954001805e11e40009099008200b41ee909b005e530c75484730022428c05a845f08c216c471490ab1f6a57ec9e190e70e4e226c24c817c805b11cc000909900820044016909b03123f1402480b508c2252c7da402da14e0124020800121320f7c7548011214600bc239870f0b620144afd80a700fe42b47a885f90fa203ec01683d700ba257483c891b04be10542e6842725ea42a2024c02f08f1010601780012132010485383cf076a0f2c754909b0642428a020c02f00024264a6188ff1d520edc84d402f8002426401780410092426c1db886b1d510126020802f0002022484c4041805e000484c90a7079e0ed475494bb213500be000909900220432000c02f00020dc423983c30e520e8c754402f80823aa4000804907ce426c02690ab030e00bc1b8847300a611847da90850e4e087c2d94053809a42ac02f802f083200041b88473016a07ec2d981a700a641d4bed88e711d64d1448d8391081218d47da9079042e4212029c04d215620d400086111071013602f802f0832000422f862d0b6e560c07d88f3210a3d4495b98e72fb641d2024c0411d5200bc014841900020dc423986ab032a195423283670b56097c249877f20f23ed4855820301f2118c57487850b7654fc83a4041805e00041ff810c80735f6c9f28390805f014c0008039005e01b41ff90a3287a00f626a8ffc8073014c194804d214500be7da83eb2136118405a84788003429c017908500723ed40728f5100021c5c85481ef01a500e6853802f00a600e484281ff20f218a4039847904261c3c7a88f570cc606c483a4039805e014c84d8479016a117c23090ab1f6a421410f947e805f11cc18c90a706e200bc01c8f5108aa1ad407d80f70af2104c75490851f6a1aacb0183e900da03cc83a909b042e03a483c4039805e11cc18c8029214e17ec00087170e2a42a484290ab03de00e47fe803d2bb641e49d2909b04d6165c7da80f91d5100e602498ad019900be01c802f000100e623983190052106485383711ea21ad401c934f0816104c4758715210a21a448d90ab083e010402c8fb5014a030a02cc06d05590106a65909b08c2367c7da402fa14e421438a90ab0e2e42a4239831903de034c20c80293142576ca658d7120f2426c7da863500c6118422d40018002)))) (q (q (ReplayFast.packedGroup 6 0x3dfa01fc5d1027100d636b8125239500c60168547027e510c015402f910a23741a88bbe8057000c016800f25f60622011c04308ce002e24b94908007000c00584930b5201e401683e70cda199c00a801f001e17341a081590ae6398401182db28121ecc076882306be1cb41174023805a000c1f38023001700b400183eb07ce005400f800f06820b142b197b9021a002c069823b0a2d002e016800307ce007c00a83eb001e0d0416285632f72043416d83dd006a00c2001c02d0cda007c001871f0016089411587270682199c103801500560b6c16e80b713c60a54130802f02b21bba017c01f04024ebc769918d224a0174863402b803e002c001822b005a0d04011854702b204ac0168015003e585c00082c10515008e0ac802a8007002c0118159000600ae01790f11c51000e005800f0046056401681810256007c1a0866d0cce081c05a80030e5a013a001c00f0e72084405b85b10a56000a011c02d0016007c1a08015016a080400793af07e60564015823b0422085c396803f0046098402082db13c60a54029805f08be43dc89980491e01017e7869139242a43e402ec603032d014e78f9145222201260318196808346b48dc845f2391008e016801505ba1224011403f805a4ebc333801509f6099416e87b4805702d4007804e80170174393800b005a199c00a800f09f60b74008400b803e014c00780b5275e002c016801500ba1c9c02482950e5a0fcc1a082c5040200ac01a98e7007e017c030826100c6065c02040638c12180c8f64061805a005416e80228057014c0168547005604aa02fc00f035e010602093f7002100ae00f802d002a0d04162812d2c2e2ae40158aaa80bb02d400782cc80b300b400a82dd0d91014e00f8341058a16b40078053294221ac2298059001e17340168015016a003c19981fd006214ac16d82e9025501660168015016a1c9c02497b9025614ac007833280a7003c00f8341058a065402993f7003e0d04162810b20dd014e0078195003e0d0401680530e4e08b408681c501a6443c73f97a11541014e007802d002a02d402497b9025614ac1994051805a005400f9617001e00d434d404fa2f6464422f91708093003c16d801080832a0c899403f9f7e43e201ac03501ea385c07d8e88806b03d47964031801e0bb4557402787d2028200fc165003e0054016401f803e00fc2d6800f004e006c5df8b83180e013c604401f80820cf401a835111b2493401f84350f9216b40078027003600c4b11812b027e007c3c0851f009242d42944049858e42d428f4041806a0d4446c924d007e10d43e485ad001e009c00d80310092031201acb75007e2f0c1988b430082023c2d6800f004e006c5e087c90a7a1d742b2812b00a20cf409f805305ba12bc72c8781006a54e2029d14d1c123b6c8dd824121d2574436b868501fd01465ba8b43001e0b6c268912b173d009e013803f17862d0c0c38bbf16ea014c5e0875d0aca0142029c041011e003c2f48053048205647698f7503f9014e020808f030e003c2f48241001a3b4c8ac8547136e0b6c39d873d067a4d9c2e24027804e014609585470059009e0c384e50182009c0288c0917060d4446c924d0091014627280c1004e10d40c385250082003cb11803116aa17a404784c704822e74769807707ea3dd41b08be080832aac007803f008216b400d8abd154a2aec027cdff01690126a6880b4808300b400a8ab9007e00b42a3812b1556588c55e402b8ab200aa016c0a1001e00b40068187018204fc296403f801e009ca0680a1005a003428680c08007000c907403b830e00ec01f804103120124363404d94a601aa020c187007600fc020804b88860126518800c808311cc01f803b030e09a201fc03f28b6003201fc0a10076061c01f80410b52164c2e6804f001a0ea428890f4808312c4073403d8146147a01dc03b0fd600f403280a1084219340c38f1505ca02b4565403d896e00f201fc187001e00b201ec0a1030e00b407e8187014200b40078ab720b611cc529864d00322b4c565856f158900ee050818701220c0478a403986a2237c46e8901110a214429e80910862106c0a9808b0fb500ce2ca80390e5e11cc014803303a6301423b8be117da103c350858d085e58c44854039861a00340968abd012204fc5d896cb11ba221418081508067003c24e86a5001a14940968abd012236940a8403198165bdc604402b87aa35e46054011816a00448d1803b2369004605c807b2351002e2f38f008007000400591ff00d2003400883f723ce13740158333016a11e420c86ab0caa15e42d5877f0b9e489c0f9862d0072000a015ce4b001647fc006801107ee479c26e80010ebe13cc27785ad0d56173423c82130b0a009c05a8fa108ba10945f04011801a002c7e2894b0016003420084dd000200c401e801100c200ac19991ff016a189c23c841908b611bc07b87171f421134912402b8002002c26e803d001a1004018802b007e0d7409584e9226618a40a281350a6a410c30e80030bfa06c4019403f89ba07643af401180222734095403d9fb6002c058800b22e2002c26e800d08023f1423080b51a3e05c42ad40318016000490f8ff5240613a423080b5156604ac063847901ee17fc2268fa68057002c7a9800c8017002c039943d005d002e0188073001650f4377835d0a56) (q (ReplayFast.packedGroup 6 0x37c1ba884b017e10b2013c003080e129c33d804f00950096013800e802f000c60287b91815003e0b28aab005a01141a281ab0d2e5034af080090f022ac401283471572061cb288017001e034c55784bb0a56168c6d58dad1e76583c56d809d119a499a022cab100062adc55e86e1005a009455c8abd06de30cc553402d80062adc0078aaf003e2aea012c003001e2adc557801f004a0aa401683450d2e2aea016c02d157a000c2d6833d156e003c557832b00a201140b14051825a04fc1ea8ab2805b2af40168aa8808b03643a38ab0805b5ae4558402580062adc0078aaf03a61f241a38abb004a2af4ab08ab0804b06ac00495e100d9003e2d6802d0d56003c0168014801f003c038802d004a0d1c029945b00d20114033807500a2069c00182450245014600185ad100a164c30780510382091487a83b280eb000c39540678b5a000c016807100a6516c0348045100a164c0c481b90866160c089872b099501162d688050b260e4c022806680d3000c029945b00e228c403a867b2ca2297a029c0a100e213fc029406780ce0622029c00300e2294c016867b0afd003e038802d00d2003c027c4ff0029003e001806900e22014016859300ee06b4529803b009e003c0298e0700f218dc9ec85f30822144c2d6807c801f16b42c980750102003a027c07700d2013c03a86a9001d013e03880690076014c027807999060dca03bc00300d219ec034802d0097012c2bf4073812a10848ff40158b5a0052038c003004a2af455b85f1156101be09f806480d316b4355802d804a061c0168069035660a400495e1068e01b600180d7281a408c8199761057252aa034c1871572000c01280690a8e2af40168525156e106c55892f711260aa44d086ed250901a60c38025156601a455e402d957601b4012830f005901b60c38ab880d704b40064069ac462ae202cc003241248343bf81fb0c6e61ec02c4067a1ea06e2032c0290019018e40186dc80c316b46d4405f867a0b1202ec06d00de0b1202dc6d7074101662c9816c801f061c007404d82ca013202ac4010d8d014e0c386ca80a3585c38d404f80061552010c02100b501260019302808b000c4dd40438b2a2772020c003169d00fe05a8be6806f16546c6403580060922018c0030cf500be0019486805b2aec3a09491064a0cac3c0866f157900ae2d68bc30b4e1b844278b1516ea03641a08163025a00ac1978b9f2f7204ac49c89a1110a08fc5a1402b978609dc5a140278dc2124434e929505be261200dcbb7177e243c42992c1249e268c4b7801b00562f0c37094f7004e0b7ca9e8bc080372edc5ba801b0dca009c5e0402b868600ac1548697178211d45a1402b82ba1b6433540278b2a4b044b7849102ba0aa49618d8c80471a74949401fac66368200dcbb71b662dd200ac6ab0019004e24386e120950046128814a801f00ec3fd400382ca00b400f8003002a004416e82db067600fc154801f2c2e003c5e180110026006c01680290256003c00f8003002a0b7416d833b007e2efc5e08497006d003e05a802d003600a409585a3001e007c001801500220b7416d833b007e004c18d80230e42568436c87330d1e05cc603402386a2236c927801f005a00540099617181622ac604401b803e00b4001801500220b7416d833b007e004c12980b52c2e003c069801b00461cec01382a9154200ac7d58fa71f323da423181b11e5a085c7b8402b955e010c0718476804f000c00780230e661a3c00f802d002a004416e82db067600fc0098027008605cc3a94027801e000c011873b003e0044016801505ba0b6c19d8253002600fc00d80d3016a3eac7d38f991ed2118c23d8f2d168e085c0d88f708047004c00f802d0006005400882dd05b60cec01f800f004e1cf49e480d31ef6464c8c384670f96008a013c6d9003e000c008802d002a0b7416d833b04a6004c01f801b01a6585c10f82192f720b14095812d05c204ec0158525004e0544041895300a1009e4408885005e493446e893906a22f0a00dc00f04f6278c9b1987327b61cf2009c01f005a005400882db06760b74007880309f61b0403b838d063e1ab44ef846b082e14fc10885ad093a165440192730589004600980110106007c0168003068200d401f800f05e242cc7b3814d00aa0b0a009caa10022020c00f802d00060d0401a803f002a003c8ac91b9218a03e406980131fc6094c10b8cc080230044773802d0b5a4564550801f00060d0401a803f1eea02d400791b91f0e03dc0a48fe30c5e087c013804080233b9c8ac801f00060d0400780110e66087ca5a82c5290a01144f74011805a16b487495d1003e000c1a08035007e005405a800f28aa1c8c1478011213a072c22f8031004e043400d93c88063432c8d281b1224d004600f8341001e01c410b82c5002200c4a2b403f801e08ecb1389df12f60d5a01ac02d002a00fc2f48034807f00fc0168015000602d400f800f009e57842cd8c7d011e00d40ba8ec10b2a32c435f8ebb04321cca01fc03f0091013e0049032809300b42d680090006003c38780592bc217a400d902920563dd41fa8f350816409201fc02d0b5a002400a8003016a007c00780350b2a17a400d8cb11eea009c1fa8049007e405c814902b20023cd4813902501ee03a47d78217202500fe007803f0d7e05d2024c47b069a) (ReplayFast.packedGroup 6 0x54c3eb8029010619340154001800e14f4c1482a90636004c0338351007200cc46d88dd094e04ac45d8923110a21440168001026a04cc5d8805f00622e7408e80090f42027c3b084db02a6413438b826d02ae548a018c007071a1b0403187512eb6506c3ed864d02d100b6003812b025a03545aa4013800e588cbe1812b00262372015c0110b2a129c06b940d0c7e1544161816708720dec34080a6804f460c203917a804b001c3ec84f31369008e03580ee802f00440188016803300440294015800e10dc00a4017800e151420d8355243d004e44280070052004c03240158122054a009c12d01dd00463e4800782ca001c5df800702ca2edc003801114a6059403a8bc300262ed40128bc106de038c3a7800901fa0dbc07181871686408c03d80351d3a40cc1f284950079004e0b2807514a62f0c3708051002a129c00b8023168643c400c801319da1d3a011c4a71e1201ec5a1401794a6009a00ac3010122005408786ba802b024401d8a53030e01649068f030c9a013c1a0805d0136523401580548023005c0b2812b000e00440c38bb50a5600545e0836f0e9e282a00ac58d081e12ec2d181870ffe00945e180d71c961b6401188d08023005c02881650256061c0038011002a14ac2538bc30dc24834013c08d004300645a14017800e059403a401181ce009a003c011007e001c06f80e70076061c180870a800f004401f8007002e034c03e8021005a2f7c06682a8805b00842998165005a11dc5299651281a04ac23e87810b4604d463d83a511b100b603e80d301863ea2010c04b00d20264154401781ca004401f800702ca005c0958021005a01a4a0687a30f020d1406b830f2ca2201401b832700f100de1a788d900f2230c09a8933053e01dc12580aa805b0084008940d0f461e040b2803f01ca001c00b9651068a035c402812b006e2f7c5d18327026a24cc63d802d171d00de36c9651100a00dc18780a2806f2ebc1938135126648f45cd802d91b25b540554021802200fc0038021005a491401b82e306160c3c2a0809d026e2e6a016cbe1003e302a010c06700960594008803f000e039400b812b065602d40108069010201c4187859111d2010403b97c330be295405480ed11b61d643b186950f2e029406d8109126a024c047808910910086008803f02ca001c07280170256168c08f8078802f294c01085ed002e01a42f6804b00f2294c0338dff0b220c3c3ff85a70656103c0e981872d9614bcbe988d911b6020403887810c561e5436c86e72582230c482924f102e1a8c2eb802d08da0e2c4ab851f2e7e04b40ac824b25a6321200bc037002e2ec419387b917c100de92288930bc2083a010ca530041005e68d8ce1064e005a010c02100ee61240344021804215049228ca93092346a010c0211736319c6054021804a61245ce4007830e05941b780e3009a03f402285f7039e008401b87510bc619a4003812b0f520e5c01e80ea800f1a3c0048473030e001ca8f811d09f9001e0038076808b0134030816502560dbc0c380d3001213f4357804480c3034c18d836f14a600241548033248a012c06380c91e8901361b78187018200ec00480a120dd00fe0088165007e01345d2832701ba0dbc5c8800902420b54819404d81ca59445f6832b01ba0dbc5c898b911be237443c888516920dbc5c880bd01b25ee4062812a807f00fc0b2801517da0cac026833d00c20dbc2f68beb02560c3cc3a85a5015223640a08781249a2dec56c883111d2056436c8035169208cc00c82f7059d013600a8bed02ca2e9491e88d9249a52fc095804d00c32e44039803b00c101ce060984917d501865c88009024240ca026cced00322d2200ad65114a6061c34380150122297c0268f14802300445f44053863a0d142c9940d0ab602fc2a7850d00c9009e006812b28b6025413180728023014c0088bdd06a2236446d88df249a493c4b988931b42302460383450d2e035c15486d9019d00460088c0701e203640458b8300c2014c028816506a223649268893181206ac0d382b9004e46e2008c0f101162e0c1a0805300a20c3c9228c0902e61a3c34f965305522d4400c807b06a217742f288dd06ae22145cc8121002103c6029805116a201ec0524047a49206141ab402b808e3b62007c02b001d006e00d800e8047008c00740138026003a008c011001d000e001886c807300e400740ef837e003a076c003022903a6001877281cf000c22340e5800611e2071c5ad0a310386b2a800e81bf16b425240dd8006120206dc48d001d035611f800e81a311d400740cf82ba003a066c2b7001d0246048800e81971b8c00740c9869a003a063c0030a7103163c4800e8187000c1a940c18b5a10aa05fc003039102f6b52800e817358b400740b783fa003a05ac84f001d02ce6e9800e8163000cb1740af80064f8a056d7c1001d02ae00195c8814f16b41ac40a5acea003a051d4e3001d02767c2800e813325b4007409780064ff2049c0dd001d023e06f800e811b000c94f408b81c2003a044c0bf001d021e248800e8103000c50b407f820a003a03ec0030da501ee047800e80f3000c5d5407780062e5a03ac003177901c60018b8080d3000c601406780063012029c00318010146243800e809f000c384404b80062f6a022c347006a3dea016c00f01ba05bc0aa800f01ba))) (q (ReplayFast.packedGroup 5 0xc00485250219002600280010006129c0088007003250340928c22800b001c001853d000a00a400b8074800b001c29e8001178201d4001812b1082005c0088b8b00ea129c5db805100a6001c008812b17821d745e192190f165da4a25921a8007001c0008005001e0d4429e88dd110a000c08c8008800700440038001000a003c0348bdf010e14f400180390a8e005409287512306003400d833d1406168200dc01105b6003200ac0070002001400780690a7a0bac5a9400fac8e001a002c007000201d45da8bc10d3a1d74753899512e603445a14003800e000409580030232001403a8bb50eb62f02002c007000a02145ef868906a10016003853506a223744428005001302b45a940058eba001a001c011000e04ac29a8001000601ec00281250dae0b7402d905f05d6031a002c011000a0b6c072800c800b0cf41298009000a060c26280ff230607847698407129602da004c011067a0c7412996fb289a3d6cbb48097009202c45439433001206a415280468013015c01790b080072d0c0208b47003e2d4a000c00300022ed400481ab0022001c03a8bb70036003a001c011000e002400081ab0a7a000c03380e5001a0b6c020962300f604acbeb80a48007001c29e80090356000440183510072237c46e887912e62214428801517c2021c001812b0022001c043800d05b62d5419e825300f6194ca7780b9005e01fc012842922c9000e00380110a7a003440185470006460a00ac00706a2237442888d9249a00e429e800910060cacb1194f70256151c8c18015174a1e34a818b48802b0cf4129802e801b159c8dc4009800e00440008009001a010ca0680d3002a00740638077009614f43b080c91e823cec14480af080e046c127401d80220aa406b86d900120d4403688df02ea25cc0674015800e034c00480750e9e2ed41fd853d0196101c79d400d800e14f40038001003a0024006812b002a04b4010805f01b2009c82a8407209a588c033808717c1009e0ba80c70286021c0524021802204ac16b835b2fc500360088009001a0b5c8de85672066151c07491b8801b00444018595027e003439784730ace000c013401d800e002403a874f176a14f4043904d080e415200ac0071b4a588c08e814e802701445db40018002004c00e874e80270004c1482a900262f0c00a801d871a1dac0104015800e00445c5800906221d84819801d05ae01bc0954013802206ac3a7800900d900060088007305214f4000801306a2237c46e897310a206ac00480d7281a01b436c878102421f545c8875101c21a3c0c94013800e14f400081ab281a01dc06387810ec210341818987002a) (q (ReplayFast.packedGroup 2 0x2d4a005c00305520014000805117d6000c1548005049a002600182a9000a0004009800705522f04455899512e61a7c38c8009000e002c5e040098db21e04b3380bb17850016003800100ea01a4b1988aa8007001c00280031b4a008a001c007000a000c0008009005204ac1a8962311b6302c58d96448013) (ReplayFast.packedGroup 0 0x59400182a9000a0024126800700060aa400280010012002c1a888df0166)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40013 : (runProg 6 (evenMask 217) (s40013,get4 s40013 0) p40013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h42 h64 h72 h76 h78 h79 h80 h84 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s40013 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 (R u29 Z3121 29) 45),(R Z7204 u28 28),(R u1 Z3 1)⟩,⟨Z1148,(R (R Z4156 u14 14) u78 78),Z7782,Z1148⟩,⟨Z1865,(R (R Z5187 u14 14) u78 78),Z1865,Z1865⟩,⟨(R u49 Z2528 49),(R Z6488 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z139,Z3432,(R Z7336 u24 24),Z139⟩,⟨Z1347,(R Z4628 u103 103),Z1347,Z1347⟩,⟨Z2037,Z5547,Z2037,Z2037⟩,⟨(R u113 Z2708 113),(R Z6737 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3656,Z7550,(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),(R Z4839 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2217,Z5779,Z2217,Z2217⟩,⟨Z2831,(R (R Z6855 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨Z908,Z3859,(R Z7671 u24 24),Z908⟩,⟨(R Z1759 u106 106),(R (R Z5111 u14 14) u78 78),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u109 Z2325 109),Z6080,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2999,(R Z6986 u28 28),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3207 u128 128),(R Z7232 u24 24),(R u65 Z29 65)⟩,⟨Z1186,(R (R Z4179 u14 14) u78 78),Z7823,Z1186⟩,⟨Z1935,(R Z5353 u84 84),Z1935,Z1935⟩,⟨Z2575,Z6556,Z2575,Z2575⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3506,Z7378,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R Z1384 u28 28),(R (R (R (R Z4752 u14 14) u72 72) u78 78) u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2054,Z5606,Z2054,Z2054⟩,⟨Z2750,(R Z6768 u28 28),Z2750,Z2750⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z3707,(R Z7573 u24 24),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u93 Z1535 93),(R Z4873 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2240,(R Z5828 u103 103),Z2240,Z2240⟩,⟨Z2869,(R (R Z6882 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z980,Z3883,(R (R (R Z7696 u28 28) u64 64) u128 128),Z980⟩,⟨(R Z1813 u103 103),(R (R Z5128 u14 14) u78 78),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u45 Z2385 45),Z6184,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3029,(R (R Z7021 u64 64) u128 128),Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3317,Z7259,(R u65 Z62 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4284 u84 84) u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1963,(R Z5385 u84 84),Z1963,Z1963⟩,⟨(R u113 Z2613 113),Z6632,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z263,Z3570,(R (R Z7501 u24 24) u28 28),Z263⟩,⟨Z1407,(R (R Z4786 u72 72) u84 84),Z1407,Z1407⟩,⟨(R u45 Z2095 45),Z5670,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2775,(R (R Z6818 u24 24) u28 28),Z2775,Z2775⟩⟩,⟨⟨(R Z562 u76 76),Z3758,Z7618,(R Z562 u76 76)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R (R Z5076 u14 14) u78 78) u84 84),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u12 Z2260 12),Z5964,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u49 Z2907 49),Z6914,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4017 u72 72) u103 103),(R Z7719 u28 28),(R u29 Z1056 29)⟩,⟨Z1830,(R (R Z5146 u14 14) u78 78),Z1830,Z1830⟩,⟨(R (R Z2460 u16 16) u64 64),Z6256,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3048,Z7088,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3359,Z7307,(R u1 Z99 1)⟩,⟨Z1307,(R Z4524 u103 103),Z1307,Z1307⟩,⟨Z1984,(R Z5415 u84 84),Z1984,Z1984⟩,⟨Z2653,Z6692,Z2653,Z2653⟩⟩,⟨⟨Z310,Z3618,Z7526,Z310⟩,⟨(R u29 Z1469 29),(R Z4812 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u42 Z2160 42),Z5707,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨Z2795,(R Z6835 u28 28),Z2795,Z2795⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z3800,(R Z7646 u24 24),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5093 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2301 45),Z6020,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u42 Z2962 42),Z6954,(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨Z1127,(R (R Z4136 u14 14) u78 78),Z7748,Z1127⟩,⟨Z1849,(R (R Z5164 u14 14) u78 78),Z1849,Z1849⟩,⟨(R u113 Z2510 113),Z6412,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3082,(R Z7124 u28 28),Z3082,Z3082⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 (R u93 Z3151 93) 109),Z7209,(R u1 Z12 1)⟩,⟨(R Z1171 u24 24),(R (R Z4165 u14 14) u78 78),Z7797,(R Z1171 u24 24)⟩,⟨Z1869,(R (R Z5191 u14 14) u78 78),Z1869,Z1869⟩,⟨(R u49 Z2532 49),(R Z6508 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u12 Z150 12),Z3437,(R Z7344 u28 28),(R u12 Z150 12)⟩,⟨Z1354,(R Z4644 u103 103),Z1354,Z1354⟩,⟨Z2041,(R Z5563 u103 103),Z2041,Z2041⟩,⟨(R u113 Z2720 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z429,Z3677,Z7555,Z429⟩,⟨Z1500,(R Z4846 u72 72),Z1500,Z1500⟩,⟨Z2223,Z5788,Z2223,Z2223⟩,⟨(R Z2837 u103 103),Z6859,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z930 u84 84),Z3866,(R Z7678 u24 24),(R Z930 u84 84)⟩,⟨(R Z1763 u106 106),(R (R Z5115 u14 14) u78 78),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u45 Z2331 45),(R (R Z6097 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3004,Z6994,Z3004,Z3004⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3228,(R Z7240 u28 28),(R u65 Z34 65)⟩,⟨Z1192,(R (R Z4184 u14 14) u78 78),(R (R Z7831 u64 64) u128 128),Z1192⟩,⟨Z1943,(R Z5358 u84 84),Z1943,Z1943⟩,⟨(R u49 Z2579 49),(R (R Z6567 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z218,Z3528,(R (R Z7391 u64 64) u128 128),Z218⟩,⟨Z1391,(R (R (R Z4756 u14 14) u72 72) u78 78),Z1391,Z1391⟩,⟨Z2068,Z5624,Z2068,Z2068⟩,⟨Z2755,(R (R Z6778 u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3715,(R Z7580 u28 28),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1555 29),(R (R Z4880 u72 72) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u42 Z2245 42),Z5856,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z2876,(R Z6890 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z3903 u14 14) u78 78),(R Z7701 u28 28),(R Z985 u84 84)⟩,⟨Z1818,(R (R Z5133 u14 14) u78 78),Z1818,Z1818⟩,⟨(R u109 Z2409 109),Z6200,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3033,(R (R Z7030 u64 64) u128 128),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,Z7267,(R u65 Z66 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4303 u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1967,(R Z5389 u84 84),Z1967,Z1967⟩,⟨(R u113 Z2617 113),Z6648,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z283,Z3577,(R Z7512 u28 28),Z283⟩,⟨Z1411,(R (R Z4790 u72 72) u84 84),Z1411,Z1411⟩,⟨(R u109 Z2128 109),Z5679,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2779,(R Z6822 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z580 12),Z3762,(R (R Z7634 u24 24) u28 28),(R u12 Z580 12)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨Z2274,(R Z5984 u24 24),Z2274,Z2274⟩,⟨(R u113 Z2933 113),Z6919,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4036 u72 72),(R (R (R Z7729 u28 28) u64 64) u128 128),(R u93 Z1077 93)⟩,⟨Z1834,(R (R Z5151 u14 14) u78 78),Z1834,Z1834⟩,⟨(R u80 Z2470 80),Z6284,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3052,(R (R Z7094 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3375,Z7313,(R u1 Z103 1)⟩,⟨(R Z1330 u28 28),(R Z4559 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z1996,(R Z5456 u103 103),Z1996,Z1996⟩,⟨Z2662,(R (R Z6708 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z323,Z3633,(R (R Z7530 u64 64) u128 128),Z323⟩,⟨(R u29 Z1473 29),(R (R Z4818 u72 72) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2198,(R Z5727 u103 103),Z2198,Z2198⟩,⟨Z2803,Z6839,Z2803,Z2803⟩⟩,⟨⟨Z830,Z3820,(R Z7653 u24 24),Z830⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5098 u14 14) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2306 45),Z6032,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2976,(R (R Z6958 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z1134,(R (R Z4142 u14 14) u78 78),Z7754,Z1134⟩,⟨Z1853,(R (R (R Z5169 u14 14) u78 78) u103 103),Z1853,Z1853⟩,⟨(R u113 Z2514 113),Z6432,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3092,Z7145,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3179 u64 64),(R Z7215 u24 24),(R u65 Z21 65)⟩,⟨Z1177,(R (R Z4170 u14 14) u78 78),Z7803,Z1177⟩,⟨(R u109 Z1905 109),(R Z5335 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2552 113),(R Z6524 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3491,(R Z7350 u28 28),(R u12 Z159 12)⟩,⟨Z1358,Z4683,Z1358,Z1358⟩,⟨Z2046,Z5579,Z2046,Z2046⟩,⟨Z2736,Z6755,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z446 65),Z3683,(R (R Z7563 u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R u29 Z1505 29),(R Z4856 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2230,(R Z5793 u103 103),Z2230,Z2230⟩,⟨Z2841,Z6864,Z2841,Z2841⟩⟩,⟨⟨Z934,Z3875,(R (R (R Z7684 u24 24) u64 64) u128 128),Z934⟩,⟨Z1788,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1788,Z1788⟩,⟨(R u45 Z2337 45),Z6148,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3009,(R (R Z7008 u64 64) u128 128),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3235 u64 64),(R Z7245 u28 28),(R u1 Z38 1)⟩,⟨Z1197,(R Z4256 u84 84),(R (R Z7839 u64 64) u128 128),Z1197⟩,⟨Z1949,(R (R Z5374 u84 84) u103 103),Z1949,Z1949⟩,⟨(R u49 Z2589 49),Z6596,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3538,(R Z7489 u24 24),(R u65 Z232 65)⟩,⟨Z1395,(R (R (R (R Z4760 u14 14) u72 72) u78 78) u103 103),Z1395,Z1395⟩,⟨(R (R Z2079 u72 72) u103 103),Z5638,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2764,Z6801,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z516 12),Z3722,(R (R (R Z7587 u28 28) u64 64) u128 128),(R u12 Z516 12)⟩,⟨(R u29 Z1568 29),(R Z4899 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2250,Z5867,Z2250,Z2250⟩,⟨Z2885,Z6904,Z2885,Z2885⟩⟩,⟨⟨Z993,(R (R (R Z3980 u14 14) u72 72) u78 78),(R Z7706 u28 28),Z993⟩,⟨Z1822,(R (R Z5137 u14 14) u78 78),Z1822,Z1822⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6212,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3038,(R (R Z7052 u64 64) u128 128),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3333,Z7273,(R u65 Z70 65)⟩,⟨(R u29 Z1266 29),Z4336,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1971,(R (R Z5396 u84 84) u103 103),Z1971,Z1971⟩,⟨Z2645,Z6656,Z2645,Z2645⟩⟩,⟨⟨(R Z296 u72 72),Z3591,(R Z7517 u28 28),(R Z296 u72 72)⟩,⟨Z1446,(R (R Z4797 u72 72) u84 84),Z1446,Z1446⟩,⟨(R u42 Z2146 42),Z5694,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2783,(R Z6827 u24 24),Z2783,Z2783⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3767,(R (R Z7638 u24 24) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R Z5085 u14 14) u78 78) u84 84),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5993,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2946,(R (R Z6931 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z1091,(R (R (R Z4125 u14 14) u78 78) u84 84),Z7734,Z1091⟩,⟨Z1838,(R (R Z5155 u14 14) u78 78),Z1838,Z1838⟩,⟨(R Z2482 u128 128),(R Z6356 u24 24),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3066,Z7101,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3385,Z7317,(R u65 Z117 65)⟩,⟨Z1336,Z4579,Z1336,Z1336⟩,⟨Z2003,Z5499,Z2003,Z2003⟩,⟨Z2671,(R Z6720 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u79 Z343 79),Z3642,Z7535,(R u79 Z343 79)⟩,⟨(R u29 Z1483 29),(R Z4825 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2206,(R Z5753 u103 103),Z2206,Z2206⟩,⟨Z2809,Z6843,Z2809,Z2809⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3827,(R (R (R Z7659 u24 24) u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,(R (R Z5102 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u109 Z2314 109),Z6048,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2987,(R (R Z6970 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z1139,(R (R Z4147 u14 14) u78 78),Z7769,Z1139⟩,⟨Z1857,(R (R Z5179 u14 14) u78 78),Z1857,Z1857⟩,⟨(R u113 Z2519 113),(R Z6456 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3099 u128 128),(R (R Z7157 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3183,(R Z7228 u24 24),(R u65 Z25 65)⟩,⟨Z1181,(R (R Z4174 u14 14) u78 78),(R (R Z7816 u64 64) u128 128),Z1181⟩,⟨Z1924,(R Z5347 u84 84),Z1924,Z1924⟩,⟨(R u113 Z2556 113),Z6541,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3500,(R (R Z7361 u64 64) u128 128),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1380,Z4712,Z1380,Z1380⟩,⟨Z2050,Z5586,Z2050,Z2050⟩,⟨Z2744,Z6759,Z2744,Z2744⟩⟩,⟨⟨Z459,Z3690,(R Z7569 u24 24),Z459⟩,⟨(R u93 Z1528 93),(R Z4865 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2236,Z5807,Z2236,Z2236⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6873 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z959,Z3879,(R Z7689 u28 28),Z959⟩,⟨Z1800,(R (R Z5124 u14 14) u78 78),Z1800,Z1800⟩,⟨(R (R Z2381 u78 78) u106 106),Z6164,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3018,(R (R Z7015 u64 64) u128 128),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3259 u128 128),Z7250,(R u1 Z42 1)⟩,⟨Z1229,(R Z4275 u84 84),(R (R Z7848 u64 64) u128 128),Z1229⟩,⟨Z1956,(R Z5380 u84 84),Z1956,Z1956⟩,⟨(R u113 Z2603 113),Z6620,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z3563,Z7494,Z247⟩,⟨Z1402,(R (R (R Z4765 u14 14) u72 72) u78 78),Z1402,Z1402⟩,⟨Z2083,Z5652,Z2083,Z2083⟩,⟨Z2771,Z6810,Z2771,Z2771⟩⟩,⟨⟨(R u79 Z551 79),Z3738,(R (R Z7611 u64 64) u128 128),(R u79 Z551 79)⟩,⟨(R u93 Z1583 93),(R Z4903 u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u42 (R u12 Z2255 12) 42),Z5942,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R Z2890 u128 128),Z6909,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z4011 u72 72),(R (R (R Z7711 u28 28) u64 64) u128 128),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1826,(R (R Z5142 u14 14) u78 78),Z1826,Z1826⟩,⟨(R Z2456 u64 64),(R (R Z6229 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3044,(R Z7083 u24 24),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3341,(R (R Z7282 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),(R Z4483 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,(R Z5410 u84 84),Z1975,Z1975⟩,⟨Z2649,(R (R Z6672 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z300,Z3614,(R (R (R Z7521 u28 28) u64 64) u128 128),Z300⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z4805 u72 72) u103 103),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u42 Z2156 42),Z5700,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2787,(R Z6831 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z3793,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u80 Z1644 80),(R (R Z5089 u14 14) u78 78),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2297 45),Z6004,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2953,Z6949,Z2953,Z2953⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4131 u14 14) u78 78),Z7741,(R Z1119 u24 24)⟩,⟨Z1845,(R (R Z5160 u14 14) u78 78),Z1845,Z1845⟩,⟨(R u113 Z2506 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7112 u24 24),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3395,(R (R Z7331 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1343,(R Z4589 u103 103),Z1343,Z1343⟩,⟨Z2033,Z5527,Z2033,Z2033⟩,⟨(R Z2678 u84 84),Z6731,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z360,Z3649,(R (R Z7545 u64 64) u128 128),Z360⟩,⟨(R u93 Z1488 93),(R Z4835 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2212,(R Z5764 u103 103),Z2212,Z2212⟩,⟨Z2818,Z6849,Z2818,Z2818⟩⟩,⟨⟨Z883,Z3854,(R Z7665 u24 24),Z883⟩,⟨Z1735,(R (R Z5106 u14 14) u78 78),Z1735,Z1735⟩,⟨(R u109 Z2319 109),Z6064,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2995 u106 106),(R Z6979 u24 24),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z1144,(R (R Z4151 u14 14) u78 78),Z7776,Z1144⟩,⟨Z1861,(R (R Z5183 u14 14) u78 78),Z1861,Z1861⟩,⟨(R u49 Z2524 49),(R Z6472 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3103 u128 128),(R Z7176 u24 24),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 (R u93 Z3141 93) 109),Z7205,(R u1 Z5 1)⟩,⟨Z1167,(R (R (R Z4158 u14 14) u78 78) u103 103),(R (R Z7786 u64 64) u128 128),Z1167⟩,⟨Z1866,(R (R Z5188 u14 14) u78 78),Z1866,Z1866⟩,⟨(R u49 Z2529 49),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z141,Z3433,(R Z7341 u24 24),Z141⟩,⟨Z1348,(R Z4636 u103 103),Z1348,Z1348⟩,⟨Z2038,Z5550,Z2038,Z2038⟩,⟨(R u113 Z2713 113),Z6742,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3660,(R (R Z7551 u64 64) u128 128),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1495 93),(R Z4840 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2219,Z5780,Z2219,Z2219⟩,⟨(R Z2834 u103 103),Z6856,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z926,Z3860,(R (R (R Z7672 u24 24) u64 64) u128 128),Z926⟩,⟨(R Z1760 u106 106),(R (R Z5112 u14 14) u78 78),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6084,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3000,(R Z6987 u28 28),Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3208 u128 128),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1187,(R (R Z4180 u14 14) u78 78),Z7824,Z1187⟩,⟨Z1936,(R Z5354 u84 84),Z1936,Z1936⟩,⟨(R u49 Z2576 49),Z6560,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3512,(R (R Z7382 u64 64) u128 128),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1385 u28 28),(R (R (R Z4753 u14 14) u72 72) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2055,Z5607,Z2055,Z2055⟩,⟨Z2751,Z6771,Z2751,Z2751⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3708,(R Z7574 u24 24),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1552 u78 78),(R Z4874 u72 72),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2241,(R Z5831 u103 103),Z2241,Z2241⟩,⟨Z2870,(R (R Z6883 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z982,Z3884,(R Z7697 u28 28),Z982⟩,⟨(R Z1814 u103 103),(R (R Z5129 u14 14) u78 78),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 Z2393 45),(R Z6188 u24 24),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3030,Z7022,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3318,(R (R Z7264 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4292 u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1964,(R Z5386 u84 84),Z1964,Z1964⟩,⟨(R u113 Z2614 113),Z6636,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3572,(R Z7505 u24 24),(R Z269 u14 14)⟩,⟨Z1408,(R (R Z4787 u72 72) u84 84),Z1408,Z1408⟩,⟨(R u45 Z2096 45),Z5671,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2776,(R Z6819 u24 24),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z567 12),Z3759,(R (R Z7622 u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R u93 Z1594 93),(R (R (R Z5077 u14 14) u78 78) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u12 Z2261 12),Z5968,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u113 Z2921 113),Z6915,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1065,(R (R Z4019 u72 72) u103 103),(R (R (R Z7722 u28 28) u64 64) u128 128),Z1065⟩,⟨Z1831,(R (R Z5147 u14 14) u78 78),Z1831,Z1831⟩,⟨(R (R Z2461 u16 16) u64 64),Z6268,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3049,Z7089,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3361,(R Z7309 u28 28),(R u1 Z100 1)⟩,⟨Z1327,Z4532,Z1327,Z1327⟩,⟨Z1987,(R Z5416 u84 84),Z1987,Z1987⟩,⟨Z2654,Z6696,Z2654,Z2654⟩⟩,⟨⟨Z316,Z3619,Z7527,Z316⟩,⟨(R u29 Z1470 29),(R Z4814 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u42 Z2162 42),(R Z5717 u103 103),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z2796,(R Z6836 u28 28),Z2796,Z2796⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z3811,(R Z7647 u24 24),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2302 45),Z6024,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2964,Z6955,Z2964,Z2964⟩⟩,⟨⟨Z1128,(R (R Z4138 u14 14) u78 78),Z7749,Z1128⟩,⟨Z1850,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1850,Z1850⟩,⟨(R u113 Z2511 113),Z6416,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3086,(R (R (R Z7127 u28 28) u64 64) u128 128),Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3158,Z7210,(R u1 Z18 1)⟩,⟨(R Z1172 u24 24),(R (R Z4166 u14 14) u78 78),Z7798,(R Z1172 u24 24)⟩,⟨Z1870,(R (R Z5192 u14 14) u78 78),Z1870,Z1870⟩,⟨(R u113 Z2549 113),(R Z6512 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u12 Z152 12),Z3439,(R Z7345 u28 28),(R u12 Z152 12)⟩,⟨Z1355,(R Z4647 u103 103),Z1355,Z1355⟩,⟨Z2043,(R Z5564 u103 103),Z2043,Z2043⟩,⟨(R u113 Z2726 113),(R Z6752 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3679,(R (R Z7556 u64 64) u128 128),(R u65 Z434 65)⟩,⟨(R u29 Z1501 29),(R Z4848 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2224,(R Z5790 u103 103),Z2224,Z2224⟩,⟨(R Z2838 u103 103),Z6861,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z931 u84 84),Z3868,(R Z7679 u24 24),(R Z931 u84 84)⟩,⟨Z1765,(R (R Z5116 u14 14) u78 78),Z1765,Z1765⟩,⟨(R u45 Z2332 45),(R (R Z6100 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3005,Z6995,Z3005,Z3005⟩⟩⟩,⟨⟨⟨Z35,(R Z3232 u64 64),(R Z7242 u28 28),Z35⟩,⟨Z1193,(R (R Z4186 u14 14) u78 78),(R (R Z7832 u64 64) u128 128),Z1193⟩,⟨Z1945,(R Z5359 u84 84),Z1945,Z1945⟩,⟨(R u49 Z2586 49),(R (R Z6568 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3531,(R (R Z7394 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1392,(R (R (R Z4757 u14 14) u72 72) u78 78),Z1392,Z1392⟩,⟨Z2070,(R Z5627 u103 103),Z2070,Z2070⟩,⟨Z2757,(R Z6794 u24 24),Z2757,Z2757⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3716,(R Z7581 u28 28),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1557 29),(R (R Z4881 u72 72) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z5857,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨Z2878,Z6894,Z2878,Z2878⟩⟩,⟨⟨(R Z986 u84 84),Z3958,(R Z7703 u28 28),(R Z986 u84 84)⟩,⟨Z1819,(R (R Z5134 u14 14) u78 78),Z1819,Z1819⟩,⟨(R u109 Z2411 109),Z6205,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3034,(R (R Z7033 u64 64) u128 128),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3327,Z7268,(R u65 Z67 65)⟩,⟨Z1254,(R Z4308 u84 84),Z1254,Z1254⟩,⟨Z1968,(R (R Z5392 u84 84) u103 103),Z1968,Z1968⟩,⟨Z2626,(R (R Z6649 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨Z292,Z3578,(R Z7513 u28 28),Z292⟩,⟨Z1412,(R (R (R Z4791 u72 72) u84 84) u103 103),Z1412,Z1412⟩,⟨(R Z2133 u106 106),(R Z5682 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2780,(R Z6823 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3763,(R (R Z7635 u24 24) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z5082 u14 14) u78 78) u84 84),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨Z2276,(R Z5988 u28 28),Z2276,Z2276⟩,⟨(R u113 Z2934 113),(R Z6920 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4039 u72 72),(R (R (R Z7731 u28 28) u64 64) u128 128),(R u93 Z1082 93)⟩,⟨Z1835,(R (R Z5152 u14 14) u78 78),Z1835,Z1835⟩,⟨(R u80 Z2474 80),(R (R Z6289 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3054,(R Z7095 u24 24),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3380,Z7314,(R u1 Z104 1)⟩,⟨(R Z1331 u28 28),(R Z4560 u103 103),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨Z1998,Z5464,Z1998,Z1998⟩,⟨Z2665,(R (R Z6712 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R Z324 u15 15),Z3635,Z7532,(R Z324 u15 15)⟩,⟨(R u29 Z1474 29),(R Z4822 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2199,(R Z5729 u103 103),Z2199,Z2199⟩,⟨Z2804,Z6840,Z2804,Z2804⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3821,(R Z7654 u24 24),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5099 u14 14) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2310 45),Z6033,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2979,(R Z6959 u24 24),Z2979,Z2979⟩⟩,⟨⟨Z1135,(R (R Z4143 u14 14) u78 78),(R (R Z7758 u64 64) u128 128),Z1135⟩,⟨Z1854,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1854,Z1854⟩,⟨(R u113 Z2515 113),Z6440,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3093,Z7150,Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3180 u64 64),(R Z7216 u28 28),(R u65 Z22 65)⟩,⟨Z1178,(R (R Z4171 u14 14) u78 78),(R (R Z7807 u64 64) u128 128),Z1178⟩,⟨(R u109 Z1906 109),(R Z5337 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2553 113),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z160,Z3495,(R Z7351 u28 28),Z160⟩,⟨Z1359,Z4684,Z1359,Z1359⟩,⟨Z2047,Z5580,Z2047,Z2047⟩,⟨Z2738,Z6756,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z447 65),Z3684,(R (R Z7565 u64 64) u128 128),(R u65 Z447 65)⟩,⟨(R u29 Z1507 29),(R Z4859 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2231,(R Z5795 u103 103),Z2231,Z2231⟩,⟨Z2843,Z6865,Z2843,Z2843⟩⟩,⟨⟨Z936,Z3876,(R (R (R Z7686 u24 24) u64 64) u128 128),Z936⟩,⟨Z1789,(R (R Z5121 u14 14) u78 78),Z1789,Z1789⟩,⟨(R u109 Z2357 109),Z6152,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3011,Z7009,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3237,(R (R (R Z7247 u28 28) u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1198,(R Z4264 u84 84),(R (R Z7841 u64 64) u128 128),Z1198⟩,⟨Z1951,(R Z5376 u84 84),Z1951,Z1951⟩,⟨(R u49 Z2590 49),(R (R Z6597 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3540,(R Z7490 u28 28),(R u65 Z233 65)⟩,⟨Z1396,(R (R (R Z4762 u14 14) u72 72) u78 78),Z1396,Z1396⟩,⟨(R (R Z2080 u72 72) u103 103),Z5643,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2768,(R (R Z6805 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z521 12),Z3724,(R (R Z7604 u64 64) u128 128),(R u12 Z521 12)⟩,⟨(R u93 Z1580 93),(R Z4900 u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u12 Z2251 12),Z5869,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2887 u128 128),(R Z6905 u24 24),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z999,(R (R Z3988 u72 72) u84 84),(R Z7707 u28 28),Z999⟩,⟨Z1823,(R (R Z5138 u14 14) u78 78),Z1823,Z1823⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6216,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3041,Z7054,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3335,Z7275,(R u65 Z71 65)⟩,⟨(R u93 Z1281 93),Z4384,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,(R Z5405 u84 84),Z1972,Z1972⟩,⟨Z2646,Z6660,Z2646,Z2646⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3594,(R Z7518 u28 28),(R (R Z297 u72 72) u78 78)⟩,⟨Z1452,(R (R Z4798 u72 72) u84 84),Z1452,Z1452⟩,⟨(R u42 Z2150 42),Z5695,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2784,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3769,(R (R Z7639 u24 24) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R Z5086 u14 14) u78 78) u84 84),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5996,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2947,Z6946,Z2947,Z2947⟩⟩,⟨⟨Z1095,(R (R (R Z4126 u14 14) u78 78) u84 84),Z7735,Z1095⟩,⟨Z1840,(R (R Z5156 u14 14) u78 78),Z1840,Z1840⟩,⟨(R u49 Z2490 49),Z6364,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7103,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3390,Z7318,(R u65 Z118 65)⟩,⟨Z1337,Z4580,Z1337,Z1337⟩,⟨Z2030,Z5516,Z2030,Z2030⟩,⟨Z2675,Z6726,Z2675,Z2675⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3644,Z7536,(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),(R Z4827 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2209,Z5757,Z2209,Z2209⟩,⟨Z2810,Z6844,Z2810,Z2810⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3829,(R Z7660 u24 24),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u42 Z1723 42),(R (R Z5103 u14 14) u78 78),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u109 Z2315 109),Z6052,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2990,(R (R Z6971 u24 24) u28 28),Z2990,Z2990⟩⟩,⟨⟨Z1140,(R (R Z4148 u14 14) u78 78),Z7770,Z1140⟩,⟨Z1858,(R (R Z5180 u14 14) u78 78),Z1858,Z1858⟩,⟨(R u113 Z2521 113),(R Z6460 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3100 u128 128),Z7161,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3202,(R Z7229 u24 24),(R u65 Z26 65)⟩,⟨Z1182,(R (R Z4175 u14 14) u78 78),(R (R Z7817 u64 64) u128 128),Z1182⟩,⟨Z1925,(R Z5349 u84 84),Z1925,Z1925⟩,⟨(R u113 Z2557 113),Z6544,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3501,(R (R Z7369 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1381 u28 28),Z4720,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2051,(R Z5600 u103 103),Z2051,Z2051⟩,⟨Z2745,Z6761,Z2745,Z2745⟩⟩,⟨⟨(R u12 Z462 12),Z3691,(R Z7570 u24 24),(R u12 Z462 12)⟩,⟨(R u93 Z1530 93),(R Z4867 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2237,Z5816,Z2237,Z2237⟩,⟨(R (R Z2865 u24 24) u64 64),Z6875,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z960,Z3880,(R Z7691 u28 28),Z960⟩,⟨Z1801,(R (R Z5125 u14 14) u78 78),Z1801,Z1801⟩,⟨Z2382,(R (R Z6168 u64 64) u128 128),Z2382,Z2382⟩,⟨Z3023,Z7016,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3260 u128 128),Z7251,(R u1 Z43 1)⟩,⟨Z1231,(R Z4276 u84 84),(R (R Z7852 u64 64) u128 128),Z1231⟩,⟨Z1957,(R Z5381 u84 84),Z1957,Z1957⟩,⟨(R u113 Z2604 113),(R (R Z6625 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z250,Z3564,Z7495,Z250⟩,⟨Z1403,(R (R (R Z4766 u14 14) u72 72) u78 78),Z1403,Z1403⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5654,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2772,Z6811,Z2772,Z2772⟩⟩,⟨⟨(R u79 Z555 79),Z3739,Z7612,(R u79 Z555 79)⟩,⟨(R u93 Z1590 93),(R (R (R Z5073 u14 14) u78 78) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u42 (R u12 Z2257 12) 42),(R (R Z5950 u64 64) u128 128),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨(R Z2891 u128 128),Z6910,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z1042,(R Z4012 u72 72),(R Z7715 u28 28),Z1042⟩,⟨Z1827,(R (R Z5143 u14 14) u78 78),Z1827,Z1827⟩,⟨(R Z2457 u16 16),(R (R Z6231 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3045,(R Z7084 u28 28),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3351,(R (R Z7286 u64 64) u128 128),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),Z4491,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,(R Z5411 u84 84),Z1976,Z1976⟩,⟨Z2650,Z6676,Z2650,Z2650⟩⟩,⟨⟨Z303,Z3615,Z7522,Z303⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z4809 u72 72),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u42 Z2157 42),Z5701,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z2789,(R Z6832 u28 28),Z2789,Z2789⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z3794,(R Z7643 u24 24),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u80 Z1646 80),(R (R Z5090 u14 14) u78 78),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2298 45),Z6008,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2957,Z6950,Z2957,Z2957⟩⟩,⟨⟨Z1122,(R (R Z4132 u14 14) u78 78),Z7742,Z1122⟩,⟨Z1846,(R (R Z5161 u14 14) u78 78),Z1846,Z1846⟩,⟨(R u113 Z2507 113),(R Z6404 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (R Z7117 u24 24) u64 64) u128 128),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3397,(R (R Z7332 u24 24) u28 28),(R u65 Z128 65)⟩,⟨Z1344,(R Z4592 u103 103),Z1344,Z1344⟩,⟨Z2034,Z5531,Z2034,Z2034⟩,⟨(R Z2679 u84 84),Z6734,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z366,Z3651,Z7546,Z366⟩,⟨(R u93 Z1489 93),(R Z4836 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2213,(R Z5767 u103 103),Z2213,Z2213⟩,⟨Z2820,Z6850,Z2820,Z2820⟩⟩,⟨⟨Z894,Z3855,(R (R (R Z7666 u24 24) u64 64) u128 128),Z894⟩,⟨Z1750,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1750,Z1750⟩,⟨(R u109 Z2320 109),Z6068,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2996 u106 106),(R (R (R Z6981 u24 24) u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z1145,(R (R Z4152 u14 14) u78 78),Z7778,Z1145⟩,⟨Z1862,(R (R Z5184 u14 14) u78 78),Z1862,Z1862⟩,⟨(R u49 Z2525 49),(R Z6476 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3104 u128 128),Z7180,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u109 (R u93 Z3147 93) 109),Z7206,(R u1 Z6 1)⟩,⟨(R Z1169 u24 24),(R (R (R Z4159 u14 14) u78 78) u103 103),(R (R Z7790 u64 64) u128 128),(R Z1169 u24 24)⟩,⟨Z1867,(R (R Z5189 u14 14) u78 78),Z1867,Z1867⟩,⟨(R u49 Z2530 49),(R Z6496 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u12 Z146 12),Z3434,(R (R (R Z7342 u24 24) u64 64) u128 128),(R u12 Z146 12)⟩,⟨Z1349,(R Z4639 u103 103),Z1349,Z1349⟩,⟨Z2039,(R Z5551 u103 103),Z2039,Z2039⟩,⟨(R u113 Z2714 113),Z6744,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3672,Z7552,(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1497 93),(R (R Z4841 u72 72) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2220,Z5784,Z2220,Z2220⟩,⟨Z2835,Z6857,Z2835,Z2835⟩⟩,⟨⟨Z927,Z3861,(R Z7673 u24 24),Z927⟩,⟨Z1761,(R (R Z5113 u14 14) u78 78),Z1761,Z1761⟩,⟨Z2329,Z6092,Z2329,Z2329⟩,⟨Z3002,(R Z6990 u28 28),Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3209,(R Z7238 u28 28),(R u65 Z31 65)⟩,⟨Z1190,(R (R Z4182 u14 14) u78 78),(R (R Z7826 u64 64) u128 128),Z1190⟩,⟨Z1937,(R (R Z5355 u84 84) u103 103),Z1937,Z1937⟩,⟨(R u49 Z2577 49),Z6564,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3525,Z7383,(R u1 Z195 1)⟩,⟨Z1388,(R (R (R Z4754 u14 14) u72 72) u78 78),Z1388,Z1388⟩,⟨Z2056,(R Z5609 u103 103),Z2056,Z2056⟩,⟨Z2753,Z6774,Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3710,(R (R (R Z7577 u24 24) u64 64) u128 128),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1553,(R (R Z4877 u72 72) u103 103),Z1553,Z1553⟩,⟨Z2242,Z5853,Z2242,Z2242⟩,⟨Z2872,Z6887,Z2872,Z2872⟩⟩,⟨⟨(R Z983 u84 84),Z3885,(R Z7699 u28 28),(R Z983 u84 84)⟩,⟨Z1815,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1815,Z1815⟩,⟨(R u45 Z2394 45),(R Z6192 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3031,Z7024,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3319,Z7265,(R u65 Z64 65)⟩,⟨(R Z1251 u72 72),(R Z4297 u84 84),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1965,(R Z5387 u84 84),Z1965,Z1965⟩,⟨(R u113 Z2615 113),Z6640,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z270,Z3574,(R Z7506 u24 24),Z270⟩,⟨Z1409,(R (R Z4788 u72 72) u84 84),Z1409,Z1409⟩,⟨(R u109 Z2121 109),Z5674,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2777,(R Z6820 u24 24),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z569 12),Z3760,(R (R Z7629 u64 64) u128 128),(R u12 Z569 12)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R (R Z5078 u14 14) u78 78) u84 84),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u12 Z2262 12),Z5976,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u113 Z2927 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4020 u72 72) u103 103),(R (R (R Z7726 u28 28) u64 64) u128 128),(R u93 Z1070 93)⟩,⟨Z1832,(R (R Z5148 u14 14) u78 78),Z1832,Z1832⟩,⟨Z2466,Z6272,Z2466,Z2466⟩,⟨Z3050,Z7091,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3370,Z7310,(R u1 Z101 1)⟩,⟨(R Z1328 u28 28),Z4555,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z1989,Z5430,Z1989,Z1989⟩,⟨Z2659,(R (R Z6700 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R Z321 u15 15),Z3620,Z7528,(R Z321 u15 15)⟩,⟨(R u29 Z1471 29),(R Z4816 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2189,Z5719,Z2189,Z2189⟩,⟨Z2797,(R Z6837 u28 28),Z2797,Z2797⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z3813,(R (R (R Z7651 u24 24) u64 64) u128 128),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5096 u14 14) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2303 45),(R (R Z6025 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u42 Z2965 42),Z6956,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z1132,(R (R Z4139 u14 14) u78 78),Z7750,Z1132⟩,⟨Z1851,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2512 113),Z6424,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3087,(R (R Z7136 u64 64) u128 128),Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3175,Z7211,(R u65 Z19 65)⟩,⟨(R Z1173 u24 24),(R (R Z4167 u14 14) u78 78),Z7799,(R Z1173 u24 24)⟩,⟨Z1871,(R Z5317 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2550 113),(R Z6516 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u12 Z156 12),Z3488,(R Z7348 u28 28),(R u12 Z156 12)⟩,⟨Z1356,(R Z4648 u103 103),Z1356,Z1356⟩,⟨Z2044,Z5572,Z2044,Z2044⟩,⟨Z2731,(R Z6753 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),Z3680,(R (R Z7560 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u29 Z1502 29),(R (R Z4851 u72 72) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2225,(R Z5791 u103 103),Z2225,Z2225⟩,⟨(R Z2839 u103 103),(R (R Z6862 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z932 u84 84),Z3873,(R (R (R Z7681 u24 24) u64 64) u128 128),(R Z932 u84 84)⟩,⟨Z1770,(R (R Z5117 u14 14) u78 78),Z1770,Z1770⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6120,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3006,(R (R Z7000 u64 64) u128 128),Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3233 u64 64),(R Z7243 u28 28),(R u1 Z36 1)⟩,⟨Z1195,(R (R Z4187 u14 14) u78 78),Z7834,Z1195⟩,⟨Z1946,(R Z5368 u84 84),Z1946,Z1946⟩,⟨(R u49 Z2587 49),Z6573,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3533,(R (R Z7396 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1393,(R (R (R Z4758 u14 14) u72 72) u78 78),Z1393,Z1393⟩,⟨Z2073,(R Z5628 u103 103),Z2073,Z2073⟩,⟨Z2762,(R Z6795 u28 28),Z2762,Z2762⟩⟩,⟨⟨Z512,Z3719,(R Z7583 u28 28),Z512⟩,⟨(R u29 Z1564 29),(R (R Z4882 u72 72) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2248,Z5859,Z2248,Z2248⟩,⟨Z2879,(R (R Z6900 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z988,(R (R (R Z3978 u14 14) u72 72) u78 78),(R (R (R Z7704 u28 28) u64 64) u128 128),Z988⟩,⟨Z1820,(R (R Z5135 u14 14) u78 78),Z1820,Z1820⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6207,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3035,Z7039,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3328,(R (R Z7271 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),(R Z4312 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,(R (R Z5393 u84 84) u103 103),Z1969,Z1969⟩,⟨Z2628,(R (R Z6651 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3579,(R Z7515 u28 28),(R (R Z294 u72 72) u78 78)⟩,⟨Z1440,(R (R Z4795 u72 72) u84 84),Z1440,Z1440⟩,⟨(R u42 Z2138 42),(R Z5683 u103 103),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2781,(R Z6824 u24 24),Z2781,Z2781⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3764,(R (R Z7636 u24 24) u28 28),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z5083 u14 14) u78 78) u84 84),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2285,Z5989,Z2285,Z2285⟩,⟨(R u113 Z2939 113),Z6925,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4044 u72 72),(R (R (R Z7732 u28 28) u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1836,(R (R Z5153 u14 14) u78 78),Z1836,Z1836⟩,⟨(R u80 Z2476 80),(R (R Z6291 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3055,(R Z7096 u28 28),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3382,Z7315,(R u65 Z115 65)⟩,⟨(R Z1333 u28 28),Z4573,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z1999,Z5476,Z1999,Z1999⟩,⟨Z2666,Z6715,Z2666,Z2666⟩⟩,⟨⟨(R Z325 u15 15),Z3639,Z7533,(R Z325 u15 15)⟩,⟨(R u29 Z1475 29),(R Z4823 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2203,Z5746,Z2203,Z2203⟩,⟨Z2806,Z6841,Z2806,Z2806⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3823,(R Z7655 u24 24),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5100 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2312 45),Z6035,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2983,Z6964,Z2983,Z2983⟩⟩,⟨⟨Z1136,(R (R Z4144 u14 14) u78 78),(R (R Z7762 u64 64) u128 128),Z1136⟩,⟨Z1855,(R (R (R Z5171 u14 14) u78 78) u103 103),Z1855,Z1855⟩,⟨(R u113 Z2516 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3094,(R (R Z7151 u64 64) u128 128),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3181 u64 64),(R (R Z7226 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1179,(R (R Z4172 u14 14) u78 78),(R (R Z7811 u64 64) u128 128),Z1179⟩,⟨(R u109 Z1917 109),(R Z5342 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2554 113),Z6533,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3496,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1360,Z4702,Z1360,Z1360⟩,⟨Z2048,Z5582,Z2048,Z2048⟩,⟨Z2742,Z6757,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z452 65),Z3688,(R (R Z7567 u24 24) u28 28),(R u65 Z452 65)⟩,⟨(R u29 Z1509 29),(R (R Z4860 u72 72) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2232,Z5802,Z2232,Z2232⟩,⟨Z2846,(R (R Z6868 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z941,Z3877,(R (R (R Z7687 u24 24) u64 64) u128 128),Z941⟩,⟨Z1791,(R (R Z5122 u14 14) u78 78),Z1791,Z1791⟩,⟨(R u109 Z2358 109),Z6156,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3012,Z7011,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3255,Z7248,(R u1 Z40 1)⟩,⟨Z1199,(R Z4268 u84 84),(R (R Z7842 u64 64) u128 128),Z1199⟩,⟨Z1953,(R Z5378 u84 84),Z1953,Z1953⟩,⟨(R u49 Z2591 49),(R (R Z6600 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3542,Z7491,(R u65 Z239 65)⟩,⟨Z1400,(R (R (R Z4763 u14 14) u72 72) u78 78),Z1400,Z1400⟩,⟨(R (R Z2081 u72 72) u103 103),Z5644,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2769,(R Z6806 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z522 12),Z3733,Z7606,(R u12 Z522 12)⟩,⟨(R u93 Z1581 93),(R Z4901 u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u12 Z2252 12),Z5870,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z2888 u128 128),(R Z6906 u28 28),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z1005,(R Z4003 u72 72),(R Z7708 u28 28),Z1005⟩,⟨Z1824,(R (R Z5139 u14 14) u78 78),Z1824,Z1824⟩,⟨Z2435,Z6220,Z2435,Z2435⟩,⟨Z3042,(R (R Z7067 u64 64) u128 128),Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z87,Z3337,(R (R Z7277 u64 64) u128 128),Z87⟩,⟨(R u93 Z1286 93),Z4472,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,(R Z5407 u84 84),Z1973,Z1973⟩,⟨Z2647,Z6664,Z2647,Z2647⟩⟩,⟨⟨(R Z298 u78 78),Z3596,(R Z7519 u28 28),(R Z298 u78 78)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4799 u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u42 Z2151 42),Z5697,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2785,(R Z6829 u28 28),Z2785,Z2785⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3773,(R (R Z7640 u24 24) u28 28),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u80 Z1638 80),(R (R (R Z5087 u14 14) u78 78) u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2293 u76 76),Z6000,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u42 Z2949 42),(R Z6947 u24 24),(R u42 Z2949 42),(R u42 Z2949 42)⟩⟩,⟨⟨Z1114,(R (R (R Z4128 u14 14) u78 78) u84 84),Z7737,Z1114⟩,⟨Z1843,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1843,Z1843⟩,⟨(R u49 Z2491 49),Z6368,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7107 u24 24) u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3392,(R (R Z7319 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1341,Z4584,Z1341,Z1341⟩,⟨Z2031,(R Z5524 u103 103),Z2031,Z2031⟩,⟨(R Z2676 u84 84),Z6729,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z354,Z3645,Z7537,Z354⟩,⟨(R u93 Z1485 93),(R Z4828 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2210,(R Z5762 u103 103),Z2210,Z2210⟩,⟨Z2815,(R (R Z6847 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3830,(R Z7661 u24 24),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u42 Z1729 42),(R (R Z5104 u14 14) u78 78),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u109 Z2316 109),(R Z6056 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2993 u106 106),(R Z6974 u24 24),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z1142,(R (R Z4149 u14 14) u78 78),Z7771,Z1142⟩,⟨Z1859,(R (R Z5181 u14 14) u78 78),Z1859,Z1859⟩,⟨Z2522,(R Z6464 u24 24),Z2522,Z2522⟩,⟨(R Z3101 u128 128),(R (R Z7162 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3205 u128 128),(R Z7230 u24 24),(R u65 Z27 65)⟩,⟨Z1183,(R (R Z4176 u14 14) u78 78),Z7818,Z1183⟩,⟨Z1930,(R Z5350 u84 84),Z1930,Z1930⟩,⟨(R u113 Z2558 113),Z6548,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3503,Z7370,(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1382 u28 28),Z4727,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2052,Z5603,Z2052,Z2052⟩,⟨Z2748,(R (R Z6763 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u42 Z469 42),Z3694,(R Z7571 u24 24),(R u42 Z469 42)⟩,⟨(R u93 Z1531 93),(R (R Z4868 u72 72) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2238,(R Z5823 u103 103),Z2238,Z2238⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6877 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z962,Z3881,(R Z7692 u28 28),Z962⟩,⟨Z1811,(R (R Z5126 u14 14) u78 78),Z1811,Z1811⟩,⟨(R u45 Z2383 45),Z6172,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3026,Z7017,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3261 u128 128),(R (R Z7256 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1236,(R Z4277 u84 84),Z1236,Z1236⟩,⟨Z1960,(R (R Z5382 u84 84) u103 103),Z1960,Z1960⟩,⟨(R u113 Z2605 113),(R (R Z6627 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z251,Z3566,Z7496,Z251⟩,⟨Z1404,(R (R (R Z4767 u14 14) u72 72) u78 78),Z1404,Z1404⟩,⟨(R u45 (R u42 Z2089 42) 45),(R Z5655 u103 103),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨Z2773,Z6813,Z2773,Z2773⟩⟩,⟨⟨(R u79 Z556 79),Z3741,Z7613,(R u79 Z556 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R (R Z5074 u14 14) u78 78) u84 84),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u42 (R u12 Z2258 12) 42),Z5956,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨(R Z2892 u128 128),Z6911,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4015 u72 72),(R (R (R Z7717 u28 28) u64 64) u128 128),(R u29 Z1044 29)⟩,⟨Z1828,(R (R Z5144 u14 14) u78 78),Z1828,Z1828⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6232 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3046,Z7085,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,(R (R Z7289 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u93 Z1299 93),Z4503,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1978,(R Z5413 u84 84),Z1978,Z1978⟩,⟨Z2651,Z6680,Z2651,Z2651⟩⟩,⟨⟨Z304,Z3616,Z7524,Z304⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z4810 u72 72),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u42 Z2158 42),Z5702,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z2790,(R Z6833 u28 28),Z2790,Z2790⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z3795,(R Z7644 u24 24),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u80 Z1649 80),(R (R Z5091 u14 14) u78 78),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2299 45),Z6012,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u42 Z2958 42),Z6952,(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨Z1124,(R (R Z4134 u14 14) u78 78),Z7743,Z1124⟩,⟨Z1847,(R (R Z5162 u14 14) u78 78),Z1847,Z1847⟩,⟨(R u113 Z2508 113),(R Z6405 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3080,(R Z7119 u28 28),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3399,(R Z7334 u24 24),(R u65 Z129 65)⟩,⟨Z1345,Z4616,Z1345,Z1345⟩,⟨Z2035,Z5537,Z2035,Z2035⟩,⟨(R Z2680 u84 84),Z6735,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3652,Z7547,(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1490 93),(R Z4837 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2214,Z5774,Z2214,Z2214⟩,⟨Z2822,Z6851,Z2822,Z2822⟩⟩,⟨⟨Z906,Z3857,(R Z7667 u24 24),Z906⟩,⟨Z1751,(R (R Z5109 u14 14) u78 78),Z1751,Z1751⟩,⟨(R u109 Z2322 109),Z6072,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z2997 u106 106),(R Z6982 u28 28),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z1146,(R (R Z4154 u14 14) u78 78),Z7780,Z1146⟩,⟨Z1863,(R (R Z5185 u14 14) u78 78),Z1863,Z1863⟩,⟨(R u49 Z2526 49),(R Z6480 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3105,(R (R Z7187 u64 64) u128 128),Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 (R u93 Z3150 93) 109),Z7208,(R u1 Z8 1)⟩,⟨(R Z1170 u24 24),(R (R (R Z4160 u14 14) u78 78) u103 103),(R (R Z7796 u64 64) u128 128),(R Z1170 u24 24)⟩,⟨Z1868,(R (R Z5190 u14 14) u78 78),Z1868,Z1868⟩,⟨(R u49 Z2531 49),(R Z6500 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u12 Z149 12),Z3436,(R Z7343 u28 28),(R u12 Z149 12)⟩,⟨Z1353,(R Z4640 u103 103),Z1353,Z1353⟩,⟨Z2040,(R Z5562 u103 103),Z2040,Z2040⟩,⟨(R u113 Z2719 113),Z6746,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3675,Z7553,(R u1 Z408 1)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4845 u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2222,Z5785,Z2222,Z2222⟩,⟨(R Z2836 u103 103),Z6858,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z928,Z3864,(R (R (R Z7677 u24 24) u64 64) u128 128),Z928⟩,⟨(R Z1762 u106 106),(R (R Z5114 u14 14) u78 78),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6096,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3003,(R (R (R Z6991 u28 28) u64 64) u128 128),Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3211,(R Z7239 u28 28),(R u65 Z32 65)⟩,⟨Z1191,(R (R Z4183 u14 14) u78 78),(R (R Z7829 u64 64) u128 128),Z1191⟩,⟨Z1940,(R Z5357 u84 84),Z1940,Z1940⟩,⟨(R u49 Z2578 49),(R (R Z6565 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3527,(R (R Z7387 u64 64) u128 128),(R u1 Z207 1)⟩,⟨Z1390,(R (R (R Z4755 u14 14) u72 72) u78 78),Z1390,Z1390⟩,⟨Z2067,Z5616,Z2067,Z2067⟩,⟨Z2754,Z6777,Z2754,Z2754⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3713,(R Z7579 u28 28),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1554 29),(R (R Z4879 u72 72) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u42 Z2243 42),Z5854,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z2873,(R Z6889 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R Z984 u84 84),Z3886,(R Z7700 u28 28),(R Z984 u84 84)⟩,⟨(R Z1817 u103 103),(R (R Z5132 u14 14) u78 78),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 Z2396 45),Z6196,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3032,(R (R Z7026 u64 64) u128 128),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3320,Z7266,(R u65 Z65 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4300 u84 84),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1966,(R Z5388 u84 84),Z1966,Z1966⟩,⟨(R u113 Z2616 113),Z6644,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3575,(R (R (R Z7511 u24 24) u64 64) u128 128),(R Z272 u14 14)⟩,⟨Z1410,(R (R Z4789 u72 72) u84 84),Z1410,Z1410⟩,⟨(R u109 Z2122 109),Z5676,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2778,(R Z6821 u24 24),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z574 12),Z3761,(R (R Z7633 u24 24) u28 28),(R u12 Z574 12)⟩,⟨Z1606,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1606,Z1606⟩,⟨Z2273,Z5980,Z2273,Z2273⟩,⟨(R u113 Z2928 113),Z6918,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4027 u72 72),(R Z7728 u28 28),(R u93 Z1076 93)⟩,⟨Z1833,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1833,Z1833⟩,⟨(R u80 Z2468 80),Z6276,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3051,Z7092,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3372,Z7311,(R u1 Z102 1)⟩,⟨(R Z1329 u28 28),Z4556,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z1990,Z5438,Z1990,Z1990⟩,⟨Z2660,Z6704,Z2660,Z2660⟩⟩,⟨⟨(R Z322 u15 15),Z3632,Z7529,(R Z322 u15 15)⟩,⟨(R u29 Z1472 29),(R Z4817 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2197,Z5721,Z2197,Z2197⟩,⟨Z2801,(R (R (R Z6838 u28 28) u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z3818,(R Z7652 u24 24),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5097 u14 14) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2305 45),(R (R Z6028 u64 64) u128 128),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2973,Z6957,Z2973,Z2973⟩⟩,⟨⟨Z1133,(R (R Z4140 u14 14) u78 78),(R (R Z7753 u64 64) u128 128),Z1133⟩,⟨Z1852,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1852,Z1852⟩,⟨(R u113 Z2513 113),Z6428,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3088,(R (R Z7144 u64 64) u128 128),Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3176,(R (R Z7214 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1175,(R (R Z4168 u14 14) u78 78),(R (R Z7802 u64 64) u128 128),Z1175⟩,⟨(R u45 Z1873 45),(R Z5330 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2551 113),(R Z6520 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u12 Z158 12),Z3489,(R Z7349 u28 28),(R u12 Z158 12)⟩,⟨Z1357,Z4680,Z1357,Z1357⟩,⟨Z2045,Z5578,Z2045,Z2045⟩,⟨Z2734,Z6754,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z441 65),Z3682,Z7562,(R u65 Z441 65)⟩,⟨(R u29 Z1504 29),(R Z4853 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2229,(R Z5792 u103 103),Z2229,Z2229⟩,⟨Z2840,Z6863,Z2840,Z2840⟩⟩,⟨⟨(R Z933 u84 84),Z3874,(R Z7683 u24 24),(R Z933 u84 84)⟩,⟨Z1787,(R (R Z5118 u14 14) u78 78),Z1787,Z1787⟩,⟨(R u45 (R u42 Z2335 42) 45),Z6132,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3007,Z7002,Z3007,Z3007⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3234 u64 64),(R Z7244 u28 28),(R u1 Z37 1)⟩,⟨Z1196,(R (R Z4188 u14 14) u78 78),(R (R Z7836 u64 64) u128 128),Z1196⟩,⟨Z1948,(R Z5373 u84 84),Z1948,Z1948⟩,⟨(R u49 Z2588 49),Z6592,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3536,(R (R Z7397 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1394,(R (R (R Z4759 u14 14) u72 72) u78 78),Z1394,Z1394⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5630 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2763,Z6799,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z515 12),Z3721,(R Z7584 u28 28),(R u12 Z515 12)⟩,⟨(R u29 Z1566 29),(R Z4898 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u12 Z2249 12),Z5866,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2882,Z6903,Z2882,Z2882⟩⟩,⟨⟨Z992,(R (R (R Z3979 u14 14) u72 72) u78 78),(R Z7705 u28 28),Z992⟩,⟨Z1821,(R (R Z5136 u14 14) u78 78),Z1821,Z1821⟩,⟨(R u109 Z2420 109),Z6208,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3037,(R Z7042 u28 28),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3331,Z7272,(R u65 Z69 65)⟩,⟨(R u29 Z1260 29),Z4332,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1970,(R (R Z5394 u84 84) u103 103),Z1970,Z1970⟩,⟨Z2633,(R (R Z6652 u64 64) u128 128),Z2633,Z2633⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3589,(R Z7516 u28 28),(R (R Z295 u72 72) u78 78)⟩,⟨Z1443,(R (R Z4796 u72 72) u84 84),Z1443,Z1443⟩,⟨(R u42 Z2144 42),Z5693,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2782,(R Z6825 u24 24),Z2782,Z2782⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3765,(R (R Z7637 u24 24) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5084 u14 14) u78 78) u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5992,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2942,Z6926,Z2942,Z2942⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4047 u72 72),Z7733,(R u93 Z1088 93)⟩,⟨Z1837,(R (R Z5154 u14 14) u78 78),Z1837,Z1837⟩,⟨(R u80 Z2479 80),(R (R Z6292 u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3060,Z7099,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3384,Z7316,(R u65 Z116 65)⟩,⟨Z1335,Z4576,Z1335,Z1335⟩,⟨Z2001,(R Z5483 u103 103),Z2001,Z2001⟩,⟨Z2668,(R Z6719 u24 24),Z2668,Z2668⟩⟩,⟨⟨(R u79 Z340 79),Z3641,Z7534,(R u79 Z340 79)⟩,⟨(R u29 Z1477 29),(R Z4824 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2204,Z5750,Z2204,Z2204⟩,⟨Z2807,Z6842,Z2807,Z2807⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3826,(R Z7658 u24 24),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5101 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2313 109),Z6036,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2985,Z6966,Z2985,Z2985⟩⟩,⟨⟨Z1137,(R (R Z4146 u14 14) u78 78),(R (R Z7765 u64 64) u128 128),Z1137⟩,⟨Z1856,(R (R Z5178 u14 14) u78 78),Z1856,Z1856⟩,⟨(R u113 Z2518 113),(R (R Z6452 u24 24) u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3098,Z7153,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3182 u64 64),(R (R Z7227 u24 24) u28 28),(R u65 Z24 65)⟩,⟨Z1180,(R (R Z4173 u14 14) u78 78),(R (R Z7814 u64 64) u128 128),Z1180⟩,⟨(R Z1920 u103 103),(R (R Z5344 u84 84) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2555 113),Z6536,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z164,Z3498,Z7356,Z164⟩,⟨Z1375,Z4709,Z1375,Z1375⟩,⟨Z2049,Z5584,Z2049,Z2049⟩,⟨Z2743,Z6758,Z2743,Z2743⟩⟩,⟨⟨(R Z455 u77 77),Z3689,(R Z7568 u24 24),(R Z455 u77 77)⟩,⟨(R u93 Z1527 93),(R Z4864 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2235,Z5803,Z2235,Z2235⟩,⟨Z2852,Z6869,Z2852,Z2852⟩⟩,⟨⟨Z957,Z3878,(R Z7688 u28 28),Z957⟩,⟨Z1799,(R (R Z5123 u14 14) u78 78),Z1799,Z1799⟩,⟨(R u109 Z2363 109),Z6160,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3016,Z7014,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3258 u128 128),Z7249,(R u1 Z41 1)⟩,⟨Z1200,(R Z4274 u84 84),(R (R Z7845 u64 64) u128 128),Z1200⟩,⟨Z1954,(R Z5379 u84 84),Z1954,Z1954⟩,⟨(R u113 Z2602 113),Z6608,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3543,Z7492,(R Z244 u77 77)⟩,⟨Z1401,(R (R (R Z4764 u14 14) u72 72) u78 78),Z1401,Z1401⟩,⟨(R Z2082 u72 72),Z5645,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2770,(R Z6807 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u79 Z550 79),Z3735,Z7608,(R u79 Z550 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z4902 u72 72),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u42 Z2254 42),Z5886,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z2889,Z6907,Z2889,Z2889⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z4008 u72 72),(R Z7710 u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1825,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1825,Z1825⟩,⟨Z2446,Z6224,Z2446,Z2446⟩,⟨Z3043,Z7082,Z3043,Z3043⟩⟩⟩,⟨⟨⟨Z88,Z3339,Z7278,Z88⟩,⟨(R u93 Z1287 93),Z4475,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,(R Z5409 u84 84),Z1974,Z1974⟩,⟨Z2648,Z6668,Z2648,Z2648⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3613,(R Z7520 u28 28),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1462 u76 76),(R Z4804 u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u42 Z2152 42),Z5699,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z2786,(R Z6830 u28 28),Z2786,Z2786⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3774,(R (R Z7641 u24 24) u28 28),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u80 Z1640 80),(R (R Z5088 u14 14) u78 78),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6001,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u42 Z2952 42),(R Z6948 u28 28),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z4130 u14 14) u78 78),(R (R Z7740 u64 64) u128 128),(R Z1117 u24 24)⟩,⟨Z1844,(R (R Z5159 u14 14) u78 78),Z1844,Z1844⟩,⟨(R u49 Z2505 49),Z6380,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3076 u28 28),(R Z7110 u24 24),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3393,(R Z7320 u24 24),(R u65 Z126 65)⟩,⟨Z1342,Z4588,Z1342,Z1342⟩,⟨Z2032,Z5526,Z2032,Z2032⟩,⟨(R Z2677 u84 84),(R (R Z6730 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z357,Z3647,(R (R Z7538 u64 64) u128 128),Z357⟩,⟨(R u93 Z1486 93),(R (R Z4830 u72 72) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2211,(R Z5763 u103 103),Z2211,Z2211⟩,⟨Z2817,Z6848,Z2817,Z2817⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3850,(R Z7662 u24 24),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u42 Z1730 42),(R (R Z5105 u14 14) u78 78),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u109 Z2318 109),(R Z6060 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2994,(R Z6975 u24 24),Z2994,Z2994⟩⟩,⟨⟨Z1143,(R (R Z4150 u14 14) u78 78),(R (R Z7775 u64 64) u128 128),Z1143⟩,⟨Z1860,(R (R Z5182 u14 14) u78 78),Z1860,Z1860⟩,⟨(R u49 Z2523 49),(R Z6468 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3102,Z7174,Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3206 u128 128),(R Z7231 u24 24),(R u65 Z28 65)⟩,⟨Z1184,(R (R Z4178 u14 14) u78 78),(R (R Z7822 u64 64) u128 128),Z1184⟩,⟨Z1931,(R Z5351 u84 84),Z1931,Z1931⟩,⟨Z2574,Z6552,Z2574,Z2574⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3505,(R (R Z7376 u64 64) u128 128),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1383 u28 28),Z4732,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2053,Z5605,Z2053,Z2053⟩,⟨Z2749,(R Z6767 u24 24),Z2749,Z2749⟩⟩,⟨⟨(R u12 Z473 12),Z3696,(R Z7572 u24 24),(R u12 Z473 12)⟩,⟨(R u93 Z1533 93),(R Z4872 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2239,(R Z5824 u103 103),Z2239,Z2239⟩,⟨Z2867,(R (R Z6880 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z979,Z3882,(R Z7695 u28 28),Z979⟩,⟨(R Z1812 u103 103),(R (R Z5127 u14 14) u78 78),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u45 Z2384 45),Z6180,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3028,Z7020,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3263,Z7257,(R u1 Z45 1)⟩,⟨Z1242,(R Z4280 u84 84),Z1242,Z1242⟩,⟨Z1962,(R Z5384 u84 84),Z1962,Z1962⟩,⟨(R u113 Z2612 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z260,Z3569,(R (R Z7500 u64 64) u128 128),Z260⟩,⟨Z1406,(R (R Z4785 u72 72) u84 84),Z1406,Z1406⟩,⟨(R u45 (R u42 Z2090 42) 45),Z5666,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨Z2774,(R (R Z6817 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z557 79),Z3756,(R (R Z7617 u64 64) u128 128),(R u79 Z557 79)⟩,⟨(R u93 Z1592 93),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2259,Z5960,Z2259,Z2259⟩,⟨(R u49 Z2895 49),Z6912,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4016 u72 72),(R Z7718 u28 28),(R u29 Z1050 29)⟩,⟨Z1829,(R (R Z5145 u14 14) u78 78),Z1829,Z1829⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6252 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3047,Z7086,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,(R (R Z7291 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1304,Z4520,Z1304,Z1304⟩,⟨Z1983,(R Z5414 u84 84),Z1983,Z1983⟩,⟨Z2652,(R (R Z6688 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨Z307,Z3617,Z7525,Z307⟩,⟨(R u29 Z1468 29),(R Z4811 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u42 Z2159 42),Z5704,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2792,(R Z6834 u28 28),Z2792,Z2792⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z3799,(R Z7645 u24 24),(R u80 (R u79 Z758 79) 80)⟩,⟨(R Z1654 u128 128),(R (R Z5092 u14 14) u78 78),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2300 45),Z6016,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2959,Z6953,Z2959,Z2959⟩⟩,⟨⟨Z1125,(R (R Z4135 u14 14) u78 78),(R (R Z7747 u64 64) u128 128),Z1125⟩,⟨Z1848,(R (R Z5163 u14 14) u78 78),Z1848,Z1848⟩,⟨(R u113 Z2509 113),(R Z6408 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3081,(R Z7120 u28 28),Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3403,(R Z7335 u24 24),(R u65 Z130 65)⟩,⟨Z1346,Z4620,Z1346,Z1346⟩,⟨Z2036,(R Z5543 u103 103),Z2036,Z2036⟩,⟨(R u49 Z2682 49),(R Z6736 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3653,Z7548,(R Z375 u16 16)⟩,⟨(R u93 Z1492 93),(R Z4838 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2215,Z5775,Z2215,Z2215⟩,⟨Z2828,Z6852,Z2828,Z2828⟩⟩,⟨⟨Z907,Z3858,(R Z7670 u24 24),Z907⟩,⟨Z1754,(R (R Z5110 u14 14) u78 78),Z1754,Z1754⟩,⟨(R u109 Z2323 109),Z6076,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z2998 u106 106),(R Z6984 u28 28),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z1147,(R (R Z4155 u14 14) u78 78),(R (R Z7781 u64 64) u128 128),Z1147⟩,⟨Z1864,(R (R Z5186 u14 14) u78 78),Z1864,Z1864⟩,⟨(R u49 Z2527 49),(R Z6484 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7202,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40013 ok40013)
