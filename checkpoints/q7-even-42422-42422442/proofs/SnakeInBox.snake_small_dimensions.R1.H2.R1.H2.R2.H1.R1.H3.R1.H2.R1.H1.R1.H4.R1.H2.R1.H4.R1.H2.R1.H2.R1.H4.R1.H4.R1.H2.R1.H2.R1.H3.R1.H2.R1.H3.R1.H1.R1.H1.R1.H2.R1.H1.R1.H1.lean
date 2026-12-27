import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s34486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 1153035862943596552) (lf 57349)) (node (lf 6641602578041397330052) (lf 1144050657881211000) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535523139599) (lf 116561655693396) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007157) (lf 138552827412566) (lf 2007157) (lf 2007157))) (node (node (lf 9731907719) (lf 734173611149213724) (lf 7674737337554715590692) (lf 9731907719)) (node (lf 4362461229) (lf 864791193677463606) (lf 4362461229) (lf 4362461229)) (node (lf 189124053745748) (lf 9371909854331165917228) (lf 189124053745748) (lf 189124053745748)) (node (lf 8121147509) (lf 1130537656284774412) (lf 8121147509) (lf 8121147509))) (node (node (lf 783713206245908618) (lf 109964250415148) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 516147) (lf 7895981168451274506268) (lf 516147) (lf 516147)) (node (lf 843877) (lf 13423247412) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 1071941933532561430) (lf 3162371) (lf 3162371))) (node (node (lf 1237141) (lf 112163609403468) (lf 1237141) (lf 1237141)) (node (lf 140750441922748) (lf 9150395795362336374814) (lf 140750441922748) (lf 140750441922748)) (node (lf 197920146923620) (lf 9298122889031309770816) (lf 197920146923620) (lf 197920146923620)) (node (lf 3391797) (lf 138004547862596) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597575) (lf 3187075) (lf 7674584203072756809742) (lf 1597575)) (node (lf 127554691563656) (lf 109961767157790) (lf 127554691563656) (lf 127554691563656)) (node (lf 123709085556881) (lf 14228455508) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104933028021) (lf 698140414741495816) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 2885804043) (lf 1116999920441557020) (lf 9076861023945032040484) (lf 2885804043)) (node (lf 1482805) (lf 1135012668878323776) (lf 1482805) (lf 1482805)) (node (lf 1728667) (lf 900825490267832366) (lf 1728667) (lf 1728667)) (node (lf 136905708437736) (lf 1044920335231418382) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3422740499) (lf 918829992434565166) (lf 3422740499) (lf 3422740499)) (node (lf 2056363) (lf 9150449837458353291292) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 7822284278442500816950) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 1130533259848810532) (lf 3227913) (lf 3227913))) (node (node (lf 10537312397) (lf 112161125417036) (lf 10537312397) (lf 10537312397)) (node (lf 12027736546106338197510) (lf 7896161313535881281566) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960523) (lf 117661166649422) (lf 7449960523) (lf 7449960523)) (node (lf 3522881) (lf 1130533262130511942) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 11275624592) (lf 936830091722784788) (lf 9463472261)) (node (lf 3020201997) (lf 136350717313144) (lf 3020201997) (lf 3020201997)) (node (lf 7852433491) (lf 95669054717996) (lf 7852433491) (lf 7852433491)) (node (lf 69827109511223) (lf 1071941932593037320) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 112709673787531) (lf 13087522846) (lf 140751447654468) (lf 112709673787531)) (node (lf 134702859460773) (lf 117657408553038) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832804045) (lf 112161863598126) (lf 14832804045) (lf 14832804045)) (node (lf 9445872513900345000124) (lf 137998641856532) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 117110136283283) (lf 109964250480692) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980123837) (lf 138548935098396) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 123157516910646) (lf 7315693605) (lf 7315693605)) (node (lf 3326231) (lf 138004279394342) (lf 3326231) (lf 3326231))) (node (node (lf 1581215) (lf 963886881576763476) (lf 1581215) (lf 1581215)) (node (lf 114362699792520) (lf 810742502201393196) (lf 114362699792520) (lf 114362699792520)) (node (lf 139104127590605) (lf 1144050658216755320) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359055) (lf 1130538760359821392) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764917767) (lf 116557896908867) (lf 891802890870767652) (lf 4764917767)) (node (lf 3154468879) (lf 918829991159496750) (lf 3154468879) (lf 3154468879)) (node (lf 7986667543) (lf 9150449846254446313516) (lf 7986667543) (lf 7986667543)) (node (lf 136905775440055) (lf 137998104838156) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 7527046286980775231620) (lf 112161461657676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 17046831230) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6375989279) (lf 900819993112264756) (lf 6375989279) (lf 6375989279)) (node (lf 9408965512754617893054) (lf 140754333892628) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10256777031044682629126) (lf 1116992771199623222) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228243487) (lf 9297933719155262193694) (lf 4228243487) (lf 4228243487)) (node (lf 7449927751) (lf 112163071557696) (lf 7449927751) (lf 7449927751)) (node (lf 3260709) (lf 138002668585016) (lf 3260709) (lf 3260709))) (node (node (lf 1400995) (lf 15033172035) (lf 1400995) (lf 1400995)) (node (lf 59928820162629) (lf 1008905283852566580) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773452463) (lf 16643981390) (lf 140203773452463) (lf 140203773452463)) (node (lf 3375457) (lf 1108015258960576620) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548871) (lf 3211631) (lf 6051207673089068548108) (lf 548871)) (node (lf 8412526040113556504708) (lf 783712106733486108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 43435743043599) (lf 138551888248956) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867061) (lf 138553498501216) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731907717) (lf 783715955829489692) (lf 9076689887159191650340) (lf 9731907717)) (node (lf 1466419) (lf 954863186225037366) (lf 1466419) (lf 1466419)) (node (lf 104576584825608356753915930) (lf 139649520484396) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147449) (lf 698140415144149006) (lf 8121147449) (lf 8121147449))) (node (node (lf 9731956877) (lf 107213927071788) (lf 9731956877) (lf 9731956877)) (node (lf 1548467) (lf 7084333436405832597532) (lf 1548467) (lf 1548467)) (node (lf 942183) (lf 12080234548) (lf 942183) (lf 942183)) (node (lf 3227907) (lf 1130538756467507222) (lf 3227907) (lf 3227907))) (node (node (lf 10067542152) (lf 116561655914580) (lf 10067542152) (lf 10067542152)) (node (lf 680003) (lf 8264961087021922041886) (lf 680003) (lf 680003)) (node (lf 136904835899593) (lf 9371954901322555981888) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211577) (lf 138005084799044) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335443) (lf 3416479) (lf 140747018371086) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 10604380190) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159329734800) (lf 1117010366607327318) (lf 123159329734800) (lf 123159329734800)) (node (lf 139104664461525) (lf 85221278416904) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13624254603) (lf 774708756708950046) (lf 140751447654438) (lf 13624254603)) (node (lf 31339638464533) (lf 116561655496788) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510321749) (lf 7896071250339426730030) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 1130534357884059662) (lf 1040507) (lf 1040507))) (node (node (lf 14161436819) (lf 1008901980485435427) (lf 14161436819) (lf 14161436819)) (node (lf 4362575925) (lf 954873082634993692) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 9150449851752004452406) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 1130537657895387172) (lf 3178765) (lf 3178765))) (node (node (lf 8117414155484147122316) (lf 1008918477656555596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007083520135) (lf 9371900839435329765406) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943819) (lf 138551887888462) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 1130537660177088582) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 95668451541038) (lf 738672806019235862) (lf 11074117765)) (node (lf 95119232770189) (lf 810742500590780460) (lf 95119232770189) (lf 95119232770189)) (node (lf 7852433429) (lf 98967589650476) (lf 7852433429) (lf 7852433429)) (node (lf 69826975031351) (lf 1107970729612066824) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 95117487743109) (lf 1144003926154002462) (lf 140753998102596) (lf 95117487743109)) (node (lf 1098981675319574676) (lf 139647641436238) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14832738461) (lf 11677581358) (lf 14832738461) (lf 14832738461)) (node (lf 14093884496544902529118) (lf 1130512368053829652) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12147925125) (lf 12080144436) (lf 12147925125) (lf 12147925125)) (node (lf 12684992669) (lf 783718704742776862) (lf 12684992669) (lf 12684992669)) (node (lf 15906709733) (lf 138550679928886) (lf 15906709733) (lf 15906709733)) (node (lf 3473693) (lf 138004682096678) (lf 3473693) (lf 3473693))) (node (node (lf 1286289) (lf 1117009263874179139) (lf 1286289) (lf 1286289)) (node (lf 127557309112456) (lf 1008900885806055468) (lf 127557309112456) (lf 127557309112456)) (node (lf 1135037413930598604) (lf 9298113888429124780108) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3211601) (lf 1130534363923857512) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355786375) (lf 123156242235488) (lf 90164517339172) (lf 13355786375)) (node (lf 7449468943) (lf 1116988374764159022) (lf 7449468943) (lf 7449468943)) (node (lf 135804653068487) (lf 954873083708735532) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805995245751) (lf 137998105083916) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 43433863667727) (lf 123158389915744) (lf 43433863667727) (lf 43433863667727)) (node (lf 1107989974220161174) (lf 756691609286066204) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 17114587351) (lf 9297978767246163886132) (lf 17114587351) (lf 17114587351)) (node (lf 141304358969569) (lf 137998776074262) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 14429642899) (lf 1144021519950659638) (lf 14429642899) (lf 14429642899)) (node (lf 12953575599) (lf 7822203200455068467230) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 954868679756595264) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 138004682096696) (lf 3211559) (lf 3211559))) (node (node (lf 55528894341157) (lf 16643981347) (lf 55528894341157) (lf 55528894341157)) (node (lf 100344237589254090412032012) (lf 109963377967158) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139654017663150) (lf 9150548947436481200212) (lf 139654017663150) (lf 139654017663150)) (node (lf 3539297) (lf 1108016360619688046) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 140746884153356) (lf 1106053)) (node (lf 10847144912192639614982) (lf 85771571281948) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100948774286038799349235726) (lf 13691584588) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104933028083) (lf 139654889193596) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13490004101) (lf 109964250284060) (lf 8781587017975575740452) (lf 13490004101)) (node (lf 92487031301390908245950482) (lf 1135007171320184886) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2056413) (lf 7084369475098456277038) (lf 2056413) (lf 2056413)) (node (lf 8121032761) (lf 137998239055886) (lf 8121032761) (lf 8121032761))) (node (node (lf 14026940559) (lf 1116987273641295907) (lf 14026940559) (lf 14026940559)) (node (lf 1564851) (lf 9371756723147742019612) (lf 1564851) (lf 1564851)) (node (lf 942147) (lf 123157382692916) (lf 942147) (lf 942147)) (node (lf 3326211) (lf 137999715598372) (lf 3326211) (lf 3326211))) (node (node (lf 1286299) (lf 123158725681248) (lf 1286299) (lf 1286299)) (node (lf 55531042086981) (lf 864777995108745246) (lf 55531042086981) (lf 55531042086981)) (node (lf 1117020816129425608) (lf 9298276011418640646208) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391803) (lf 17181139012) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 738671705299648532) (lf 1409359877)) (node (lf 11745452171) (lf 94569275457580) (lf 11745452171) (lf 11745452171)) (node (lf 14430150867) (lf 1144037461929738336) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040563618513108) (lf 137997836648456) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1155085) (lf 864777994370547742) (lf 17180426296) (lf 1155085)) (node (lf 93089501971846011145191444) (lf 139651399680126) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6241820749) (lf 918844286823923758) (lf 6241820749) (lf 6241820749)) (node (lf 2056427) (lf 140747891392526) (lf 2056427) (lf 2056427))) (node (node (lf 46731190509587) (lf 13087653934) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074925) (lf 9298077833243826683932) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 1117002670965456950) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211535) (lf 16844783654) (lf 3211535) (lf 3211535))) (node (node (lf 10551960982613777399822) (lf 1144026468625399884) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1035937878814244998) (lf 123155906297886) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792478797) (lf 1135023667752697940) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162439) (lf 140754334302278) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006706695) (lf 100065222352950) (lf 8560027923010472411158) (lf 1006706695)) (node (lf 846771849111306380) (lf 94567664304172) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098999269653364884) (lf 100067101294636) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113039213253971785714155574) (lf 698136016963354636) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 95118293049477) (lf 95668786282531) (lf 1153051260938453072) (lf 95118293049477)) (node (lf 1499191) (lf 1135023663994601556) (lf 1499191) (lf 1499191)) (node (lf 6510338135) (lf 8265105211006091182126) (lf 6510338135) (lf 6510338135)) (node (lf 141304358953199) (lf 1130531059751780372) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 117110136348821) (lf 1144013269854871604) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 1144006674933071902) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 963880284305670208) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 138005219033126) (lf 3408159) (lf 3408159))) (node (node (lf 1843345) (lf 14362001443) (lf 1843345) (lf 1843345)) (node (lf 99740291179273090748661770) (lf 109962841096238) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9298226494919463764140) (lf 138552156323916) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3293529) (lf 140753058881640) (lf 3293529) (lf 3293529)))) (node (node (node (lf 891795199122014343) (lf 1597584) (lf 1071946878650089508) (lf 891795199122014343)) (node (lf 131403384971407) (lf 864790094165835828) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108007568553951382) (lf 112161729380396) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805189939383) (lf 1130517865075179532) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 96216999387275) (lf 136350717468792) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737953558581) (lf 9371657643955939688476) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843297) (lf 7822284277342989189172) (lf 1843297) (lf 1843297)) (node (lf 141304224751809) (lf 891797948437413910) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 12282159239) (lf 963875879145463872) (lf 12282159239) (lf 12282159239)) (node (lf 12819292319) (lf 9371729702649489375262) (lf 12819292319) (lf 12819292319)) (node (lf 16577847527) (lf 1144019866924728384) (lf 16577847527) (lf 16577847527)) (node (lf 3326247) (lf 17181925432) (lf 3326247) (lf 3326247))) (node (node (lf 99517413531813) (lf 16912769148) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306155323533) (lf 12215189558) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986913395) (lf 136353669906516) (lf 7986913395) (lf 7986913395)) (node (lf 3309923) (lf 1130538762775740532) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597573) (lf 3277175) (lf 738668406764765198) (lf 1597573)) (node (lf 15570641060) (lf 1144000076923781148) (lf 15570641060) (lf 15570641060)) (node (lf 53331750412365) (lf 1376334) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664576181) (lf 698136016694919176) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 110512261177481) (lf 1008913529384468508) (lf 8781695104366632828964) (lf 110512261177481)) (node (lf 12282388627) (lf 105562780581952) (lf 12282388627) (lf 12282388627)) (node (lf 2056415) (lf 8264961095818015064110) (lf 2056415) (lf 2056415)) (node (lf 141303956283625) (lf 137998239301646) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14026940553) (lf 109962840096803) (lf 14026940553) (lf 14026940553)) (node (lf 1466539) (lf 864776895597117468) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 138550545711156) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 936838890701586468) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 136352865214584) (lf 1286173) (lf 1286173)) (node (lf 11953940561512599404548) (lf 112160789856286) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117020815994978472) (lf 963882483865796684) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3350935) (lf 1130517868967493702) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 7674584206371291693076) (lf 2483134469)) (node (lf 3020251173) (lf 112161461502028) (lf 3020251173) (lf 3020251173)) (node (lf 14430134419) (lf 1144050656069271672) (lf 14430134419) (lf 14430134419)) (node (lf 9298262528114529304756) (lf 1044920334828765192) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 42334217805837) (lf 954870333990141982) (lf 140753326932024) (lf 42334217805837)) (node (lf 99517816152213) (lf 1117004867438575692) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241755165) (lf 13423198254) (lf 6241755165) (lf 6241755165)) (node (lf 141304224719085) (lf 738675560972320788) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182981059645083369476) (lf 1144021519413788718) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107757) (lf 117658213859356) (lf 8389107757) (lf 8389107757)) (node (lf 7047258181) (lf 12214452278) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 138001997414438) (lf 3277077) (lf 3277077))) (node (node (lf 105014031999119) (lf 136352529055822) (lf 105014031999119) (lf 105014031999119)) (node (lf 114912455614601) (lf 139648580960286) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429720636300764741676) (lf 15034024032) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3293511) (lf 1130533262801600592) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543626759) (lf 13423370384) (lf 1153035863883120662) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 1135001673762045996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 864785691690139692) (lf 1761367) (lf 1761367)) (node (lf 140204444672231) (lf 698140415009931276) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 6346382602072256233604) (lf 100066833752118) (lf 9076897092324469669996) (lf 6346382602072256233604)) (node (lf 65424767508503) (lf 15033565280) (lf 65424767508503) (lf 65424767508503)) (node (lf 6376054863) (lf 136351119769646) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099734106334) (lf 1130534358286712852) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 30238650327059) (lf 963870381587324982) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523358271) (lf 774706002561171486) (lf 8523358271) (lf 8523358271)) (node (lf 7986815079) (lf 1144024269400817728) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 16844881976) (lf 3522847) (lf 3522847))) (node (node (lf 319523) (lf 1135024766928781398) (lf 319523) (lf 319523)) (node (lf 1053954476615417994) (lf 11678318638) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826438094895) (lf 1144031961552699470) (lf 69826438094895) (lf 69826438094895)) (node (lf 3473755) (lf 1099008061853302892) (lf 3473755) (lf 3473755)))) (node (node (node (lf 145136138895364) (lf 138549405024380) (lf 891802890871013412) (lf 145136138895364)) (node (lf 130853629149326) (lf 12080775220) (lf 130853629149326) (lf 130853629149326)) (node (lf 6510272597) (lf 9150539918246993887276) (lf 6510272597) (lf 6510272597)) (node (lf 9150697582724241866934) (lf 1130533258238197772) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 96217938911367) (lf 139651064332414) (lf 96217938911367) (lf 96217938911367)) (node (lf 1405189058262908980) (lf 11275567132) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 15101305041) (lf 9150449850652492824628) (lf 15101305041) (lf 15101305041)) (node (lf 9482770506747171569856) (lf 1044920335768289302) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 118209782145171) (lf 1116998268757762112) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325151) (lf 7822230222052832739358) (lf 17114325151) (lf 17114325151)) (node (lf 1621361843598311524) (lf 9298113881832055013440) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3211569) (lf 138002668585028) (lf 3211569) (lf 3211569))) (node (node (lf 125906229469349) (lf 17046683715) (lf 125906229469349) (lf 125906229469349)) (node (lf 8707854109071898132620) (lf 109964049055808) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880275) (lf 9372081013107238862932) (lf 16577880275) (lf 16577880275)) (node (lf 3228009) (lf 140754334695542) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 286725) (lf 3244397) (lf 1153049057083326472) (lf 286725)) (node (lf 8412526040113757855906) (lf 1144052852273938467) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 61028331806791) (lf 117661167321174) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727329415253) (lf 139652339056726) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 110510650499207) (lf 878288799225069596) (lf 8560181053094384680996) (lf 110510650499207)) (node (lf 167130062766124) (lf 109963377770550) (lf 167130062766124) (lf 167130062766124)) (node (lf 189124053827670) (lf 123156845821996) (lf 189124053827670) (lf 189124053827670)) (node (lf 66528440393785) (lf 1107970729880502284) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 783713206245908614) (lf 918828892922937388) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1007679) (lf 94568469331996) (lf 1007679) (lf 1007679)) (node (lf 876645) (lf 1117002670831239220) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 1130534358420930582) (lf 3187075) (lf 3187075))) (node (node (lf 10134659209) (lf 13423370318) (lf 10134659209) (lf 10134659209)) (node (lf 565315) (lf 9297969747952281223198) (lf 565315) (lf 565315)) (node (lf 136904835915977) (lf 9371909865326282195008) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424565) (lf 130852286480452) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3219847) (lf 8560027918612425900046) (lf 1204363)) (node (lf 3154485291) (lf 918821195066474526) (lf 3154485291) (lf 3154485291)) (node (lf 123159329734856) (lf 1135023665605214292) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905641205973) (lf 738675560167014408) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5033287691) (lf 1135014318951071772) (lf 9076870031144286797860) (lf 5033287691)) (node (lf 31339638579221) (lf 1144019868133081152) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056395) (lf 7527136368864564609070) (lf 2056395) (lf 2056395)) (node (lf 140754200477928) (lf 1130531059349127182) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10134659219) (lf 918841538044854318) (lf 10134659219) (lf 10134659219)) (node (lf 2056347) (lf 9298023790048298139676) (lf 2056347) (lf 2056347)) (node (lf 1892547) (lf 7896071254737473241142) (lf 1892547) (lf 1892547)) (node (lf 3260681) (lf 1071946881670430756) (lf 3260681) (lf 3260681))) (node (node (lf 14832345229) (lf 112163272900684) (lf 14832345229) (lf 14832345229)) (node (lf 12027736550504384708614) (lf 116558836432926) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 123158724870222) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 1071965573368102982) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 11275468867) (lf 1153035863748902932) (lf 10000343173)) (node (lf 7315234853) (lf 138549740568700) (lf 7315234853) (lf 7315234853)) (node (lf 5704933397) (lf 7084360466799689891884) (lf 5704933397) (lf 5704933397)) (node (lf 66528440148023) (lf 1130534357481406472) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 95118293049483) (lf 1116999920575774750) (lf 140753058463812) (lf 95118293049483)) (node (lf 134702322458773) (lf 1179726) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353237) (lf 954858784151945262) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513899808129212) (lf 85222083821588) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537312389) (lf 918841538447507508) (lf 10537312389) (lf 10537312389)) (node (lf 12685058221) (lf 139648446742556) (lf 12685058221) (lf 12685058221)) (node (lf 7852564549) (lf 9150593966940080570422) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 129752774836262) (lf 3375389) (lf 3375389))) (node (node (lf 1843359) (lf 14227767331) (lf 1843359) (lf 1843359)) (node (lf 1044949476249747592) (lf 109962706878508) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127590573) (lf 1144052857240010876) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408207) (lf 1062977065811017832) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4765048839) (lf 116561319952468) (lf 936838887815561252) (lf 4765048839)) (node (lf 7449468971) (lf 95667175931950) (lf 7449468971) (lf 7449468971)) (node (lf 47834326425623) (lf 9298023798844391161900) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775308983) (lf 85221546852364) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7527046286980976582788) (lf 112163273637964) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 135801968418967) (lf 1135043455203901560) (lf 135801968418967) (lf 135801968418967)) (node (lf 8523603999) (lf 7896026217641687826484) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002361) (lf 85222217793558) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10256777044238822162438) (lf 1116999922186387510) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523341871) (lf 7084333437505344225310) (lf 8523341871) (lf 8523341871)) (node (lf 7449927719) (lf 9150503900445091135552) (lf 7449927719) (lf 7449927719)) (node (lf 3309861) (lf 138004279394360) (lf 3309861) (lf 3309861))) (node (node (lf 1466531) (lf 15033983072) (lf 1466531) (lf 1466531)) (node (lf 44535388872717) (lf 12080971828) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017663206) (lf 16912449614) (lf 139654017663206) (lf 139654017663206)) (node (lf 3408225) (lf 1130538762238869612) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3260783) (lf 7305649320498383061004) (lf 155659)) (node (lf 10846928735012479320070) (lf 864776900026302492) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 61028197556239) (lf 139651399876734) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528305913909) (lf 139653010145376) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 92918464454789) (lf 878297595318222876) (lf 1153030367264423972) (lf 92918464454789)) (node (lf 3691421747) (lf 963870385479794742) (lf 3691421747) (lf 3691421747)) (node (lf 1827037) (lf 9298276000423524368428) (lf 1827037) (lf 1827037)) (node (lf 8121131113) (lf 1130485979371716622) (lf 8121131113) (lf 8121131113))) (node (node (lf 114908697059469) (lf 11543085091) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548459) (lf 783712102304301084) (lf 1548459) (lf 1548459)) (node (lf 843843) (lf 116560312827956) (lf 843843) (lf 843843)) (node (lf 3260675) (lf 140754333909014) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 117661167280214) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 100066161770526) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 136352327729216) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277113) (lf 135250333057092) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 9076861011850404134926) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 1116979578671136798) (lf 11745468587) (lf 11745468587)) (node (lf 123159329702032) (lf 1144031964371599446) (lf 123159329702032) (lf 123159329702032)) (node (lf 139104664461493) (lf 137997836550152) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11476787339) (lf 878296495940796446) (lf 1108015258624950310) (lf 11476787339)) (node (lf 64325255864357) (lf 1638544) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321741) (lf 105564793733166) (lf 6510321741) (lf 6510321741)) (node (lf 2072827) (lf 1098963530759962638) (lf 2072827) (lf 2072827))) (node (node (lf 7748434236364146507923) (lf 1008901984982138926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 13423050780) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 9371810780636921724982) (lf 1925283) (lf 1925283)) (node (lf 3195149) (lf 140748495478820) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 1008918479804039244) (lf 1302559) (lf 1302559)) (node (lf 127008023044231) (lf 117658348077086) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943787) (lf 963886881912307796) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 1107994370387132486) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074183301) (lf 107214061830190) (lf 738672806824542230) (lf 11074183301)) (node (lf 130303739125925) (lf 864785696119324716) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135043605) (lf 9297969755648862617644) (lf 64327135043605) (lf 64327135043605)) (node (lf 113039213253971786519593046) (lf 1130538755527983112) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 112709673787525) (lf 1144021518340046878) (lf 1153035867104346182) (lf 112709673787525)) (node (lf 1098977826827436180) (lf 963886878154211412) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353181) (lf 8265096203806836424750) (lf 16980353181) (lf 16980353181)) (node (lf 14093884496544902398014) (lf 936833944576983060) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14295408773) (lf 13087703092) (lf 14295408773) (lf 14295408773)) (node (lf 16980091053) (lf 819747501761806366) (lf 16980091053) (lf 16980091053)) (node (lf 16443580645) (lf 918844288031883328) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 134150821412902) (lf 3490077) (lf 3490077))) (node (node (lf 1581213) (lf 1117009268907638868) (lf 1581213) (lf 1581213)) (node (lf 1663051) (lf 11544100908) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598572) (lf 117661435084876) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3244369) (lf 1130537662458789992) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134610055) (lf 123158389719136) (lf 891802890870915108) (lf 10134610055)) (node (lf 61026049810471) (lf 1135002773273673774) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 13423181868) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323415) (lf 891797947766325260) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 9961448981879698046982) (lf 1376291) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135252212596886) (lf 6346391615862070296604) (lf 135252212596886) (lf 135252212596886)) (node (lf 14967038111) (lf 9371765743541136310324) (lf 14967038111) (lf 14967038111)) (node (lf 141304358969537) (lf 85222218039318) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10671546503) (lf 105558351282211) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 7895990176750040891422) (lf 12953575583) (lf 12953575583)) (node (lf 16040927463) (lf 963875879145553984) (lf 16040927463) (lf 16040927463)) (node (lf 3227943) (lf 138005084799032) (lf 3227943) (lf 3227943))) (node (node (lf 10773132750418740527108) (lf 16643981379) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 100344827939109294114947084) (lf 918834390816620598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654017630382) (lf 9371909876321398472788) (lf 139654017630382) (lf 139654017630382)) (node (lf 3162467) (lf 1130538762373087342) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 9076861010750892507148) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 954848892573876252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100949364644900102929465358) (lf 1117004869049188428) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641320661) (lf 129752774959212) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 110512261111941) (lf 918841536836894748) (lf 9002947946860493013028) (lf 110512261111941)) (node (lf 12282405043) (lf 1144014370574942262) (lf 12282405043) (lf 12282405043)) (node (lf 1810587) (lf 900819992709611566) (lf 1810587) (lf 1810587)) (node (lf 141303956300021) (lf 85221681070094) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 9731940489) (lf 819750800632234030) (lf 9731940489) (lf 9731940489)) (node (lf 1564843) (lf 100066027552796) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 9150593965840568942644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 90170355908644) (lf 3350935) (lf 3350935))) (node (node (lf 1302683) (lf 1638435) (lf 1302683) (lf 1302683)) (node (lf 46734412128261) (lf 105563719991326) (lf 46734412128261) (lf 46734412128261)) (node (lf 1117020816129425576) (lf 9372062987713613070400) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440955) (lf 17180876868) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 738671706507608084) (lf 2483101701)) (node (lf 15772016811) (lf 95668787085358) (lf 15772016811) (lf 15772016811)) (node (lf 16309199059) (lf 16644374648) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040563618513076) (lf 891797947497889800) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 24740957888523) (lf 109964250300446) (lf 140750776483896) (lf 24740957888523)) (node (lf 93091568025198314593337380) (lf 112159850348620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389369941) (lf 109962840358958) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 140754333843470) (lf 2072701) (lf 2072701))) (node (node (lf 29139004465157) (lf 1116988376039227438) (lf 29139004465157) (lf 29139004465157)) (node (lf 4094074909) (lf 10469621788) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 1144024268729729078) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 10402431014) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572064459407374) (lf 116561319460942) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8486466154191170060422) (lf 9371954882630858309662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792429645) (lf 14362935382) (lf 68726792429645) (lf 68726792429645)) (node (lf 3211591) (lf 1044949473161969744) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543577607) (lf 107214598701110) (lf 9076536757075279380502) (lf 1543577607)) (node (lf 1062952877763674276) (lf 954857688666898476) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134154714497172) (lf 9297978762848117375020) (lf 134154714497172) (lf 134154714497172)) (node (lf 140204444672243) (lf 1130481581190922252) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 112710479093893) (lf 95668787241006) (lf 1153056758496673872) (lf 112710479093893)) (node (lf 31339772796951) (lf 1144030863249358932) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510338127) (lf 117659421818926) (lf 6510338127) (lf 6510338127)) (node (lf 141304358953151) (lf 1062934734143586324) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 117110136283269) (lf 109963377926198) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592311) (lf 6420241643651337650206) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 13423345728) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 17181138982) (lf 3440927) (lf 3440927))) (node (node (lf 1843393) (lf 14362894422) (lf 1843393) (lf 1843393)) (node (lf 15772262603) (lf 95668786544686) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413527748780) (lf 139651667968076) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3342681) (lf 140754334580840) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1122313) (lf 136350381768824) (lf 1098968476816965668) (lf 1122313)) (node (lf 131404458745999) (lf 109963243552820) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108003719927611542) (lf 9298077842039919706156) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372063017957968363734) (lf 1044920335097200652) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 96216999387271) (lf 138549740724348) (lf 96216999387271) (lf 96216999387271)) (node (lf 66524279136309) (lf 774711505353801756) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585320401457348688) (lf 7896071253637961613364) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956119745) (lf 1130512368188047382) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 14429642887) (lf 12886237248) (lf 14429642887) (lf 14429642887)) (node (lf 17114325175) (lf 6715425577628246376478) (lf 17114325175) (lf 17114325175)) (node (lf 16040911047) (lf 7896161332227578953792) (lf 16040911047) (lf 16040911047)) (node (lf 3195179) (lf 108862053597252) (lf 3195179) (lf 3195179))) (node (node (lf 95119098552453) (lf 16912449603) (lf 95119098552453) (lf 95119098552453)) (node (lf 1062970472298815690) (lf 1116992774421282870) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16577896691) (lf 138552693194836) (lf 16577896691) (lf 16577896691)) (node (lf 3342691) (lf 140753864188020) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138823) (lf 3309943) (lf 738668407972724750) (lf 1138823)) (node (lf 127554691563656) (lf 810734804009386014) (lf 127554691563656) (lf 127554691563656)) (node (lf 184723389923404) (lf 138549740404814) (lf 184723389923404) (lf 184723389923404)) (node (lf 134706483601589) (lf 1130481580922486792) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 13490266249) (lf 10940022812) (lf 9003056033251550101540) (lf 13490266249)) (node (lf 16308953267) (lf 954868683783176256) (lf 16308953267) (lf 16308953267)) (node (lf 1826971) (lf 100067235512366) (lf 1826971) (lf 1826971)) (node (lf 1153058410315284712) (lf 891797947900542990) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 936828446616682632) (lf 109962841055278) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466523) (lf 7822284264148849655836) (lf 1466523) (lf 1466523)) (node (lf 1876163) (lf 139650057355316) (lf 1876163) (lf 1876163)) (node (lf 3383707) (lf 1044925283906158628) (lf 3383707) (lf 3383707))) (node (node (lf 10478164980977407000588) (lf 138551888470140) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940565910645915652) (lf 9150503881753393463326) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449976939) (lf 13691846732) (lf 7449976939) (lf 7449976939)) (node (lf 3375425) (lf 1044943975603830854) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 8560027921910960783380) (lf 4630618117)) (node (lf 3020251149) (lf 116559508013140) (lf 3020251149) (lf 3020251149)) (node (lf 16309182611) (lf 1144052855092527228) (lf 16309182611) (lf 16309182611)) (node (lf 9298276040562678857908) (lf 1130531058946473992) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 9887797121270128132100) (lf 963877533244899358) (lf 140753863868472) (lf 9887797121270128132100)) (node (lf 134702322573477) (lf 1135019265948090444) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369885) (lf 1135017068938100782) (lf 8389369885) (lf 8389369885)) (node (lf 141304224719069) (lf 1130493676355878932) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537312403) (lf 819754092724666420) (lf 10537312403) (lf 10537312403)) (node (lf 8389107741) (lf 123155772080156) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 116560447045686) (lf 7047258149) (lf 7047258149)) (node (lf 3162391) (lf 114359611818022) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140077751713934) (lf 138546787237923) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147913) (lf 9298275992726942973982) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639757) (lf 16644636792) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342663) (lf 1071971070926241872) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617368583) (lf 112159850332195) (lf 9076861016248450646038) (lf 2617368583)) (node (lf 1062952877763625100) (lf 1144008873016803372) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839151127) (lf 7822284272944942678060) (lf 5839151127) (lf 5839151127)) (node (lf 140204444672215) (lf 738675560435449868) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7526974222789667537028) (lf 105564391891008) (lf 1153056760375722092) (lf 7526974222789667537028)) (node (lf 65424633258007) (lf 1117015862554853472) (lf 65424633258007) (lf 65424633258007)) (node (lf 8523604055) (lf 138550143057966) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106302) (lf 1098963531162615828) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 47832446984211) (lf 963877534855512118) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228309039) (lf 7895981169550786134046) (lf 4228309039) (lf 4228309039)) (node (lf 7047274567) (lf 918839882334961728) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 108862053597240) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 1144031961552699459) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 1144009974139043886) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 15033172046) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3490139) (lf 1130537662727225452) (lf 3490139) (lf 3490139)))) (node (node (node (lf 145136138895364) (lf 139648916652158) (lf 936838887815807012) (lf 145136138895364)) (node (lf 1071961176664260750) (lf 1116991673299042356) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120885333) (lf 9371900847131911159852) (lf 8120885333) (lf 8120885333)) (node (lf 9372063017957162926262) (lf 1071941932861472780) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 6420178585566483398790) (lf 783720904101576748) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1405189058732695606) (lf 1134999475544096796) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 17248821469) (lf 9298023803242437673012) (lf 17248821469) (lf 17248821469)) (node (lf 1157564759124213952) (lf 1130531059885998102) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 118209782210711) (lf 1135014321366990912) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581121) (lf 7896017198347805163550) (lf 1581121) (lf 1581121)) (node (lf 197919140266084) (lf 9371900858127027437632) (lf 197919140266084) (lf 197919140266084)) (node (lf 3244337) (lf 127553751547972) (lf 3244337) (lf 3244337))) (node (node (lf 125905424130181) (lf 17047249022) (lf 125905424130181) (lf 125905424130181)) (node (lf 1062970472097464460) (lf 1008911880922333248) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880243) (lf 123159664394326) (lf 16577880243) (lf 16577880243)) (node (lf 3260777) (lf 7674584199774221926408) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 548869) (lf 3309933) (lf 9076861008551869251592) (lf 548869)) (node (lf 8412490009117514285188) (lf 1144052854756982908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535523106831) (lf 1638568) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727329415221) (lf 9372062999808240975958) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11342520455) (lf 92369916755996) (lf 8781541981979301953572) (lf 11342520455)) (node (lf 167130062766124) (lf 918834389206007862) (lf 167130062766124) (lf 167130062766124)) (node (lf 778333) (lf 136350985551916) (lf 778333) (lf 778333)) (node (lf 8121147497) (lf 140747891376140) (lf 8121147497) (lf 8121147497))) (node (node (lf 783713206178758790) (lf 918841537910636588) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 94905178124558540946620442) (lf 9150359765465805717532) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942181) (lf 112162266251316) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 1130537656955863062) (lf 3195139) (lf 3195139))) (node (node (lf 1237129) (lf 116561655005219) (lf 1237129) (lf 1237129)) (node (lf 581699) (lf 9371756724247253647390) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 123158187999296) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424567) (lf 138004682096708) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3375485) (lf 9076536752677232869390) (lf 1335435)) (node (lf 3020251147) (lf 86871082909726) (lf 3020251147) (lf 3020251147)) (node (lf 1008921229187940496) (lf 1144030864859971668) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905641205941) (lf 85221278269448) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5033517067) (lf 1144003926019784732) (lf 17180327974) (lf 5033517067)) (node (lf 64325255864371) (lf 112163608985676) (lf 64325255864371) (lf 64325255864371)) (node (lf 1663131) (lf 864786791201767470) (lf 1663131) (lf 1663131)) (node (lf 140754200461544) (lf 1062934733740933134) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 12013707411) (lf 95668451000366) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150015983770) (lf 9371810766343270563868) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892515) (lf 8265006136212335362102) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 1130534359360454692) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 954875284275494988) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023060679) (lf 9150539910550412492830) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726091) (lf 1638478) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 1130534361642156102) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 13087604880) (lf 9076861015148939018260) (lf 11074084997)) (node (lf 7315234829) (lf 139649252196478) (lf 7315234829) (lf 7315234829)) (node (lf 7852433477) (lf 7527082324569524437036) (lf 7852433477) (lf 7852433477)) (node (lf 69826975260727) (lf 1098963530357309448) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 112710479093899) (lf 1134996726899245086) (lf 1108015258624950340) (lf 112710479093899)) (node (lf 846776247694688404) (lf 136349106503758) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14832803997) (lf 963865983540903982) (lf 14832803997) (lf 14832803997)) (node (lf 9335178535360133824700) (lf 137998641954836) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12147990677) (lf 963869282075697204) (lf 12147990677) (lf 12147990677)) (node (lf 12685058205) (lf 9298275991627431346204) (lf 12685058205) (lf 12685058205)) (node (lf 7852564517) (lf 9371954895824997842998) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 138004547862566) (lf 3391773) (lf 3391773))) (node (node (lf 12953313425) (lf 14227767363) (lf 12953313425) (lf 12953313425)) (node (lf 127556839325832) (lf 918828893258481708) (lf 127556839325832) (lf 127556839325832)) (node (lf 130307497500845) (lf 13690847308) (lf 130307497500845) (lf 130307497500845)) (node (lf 3457359) (lf 1130533264412213352) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597689991) (lf 117658684096598) (lf 1044925280483065892) (lf 9597689991)) (node (lf 3154436111) (lf 954858788178526254) (lf 3154436111) (lf 3154436111)) (node (lf 65426780905495) (lf 9371810775139363586092) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 137998104985612) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1171471) (lf 116561320149076) (lf 1171471) (lf 1171471)) (node (lf 104465887019158) (lf 1144050654458658936) (lf 104465887019158) (lf 104465887019158)) (node (lf 15101321431) (lf 8264961099116549947444) (lf 15101321431) (lf 15101321431)) (node (lf 141304359002337) (lf 137998775926806) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10671546515) (lf 1135007169977434147) (lf 10671546515) (lf 10671546515)) (node (lf 8523341855) (lf 900815593589293086) (lf 8523341855) (lf 8523341855)) (node (lf 7986798663) (lf 9298077853035035983936) (lf 7986798663) (lf 7986798663)) (node (lf 3326245) (lf 129752774836280) (lf 3326245) (lf 3326245))) (node (node (lf 1351717) (lf 1135030262339436640) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 1135006073419169844) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983726) (lf 17046683726) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3490145) (lf 1099009161364930670) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 7674584201973245181964) (lf 548883)) (node (lf 10847144912193109418018) (lf 109961632940060) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 52232104501263) (lf 954875282463555660) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727329169461) (lf 138555109113976) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 110510650499205) (lf 878300893853155356) (lf 8560226089090658467876) (lf 110510650499205)) (node (lf 3557187603) (lf 12214992950) (lf 3557187603) (lf 3557187603)) (node (lf 1810643) (lf 8264952088618760306734) (lf 1810643) (lf 1810643)) (node (lf 66528306077753) (lf 738675560569667598) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956873) (lf 11544059948) (lf 9731956873) (lf 9731956873)) (node (lf 1548443) (lf 95667980976156) (lf 1548443) (lf 1548443)) (node (lf 843811) (lf 8265105214304626065460) (lf 843811) (lf 843811)) (node (lf 3285391) (lf 90170355662884) (lf 3285391) (lf 3285391))) (node (node (lf 237595) (lf 117661166649411) (lf 237595) (lf 237595)) (node (lf 1663171) (lf 9297978755151535980574) (lf 1663171) (lf 1663171)) (node (lf 128108474212521) (lf 138551351017536) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309881) (lf 135248185573444) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1089541) (lf 3539325) (lf 1153052356020912142) (lf 1089541)) (node (lf 11611234443) (lf 1134993977180651550) (lf 11611234443) (lf 11611234443)) (node (lf 1728595) (lf 15033761888) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 85221278515208) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13624270987) (lf 819744752982736926) (lf 140753461166118) (lf 13624270987)) (node (lf 64325255864341) (lf 136352864796792) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389402717) (lf 9298023799943902789678) (lf 8389402717) (lf 8389402717)) (node (lf 2089211) (lf 1107970730014720014) (lf 2089211) (lf 2089211))) (node (node (lf 1220629) (lf 11677319203) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 7822338307344378200092) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 963880283634581558) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 140754334023716) (lf 3244301) (lf 3244301))) (node (node (lf 10551960965571011592206) (lf 13691805772) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1035945575462789314) (lf 9150548917749667250206) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9224444023324234301610) (lf 14228717652) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293509) (lf 1130538759688732742) (lf 3293509) (lf 3293509)))) (node (node (node (lf 738671712145571973) (lf 98966986424372) (lf 7305649325995941199894) (lf 738671712145571973)) (node (lf 130304812884133) (lf 109962706681900) (lf 130304812884133) (lf 130304812884133)) (node (lf 134155184283858) (lf 7084369473998944649260) (lf 134155184283858) (lf 134155184283858)) (node (lf 113039213253971786519461942) (lf 140747891343368) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 95118293082253) (lf 94569275613228) (lf 9076861042636729712710) (lf 95118293082253)) (node (lf 9002857884217955877012) (lf 14228258900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9298167940976408625308) (lf 116559910174766) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 14093884496544365527102) (lf 1130517865612050452) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14295670933) (lf 1135006070465789987) (lf 14295670933) (lf 14295670933)) (node (lf 16980091037) (lf 963862689837924382) (lf 16980091037) (lf 16980091037)) (node (lf 15638241445) (lf 109964048318528) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 138005084799014) (lf 3522845) (lf 3522845))) (node (node (lf 1843357) (lf 1135023667417153620) (lf 1843357) (lf 1843357)) (node (lf 5302231115) (lf 1135001675372658732) (lf 5302231115) (lf 5302231115)) (node (lf 1067481769849749676) (lf 123158993305676) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3211609) (lf 1108013062084804712) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355835527) (lf 1335440) (lf 936838887815708708) (lf 13355835527)) (node (lf 61026049810447) (lf 1144009972528431150) (lf 61026049810447) (lf 61026049810447)) (node (lf 1108007568553951430) (lf 918828887218683948) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310323383) (lf 1130512367516958732) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 9961593105863866925062) (lf 1376419) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135252682399894) (lf 6420178592157042720796) (lf 135252682399894) (lf 135252682399894)) (node (lf 17114587295) (lf 900825490670485556) (lf 17114587295) (lf 17114587295)) (node (lf 141304358772929) (lf 82471627030550) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12282224791) (lf 105558351306816) (lf 12282224791) (lf 12282224791)) (node (lf 17114341567) (lf 8264925058224903012382) (lf 17114341567) (lf 17114341567)) (node (lf 16577798375) (lf 12885540928) (lf 16577798375) (lf 16577798375)) (node (lf 3260711) (lf 135250333057080) (lf 3260711) (lf 3260711))) (node (node (lf 10773348923200854310916) (lf 16644595832) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130305886871693) (lf 963870387090407478) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144045712696983726) (lf 123159530176596) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3195235) (lf 140753461534830) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204357) (lf 3162487) (lf 6051198666989325418510) (lf 1204357)) (node (lf 128104447385737) (lf 10470162460) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644899552838074382) (lf 117659019165774) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905641320629) (lf 698134917183275016) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11342585993) (lf 954870333855924252) (lf 9076734923155465437220) (lf 11342585993)) (node (lf 12148170899) (lf 109964048859200) (lf 12148170899) (lf 12148170899)) (node (lf 1827027) (lf 819750794927980590) (lf 1827027) (lf 1827027)) (node (lf 136905775554793) (lf 137998239203342) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 114908697043081) (lf 878301994572759086) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564827) (lf 9150404801462079504412) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 9371954894725486215220) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 891802896575283236) (lf 3482023) (lf 3482023))) (node (node (lf 1269907) (lf 1638595) (lf 1269907) (lf 1269907)) (node (lf 11953940565911115702338) (lf 9371810767442782191646) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1049465172316979368) (lf 9372081002112122585152) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3506491) (lf 17181925444) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 738671707312914452) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 100066833596470) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916691) (lf 16912810108) (lf 14295916691) (lf 14295916691)) (node (lf 9298276040563618382004) (lf 1130512367248523272) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 42333143932939) (lf 918841536971112478) (lf 140751447654456) (lf 42333143932939)) (node (lf 93091568025198314593337364) (lf 954875280852942924) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241820701) (lf 954873083842953262) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050675216444) (lf 698140415546802196) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 46731190509573) (lf 1135002771930857507) (lf 46731190509573) (lf 46731190509573)) (node (lf 8389107765) (lf 116558702215196) (lf 8389107765) (lf 8389107765)) (node (lf 7315726437) (lf 112162400469046) (lf 7315726437) (lf 7315726437)) (node (lf 3326223) (lf 16844881958) (lf 3326223) (lf 3326223))) (node (node (lf 10671546511) (lf 117660831105102) (lf 10671546511) (lf 10671546511)) (node (lf 1035945575395639430) (lf 136350046027806) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792233005) (lf 1117010368754810966) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227975) (lf 1130531063778312272) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 13422952483) (lf 1153011674626949142) (lf 2617319431)) (node (lf 1062944631225090188) (lf 11543904300) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269653364884) (lf 900825490133614636) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775538391) (lf 698139315498287116) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 112711552835717) (lf 98967322124340) (lf 9076861061328427384936) (lf 112711552835717)) (node (lf 31339772698647) (lf 14362476630) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523620447) (lf 123156980039726) (lf 8523620447) (lf 8523620447)) (node (lf 140204310388959) (lf 1130533258775068692) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7822230220957683957892) (lf 109964250497078) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592303) (lf 6715389548831227346974) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 1117002671636545600) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 17181925414) (lf 3473695) (lf 3473695))) (node (node (lf 1008911880251736208) (lf 1117010363385823299) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13758980235) (lf 954858789789138990) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 14227767374) (lf 1957999) (lf 1957999)) (node (lf 3359067) (lf 1071986464089030764) (lf 3359067) (lf 3359067)))) (node (node (node (lf 145136138895364) (lf 136349106503747) (lf 1107975676205924388) (lf 145136138895364)) (node (lf 104465350082702) (lf 918833289694380084) (lf 104465350082702) (lf 104465350082702)) (node (lf 1108007568553853078) (lf 11543363628) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372063017957968363702) (lf 1130531059214909452) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 96217938927759) (lf 138551552704636) (lf 96217938927759) (lf 96217938927759)) (node (lf 66524816023607) (lf 819747501627588636) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101321425) (lf 8265006135112823734324) (lf 15101321425) (lf 15101321425)) (node (lf 1157564759124410592) (lf 936833944711200790) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 14429905047) (lf 12885450816) (lf 14429905047) (lf 14429905047)) (node (lf 12819226783) (lf 7527082316872943042590) (lf 12819226783) (lf 12819226783)) (node (lf 16577781959) (lf 116561118134336) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 138001997414468) (lf 3244331) (lf 3244331))) (node (node (lf 125905692598437) (lf 16913031292) (lf 125905692598437) (lf 125905692598437)) (node (lf 990906280989769868) (lf 1135007172930797622) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16443662547) (lf 139652204838996) (lf 16443662547) (lf 16443662547)) (node (lf 3178857) (lf 140754334679156) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204359) (lf 3342711) (lf 738668408778031118) (lf 1204359)) (node (lf 127554691563656) (lf 819742003264143390) (lf 127554691563656) (lf 127554691563656)) (node (lf 123709085556937) (lf 139649252048974) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104933028069) (lf 698139315229851656) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7379454313395251101828) (lf 10469531676) (lf 9076843009546522525732) (lf 7379454313395251101828)) (node (lf 16308920467) (lf 12886081600) (lf 16308920467) (lf 16308920467)) (node (lf 1728715) (lf 9150404811357684154414) (lf 1728715) (lf 1728715)) (node (lf 1153058410315284712) (lf 1130512367651176462) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1204243) (lf 109962840268846) (lf 1204243) (lf 1204243)) (node (lf 2056371) (lf 7896071240443822080028) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 9372080995515052818484) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 1130531060825522212) (lf 3178761) (lf 3178761))) (node (node (lf 10478164998020038606868) (lf 139651399532611) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630279) (lf 10603839518) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 1144026468960944204) (lf 7315742795) (lf 7315742795)) (node (lf 3408193) (lf 1130531063107223622) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 107212988088350) (lf 9076536755975767752724) (lf 4630683653)) (node (lf 7315234859) (lf 117659019640918) (lf 7315234859) (lf 7315234859)) (node (lf 8929188018558074372242) (lf 7527055302971760164908) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 1062934733338279944) (lf 2023543) (lf 2023543))) (node (node (lf 86321394720907) (lf 10940039198) (lf 140750776483908) (lf 86321394720907)) (node (lf 134702322573461) (lf 1144026465202847820) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101305045) (lf 1144024268192858158) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345131228) (lf 85222083575828) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12147925139) (lf 864790088998453300) (lf 12147925139) (lf 12147925139)) (node (lf 12953559221) (lf 9371954881531346681884) (lf 12953559221) (lf 12953559221)) (node (lf 7852630117) (lf 9150539923744552026166) (lf 7852630117) (lf 7852630117)) (node (lf 3211543) (lf 138002668584998) (lf 3211543) (lf 3211543))) (node (node (lf 1302685) (lf 139651063988302) (lf 1302685) (lf 1302685)) (node (lf 128107132035209) (lf 9372080983420424912926) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639725) (lf 16913072252) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162443) (lf 1130534362313244752) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764852231) (lf 112163273441356) (lf 90163711885348) (lf 4764852231)) (node (lf 1433647) (lf 864786795630952494) (lf 1433647) (lf 1433647)) (node (lf 7986667591) (lf 7896071249239915102252) (lf 7986667591) (lf 7986667591)) (node (lf 140204444672183) (lf 1130493675819008012) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7527046280383705464964) (lf 13423149219) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 16644178040) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054815) (lf 139649654702126) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099733975230) (lf 1130537656821645332) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 30238650327047) (lf 12215148598) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228309023) (lf 94568603549726) (lf 4228309023) (lf 4228309023)) (node (lf 7047274535) (lf 7822338327135587500096) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 138001997414456) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 15033172003) (lf 417827) (lf 417827)) (node (lf 59928820162635) (lf 109963243749428) (lf 59928820162635) (lf 59928820162635)) (node (lf 13503584176538181550126) (lf 1117015860944044110) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3539291) (lf 1108015258624950299) (lf 3539291) (lf 3539291)))) (node (node (node (lf 17716813830) (lf 139647641436227) (lf 1044925280483311652) (lf 17716813830)) (node (lf 130854635823246) (lf 1135006071808557108) (lf 130854635823246) (lf 130854635823246)) (node (lf 8120967255) (lf 117659287601196) (lf 8120967255) (lf 8120967255)) (node (lf 9372058511608756486326) (lf 1130534357749841932) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 711647915559436422) (lf 878297596391964716) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1405189058732695604) (lf 1144006674798854172) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 17248821457) (lf 9371810779537410097204) (lf 17248821457) (lf 17248821457)) (node (lf 1157564758855778496) (lf 1062934734277804054) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 118209782145159) (lf 1144019866924638272) (lf 118209782145159) (lf 118209782145159)) (node (lf 1441187619047702584) (lf 8264952079822667284510) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1621361843598311524) (lf 117660629778496) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309873) (lf 138004279394372) (lf 3309873) (lf 3309873))) (node (node (lf 99517413499013) (lf 1135043458626453624) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062970472298815628) (lf 112163609182284) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16309182643) (lf 9371954913417183887446) (lf 16309182643) (lf 16309182643)) (node (lf 3309929) (lf 140746615619592) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155655) (lf 3162479) (lf 6051171644292049518604) (lf 155655)) (node (lf 8412526037914533249156) (lf 774704907478728732) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 61028331806735) (lf 136352864993400) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727597867093) (lf 136354475212896) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13490004103) (lf 107213659275292) (lf 9002902910864219226148) (lf 13490004103)) (node (lf 20401471532) (lf 100065222443062) (lf 20401471532) (lf 20401471532)) (node (lf 778315) (lf 138550008840236) (lf 778315) (lf 778315)) (node (lf 66528440295481) (lf 698139315632504846) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 79724190736521) (lf 94568939372588) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564861) (lf 9297933718055750565916) (lf 1564861) (lf 1564861)) (node (lf 827427) (lf 1008905279020580916) (lf 827427) (lf 827427)) (node (lf 3219847) (lf 1107970730551590934) (lf 3219847) (lf 3219847))) (node (node (lf 1220745) (lf 116561655005251) (lf 1220745) (lf 1220745)) (node (lf 614467) (lf 7822239229252087496734) (lf 614467) (lf 614467)) (node (lf 128108608430249) (lf 9150593972437638709312) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178809) (lf 134150821412932) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597579) (lf 3391869) (lf 140747018125326) (lf 1597579)) (node (lf 7181017131) (lf 954849992085504030) (lf 7181017131) (lf 7181017131)) (node (lf 114912656949392) (lf 14362673238) (lf 114912656949392) (lf 114912656949392)) (node (lf 136905641074869) (lf 137997836402696) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9597722763) (lf 1144021518205829148) (lf 1044943972181000230) (lf 9597722763)) (node (lf 64324987412501) (lf 13422952526) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956932425629850) (lf 7822284274044454305838) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 1071941932995690510) (lf 1024123) (lf 1024123))) (node (node (lf 12013723795) (lf 107214061289518) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 918844285615964188) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 105565330604086) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 1098968479434702884) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 963882483530252364) (lf 121506572181645) (lf 121506572181645)) (node (lf 118210990497927) (lf 9298113863140357341214) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726059) (lf 136352864600142) (lf 15906726059) (lf 15906726059)) (node (lf 3195205) (lf 1098987171132375110) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 94567664214060) (lf 738672804811276310) (lf 10000375941)) (node (lf 59926403915789) (lf 783720902826508332) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704818709) (lf 7822230229749414133804) (lf 5704818709) (lf 5704818709)) (node (lf 69826975162423) (lf 1130537656016338952) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 112711552835723) (lf 1135014319085289502) (lf 140753461166148) (lf 112711552835723)) (node (lf 1098981675319574692) (lf 138548129792078) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16980353229) (lf 1008901980485697582) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 891797948303196180) (lf 2089087) (lf 2089087))) (node (node (lf 14295474325) (lf 12080930868) (lf 14295474325) (lf 14295474325)) (node (lf 16980091061) (lf 9372080982320913285148) (lf 16980091061) (lf 16980091061)) (node (lf 6778560549) (lf 136351656640566) (lf 6778560549) (lf 6778560549)) (node (lf 3440925) (lf 130852286480422) (lf 3440925) (lf 3440925))) (node (node (lf 15101075615) (lf 14228676692) (lf 15101075615) (lf 15101075615)) (node (lf 1044949476249747592) (lf 954857690277511212) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127393965) (lf 116561923440716) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178833) (lf 1071984265065775208) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10134560903) (lf 117657408553027) (lf 1107975676205776932) (lf 10134560903)) (node (lf 7449468967) (lf 11678122030) (lf 7449468967) (lf 7449468967)) (node (lf 135804116164807) (lf 918844286689706028) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421687) (lf 85221546950668) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 43432789794827) (lf 117660831776854) (lf 43432789794827) (lf 43432789794827)) (node (lf 135252682399922) (lf 1144052853481914492) (lf 135252682399922) (lf 135252682399922)) (node (lf 17114603743) (lf 100067638165556) (lf 17114603743) (lf 17114603743)) (node (lf 141304359002305) (lf 85222217941014) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 783713201815928862) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 9371864829330008408128) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 138004547862584) (lf 3162407) (lf 3162407))) (node (node (lf 29140078338053) (lf 1144037461594194016) (lf 29140078338053) (lf 29140078338053)) (node (lf 59928551661581) (lf 1144013272673927220) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 117661971955796) (lf 131407344877742) (lf 131407344877742)) (node (lf 3514795) (lf 1130537662861443182) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 140746884055052) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 918820095554846748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 61028197523471) (lf 963882481718313036) (lf 61028197523471) (lf 61028197523471)) (node (lf 112434528969722038816768052) (lf 139654620758136) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11342520453) (lf 878301993364799516) (lf 8707800041680603316260) (lf 11342520453)) (node (lf 7717953587) (lf 1116992772810670134) (lf 7717953587) (lf 7717953587)) (node (lf 1810635) (lf 98967723868206) (lf 1810635) (lf 1810635)) (node (lf 8121131065) (lf 85221680922638) (lf 8121131065) (lf 8121131065))) (node (node (lf 114908697059465) (lf 13087637548) (lf 114908697059465) (lf 114908697059465)) (node (lf 2056381) (lf 98966515908636) (lf 2056381) (lf 2056381)) (node (lf 942187) (lf 117659824472116) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 90170355810340) (lf 3293443) (lf 3293443))) (node (node (lf 253979) (lf 117661167542358) (lf 253979) (lf 253979)) (node (lf 1728707) (lf 9371765731446508404766) (lf 1728707) (lf 1728707)) (node (lf 136904835670185) (lf 139650862661696) (lf 136904835670185) (lf 136904835670185)) (node (lf 3359035) (lf 138005219033156) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3359103) (lf 6051207677487115059220) (lf 872488965)) (node (lf 15772000427) (lf 1144001176435408926) (lf 15772000427) (lf 15772000427)) (node (lf 5839167571) (lf 1117015864165466208) (lf 5839167571) (lf 5839167571)) (node (lf 134705544077493) (lf 74775045636104) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7453250302387237781643) (lf 878301993499017246) (lf 140753998102566) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 138551888052348) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321693) (lf 9371810776238875213870) (lf 6510321693) (lf 6510321693)) (node (lf 2056435) (lf 1130538755930636302) (lf 2056435) (lf 2056435))) (node (node (lf 29139004465171) (lf 11678277678) (lf 29139004465171) (lf 29139004465171)) (node (lf 8389140541) (lf 112160655638556) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 13423263798) (lf 1990819) (lf 1990819)) (node (lf 3162383) (lf 10402332710) (lf 3162383) (lf 3162383))) (node (node (lf 10551960982613777399830) (lf 1117004870861127756) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 963880284776317062) (lf 9371909846634584522782) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941613) (lf 1117009269243183188) (lf 1941613) (lf 1941613)) (node (lf 3342661) (lf 140750777180230) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 100066498052150) (lf 7674584207470803320854) (lf 1105927)) (node (lf 130303739076749) (lf 918828891647868972) (lf 130303739076749) (lf 130303739076749)) (node (lf 120960574963860) (lf 7822239236948668891180) (lf 120960574963860) (lf 120960574963860)) (node (lf 113038991888536552793096246) (lf 140754333794312) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 112711552868493) (lf 94569274826796) (lf 9076861048134287851600) (lf 112711552868493)) (node (lf 1098981675319459988) (lf 1117009265485086804) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1826911) (lf 9298113871936450363438) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 1044920335634071572) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99516339626117) (lf 1135006070465912884) (lf 99516339626117) (lf 99516339626117)) (node (lf 9298023808193998979228) (lf 11275583518) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443613413) (lf 954873085050912832) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 135250333057062) (lf 3359007) (lf 3359007))) (node (node (lf 1581201) (lf 1144030862041055299) (lf 1581201) (lf 1581201)) (node (lf 5302214667) (lf 819750800967778350) (lf 5302214667) (lf 5302214667)) (node (lf 1135037413930401964) (lf 136353133035596) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3277145) (lf 1130538761970434152) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13355901063) (lf 1179715) (lf 1044925280483213348) (lf 13355901063)) (node (lf 61026049777679) (lf 819754097892048948) (lf 61026049777679) (lf 61026049777679)) (node (lf 999917328870719638) (lf 7822338316140471222316) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310192311) (lf 936833944040112140) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 81605370723245044522893318) (lf 1597608) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1107989974220161174) (lf 86871887822876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1144037465621446814) (lf 7527136372163099492404) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224751841) (lf 137998776172566) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 14429708439) (lf 954868679756505152) (lf 14429708439) (lf 14429708439)) (node (lf 12819292335) (lf 95668115193886) (lf 12819292335) (lf 12819292335)) (node (lf 15638257863) (lf 1135012667535769664) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 138005219033144) (lf 3309863) (lf 3309863))) (node (node (lf 10773348927598900822020) (lf 16912449571) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306960662733) (lf 1008906383364194358) (lf 130306960662733) (lf 130306960662733)) (node (lf 1990771) (lf 9371954912317672259668) (lf 1990771) (lf 1990771)) (node (lf 3228003) (lf 1108019659154571380) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 6051207674188580175886) (lf 1335429)) (node (lf 11342741640) (lf 1116978479159509020) (lf 11342741640) (lf 11342741640)) (node (lf 1712209) (lf 123156577386574) (lf 1712209) (lf 1712209)) (node (lf 139104664576213) (lf 1130480481410842632) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13490069641) (lf 963877533110681628) (lf 1153035864822644772) (lf 13490069641)) (node (lf 16308936883) (lf 918839886764146752) (lf 16308936883) (lf 16308936883)) (node (lf 1827019) (lf 7896026214343152943150) (lf 1827019) (lf 1827019)) (node (lf 141303956300009) (lf 85221681168398) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14026940557) (lf 864786790262095907) (lf 14026940557) (lf 14026940557)) (node (lf 2056383) (lf 900825489059872796) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 136351522422836) (lf 1925349) (lf 1925349)) (node (lf 3514795) (lf 1130512369127571492) (lf 3514795) (lf 3514795))) (node (node (lf 1269899) (lf 136352864600131) (lf 1269899) (lf 1269899)) (node (lf 11953868503918561476612) (lf 13423067166) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1117020816129196200) (lf 112163608445004) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3522875) (lf 936857584546742342) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 7305649324896429572116) (lf 1409392645)) (node (lf 1417261) (lf 13423149200) (lf 1417261) (lf 1417261)) (node (lf 16309215443) (lf 17047027838) (lf 16309215443) (lf 16309215443)) (node (lf 9150688575524852891828) (lf 936833943771676680) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 42333143932933) (lf 107212987547678) (lf 1108015258624950328) (lf 42333143932933)) (node (lf 93091568025196665124454420) (lf 13691387980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8389369933) (lf 963880283097710638) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050138345532) (lf 1130485979774369812) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 46732801187861) (lf 1135002774548742190) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 9298113862040845713436) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 1008906378532208694) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 108862053597222) (lf 3195157) (lf 3195157))) (node (node (lf 12819095695) (lf 1597518) (lf 12819095695) (lf 12819095695)) (node (lf 128107132035271) (lf 138549069316126) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429788191944845590572) (lf 1135024767264325718) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260743) (lf 1062963871671484496) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764803079) (lf 13423108240) (lf 140747555143702) (lf 4764803079)) (node (lf 1062952877763674252) (lf 1116987275252531244) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134155184283796) (lf 7527136367765052981292) (lf 134155184283796) (lf 134155184283796)) (node (lf 136905775538359) (lf 1130484879725854732) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 112711552966797) (lf 107214464679988) (lf 9076870070726705397868) (lf 112711552966797)) (node (lf 65424767508519) (lf 1117010364996714582) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510338079) (lf 9150593962542034059310) (lf 6510338079) (lf 6510338079)) (node (lf 140204310388927) (lf 1071941933398343700) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1237015) (lf 954863182198366262) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 7527046288075924013086) (lf 4362592287) (lf 4362592287)) (node (lf 7449944167) (lf 1135017070146060352) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 10402431032) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 1117010368419266646) (lf 303139) (lf 303139)) (node (lf 15772246155) (lf 1008901985317683246) (lf 15772246155) (lf 15772246155)) (node (lf 61030076637231) (lf 1008923970718318670) (lf 61030076637231) (lf 61030076637231)) (node (lf 3391835) (lf 1130534364192292972) (lf 3391835) (lf 3391835)))) (node (node (node (lf 145136138895364) (lf 136352529252472) (lf 140748494667812) (lf 145136138895364)) (node (lf 130854635823274) (lf 954862086713409588) (lf 130854635823274) (lf 130854635823274)) (node (lf 9076798001593970114710) (lf 116559775957036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957968232630) (lf 1062934733606715404) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 96217938911371) (lf 139649252352126) (lf 96217938911371) (lf 96217938911371)) (node (lf 66524816023605) (lf 963862689703706652) (lf 66524816023605) (lf 66524816023605)) (node (lf 17248821471) (lf 105565196386356) (lf 17248821471) (lf 17248821471)) (node (lf 1157564759124410560) (lf 1130517865746268182) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 118208171532435) (lf 13087801408) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325167) (lf 810734799580200990) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 9150539929242110165056) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 114359611818052) (lf 3178801) (lf 3178801))) (node (node (lf 99517145063557) (lf 17046683683) (lf 99517145063557) (lf 99517145063557)) (node (lf 1062963875027697804) (lf 1144014372185554998) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16443662515) (lf 9372062998708729348180) (lf 16443662515) (lf 16443662515)) (node (lf 3211625) (lf 140753998405750) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 7305649321597894688782) (lf 1335431)) (node (lf 15570641032) (lf 864777999537930270) (lf 15570641032) (lf 15570641032)) (node (lf 114912724066449) (lf 963886879764824148) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104933028053) (lf 1130484879457419272) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1006739467) (lf 13087506460) (lf 1153049058962374692) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 1116998270368809024) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056403) (lf 9371765740242601426990) (lf 2056403) (lf 2056403)) (node (lf 140754200477940) (lf 936833944174329870) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1543675923) (lf 109964250431534) (lf 1543675923) (lf 1543675923)) (node (lf 1400987) (lf 105563585773596) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 900825490804703286) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 1062939682415673380) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020038606860) (lf 139651400097918) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12027664488512300269574) (lf 1144001175227056158) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742763) (lf 116561655005262) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 1062958374113345606) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 11275468835) (lf 140747420925972) (lf 4630814725)) (node (lf 59926403964941) (lf 1376400) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 783720898397323308) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 1130533257969762312) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 95117487743115) (lf 10603749406) (lf 1098992666072973380) (lf 95117487743115)) (node (lf 103915996881045) (lf 116557896908878) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980386013) (lf 918829986730311726) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131196) (lf 137998641709076) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14295408787) (lf 109963243708468) (lf 14295408787) (lf 14295408787)) (node (lf 12953559213) (lf 136349911810076) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 117659958689846) (lf 7315693637) (lf 7315693637)) (node (lf 3277079) (lf 127553751547942) (lf 3277079) (lf 3277079))) (node (node (lf 1302673) (lf 963886874261880899) (lf 1302673) (lf 1302673)) (node (lf 127557309112518) (lf 783720904437121068) (lf 127557309112518) (lf 127557309112518)) (node (lf 130307900154029) (lf 17047289982) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457357) (lf 1130537660848177232) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617434119) (lf 13087408206) (lf 90164517191716) (lf 2617434119)) (node (lf 3154468903) (lf 109962840899630) (lf 3154468903) (lf 3154468903)) (node (lf 5839052823) (lf 105564659515436) (lf 5839052823) (lf 5839052823)) (node (lf 136905775440087) (lf 85221546704908) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 7527046286980976582794) (lf 13423370408) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93694038668630720082395158) (lf 16912613500) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8523604047) (lf 7084369478396991160372) (lf 8523604047) (lf 8523604047)) (node (lf 9445881521099197104318) (lf 1130538756333289492) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 47832447049751) (lf 13087719478) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 9150359766565317345310) (lf 8523341879) (lf 8523341879)) (node (lf 7986864231) (lf 7896125303430559924288) (lf 7986864231) (lf 7986864231)) (node (lf 3227941) (lf 114359611818040) (lf 3227941) (lf 3227941))) (node (node (lf 1351843) (lf 15033720928) (lf 1351843) (lf 1351843)) (node (lf 42336231399437) (lf 954862088324022324) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485231) (lf 1144037459110920270) (lf 140203773485231) (lf 140203773485231)) (node (lf 3318163) (lf 1108015261108060268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 17716813828) (lf 139651064135806) (lf 1107975676206022692) (lf 17716813828)) (node (lf 1071961176664260750) (lf 1144013271063314484) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120967253) (lf 9298122878036193493036) (lf 8120967253) (lf 8120967253)) (node (lf 2039929) (lf 1098963530625744908) (lf 2039929) (lf 2039929))) (node (node (lf 783705509597364358) (lf 109962706051116) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 516157) (lf 7527046286976412385308) (lf 516157) (lf 516157)) (node (lf 1153045214564942032) (lf 918844287226576948) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1157563659344150720) (lf 1130533258909286422) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 7896026205551422750854) (lf 112163608428579) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17248559295) (lf 98966650126366) (lf 17248559295) (lf 17248559295)) (node (lf 197920146923622) (lf 9150548936441364922432) (lf 197920146923622) (lf 197920146923622)) (node (lf 3195187) (lf 129752774836292) (lf 3195187) (lf 3195187))) (node (node (lf 125906229502117) (lf 1144050653250650179) (lf 125906229502117) (lf 125906229502117)) (node (lf 61028331806795) (lf 13423149134) (lf 61028331806795) (lf 61028331806795)) (node (lf 9224480056519836713138) (lf 136353804124246) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342697) (lf 140746615717896) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p34486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe6c914843f2126152c33d524d8bce4242925c1d90ad20842913c1d905aa08449138766a49309941075247870a07642b4821107460b4422c8678a48b097408251d5a102015c84a91d5248548de3dc923b041d11d684090630ad2076402b838500fa1c9c39287990fbe1eec3b7924307460844107909508b20b4412e8267212211d491b5243870a159422e83a2a4831a5c84b523f8aba0b54348920f237648e291ed13d0f6548ee3ef876ea47314d42be52378ae219f429385eca46b0e84919d1a30fe948c60188181207148be133820ea45b172c915c5270c6148a61c18543088a0e6a913c8210e3a01f239bc56100ae1c7c39388230f321cdc3dd83a1081e40840da817f0302047481c844900620ab409c44758da2425a239c473092a11d2912c43108e1488e223839aa443011c0d091dea43f0b74907521d8aca11941d1521ba3f2015c90cc7fd00f6485e3ef872485db15d403483b285d70bac18882eca42b010408391eaa427016404f800ea42318c414b85d2a41f0764902520d83b20b5c10891bb0afd482e3b58733902e1cca904c1d9041e481e8e3807aa40b157402f8210875b0e2c1d6520383b2047c16a82112403058c8ffc76d23fb203439f51fb80da0ec2167c1f702a60b2e1678309059533ee0c786a909aa0d9436590e7035d312e0b784eb08e118ee31d8cfb0672310a31dc32f06520cac62546358cba1e2a2e9c63b0a3218d22e7c5d30a2e173a8fcc55b0af947de3499096a3eb029c06c51f38be618ca8f8c36f05c947be297802a848f1e643ff41ed83ae00e412381eca3db17cc8f151eb814e03728f4c0a700551be635686ab0df1479e24c83248cf717cc31b46778cee148433d514d86d245328f2c0ff045a029c12c4797860a1e8c3cb483585c220d43c2c81f0f09478e2b886d10ce94786129825b045a036a8efc0a701b547760cb819101b5476e21985fea3b3029c07e51d783c208b401551d5a36a01f28e9c0572371474616b8210a39f007c29851cd8ad20e861c283a0a3970e1403183a28ec31d84409c80d102547261498324a14f015402b90a6a38f17a438e51c584ca298a8e1c0790ebb1d748e0c8230e3d1fe63fc877b902e1dea8dfc57b237b083c8ddc5e90fe946ce4108776a35b46b48d98078a3730e141d091b780f246d63d891b390421c728b5c01d22d546c61158274a35f3dac1548edc8bf314c435785f9094d46b61c281d90ece1ec41088643074546ae2b58592a353003c3ad88210e01469e196837ca34b0e0c1cc51a390421ec28d0c493094a0fd28cfc2d717d146760eb81eca33709d42f35199870614e41cc51978a7215f28cac2f90ece20843c35193845602ac07d51918c5a1b028c7c16f09d606ea071c4ed06f21b7a06fc0df0026038a8c6c4c107e9462e35684e90cde1b728c4c18f06c203a40d851878c52185c2985185867216d435b51838fca1f9c3cf51818d56130c30f86c4a2ff0db436f517d831a11240ce46c3898e1b0a8bdc6ab0d821b0c2f9854f0a611c1e00787070e0945e62d483d8876b01bc1da51778d5a194c36e84950bfd45d627986cd22e720bc3f043b5871611ac2ba83b4a2e30ddc370516f8aae15fa8b6c53b03d91e2e1b986da8e1b13c40ea47038f0e1e2c381870d102a1fec32785050af945ae01180fca2d30a6c192516785260b9a3c4d15f0f111f3e38687cf09011b8635686e0a2cb20343c551638862129a894c2bb05820c92003c007000244a2403c821100d3aa67548ea7094d45868af87f68f5b1f7c3d65129827244a4240515f90461d728aec3b70ade456a3b2c12506491c4e3898764815f065c0575135901a1f3a3a7d1350e9d456e1c583b0a2b315cc13b51578576154c2fb8638a2ab07cc0155153a2a61d3a877c5d504f51d5638a87548e371c6c3a747c5a1de1f128a9c8310fc1454609f814b0055453e2938632a29b08ac13d514b8982113a3e0c4d3095e104438d87c0a2930e2c1da5147a26e13ca8a2c7a90e5b205c396514390621f0239cc80d0e71200e40b8802a28317cc3185129a2521cda89fc6ab0d8544f641187a6a2771d143f147158e2a1f1238dc71b22731f842795137904e1f8a89ac831104944ce3d687df0ec544c626383faa25f0cfc884512d8b1e0f22895c4810f4e44a641187cca24f1e0c40f8746a24b163c35146db8d5a1b6a891c7a710461fda890c193032e03f288fc35906c6328288ec609066a1ad288dc22b04ed446611585c503ea094a2ccc5150ce9165e2cb85150b31445e29085270bc5445638b882aa22702c42d79108a22320bc412510f904e44161999104a21b0c6413f510b83c2078c19251098456095a883c6ab0696171c36247a18d4e1e82882c6a70976182435a50f186a643c2881d0f306f944063ce874590521d1287fc1f1068609423c0c8290f0143f61c6838f094d215e42c8857005543ee096860108a143e614990f784560d0c19250f5831a12ec0ce50f3904e1e72878c28b05c11e8625d86b48bd71d6c2f4c8210ecd040e2f4851f0bd50406080801b02051c6638c87a08fd71c0c3f58512a1df204441b50ed88621142413c829104d43ae3cd90e990621d3a873c8390eaf1f9c3ab482f906220ba872c0b104ad438e1a182528e9720bc418879a8e2f1c5c3a550e1831a12bc196819ca1bf063c26b8357035d43766e784191bc1) (ReplayFast.packedGroup 6 0x96e37e861f0df508462ae81d92466084212ac2550616096a3b8c05f03b2496c8ff9204875f01a41c58459075d01f6827807d20da1a4483181d90aba0b5490287710f321ffc8cb907aa50b01a48ad5283807a4252940c57322b548f691e83a0a1f30dbc87c527f8f321dc28d9c48d236546f60ec916f04ce46f2241c571090546fe0ec8267237d49a68dd857aa4c313a48b85257807a465c8919094902b193c3a0c8150e8148de34391d1246746ec2be5223a46615ea84ac3830a72488a849c03500f542061c29268a073112c1cdc38307353fee0ec82109e3307642ae92608f6307645c0826f246d1c0e2b8922a89071b4433944758a9e11d217dcffb207211643d8908100fa3c648369093209e11ac84a906300aa495c8e887710f321a442ac87030fa61ffc40e8481090645bc25482fa8f6301f41c2855b00ae1ec41d151f7806201ea81cd03900fa3fec83686912126413c93f807d076a42542ac920d20c5424e831805300fa157491350399ff6420403e8577078e41b41108691180e300c22f845d209e42540c090390062486c29b91f7212548be0ec922ea4ff0154831527d8aba492293dc0a9094d49e60369148a4ef14e42ab857aa4eb168c36885e2a123168c35c85c8848f091c39347b1a1221ec2923c469248d1fce3b885130f321fca939c38b00de11ac1d9520380be480a284c4c108a1002e00580ec85f7142417d835922eb13548ba4801904620028cac2d7232a4742397c8210e5d4976122853f07ce4972937c767050d4806082825d050d4086011810490370b74232920124951e3e418878f06091cfe39f880d0e4501f603e881b00da40840348ffb00de013c93752718b1614c2937d06320da413c846c2d503b2099403f91c70415206e03e881b2119497e08f8447007a04e2924c1d9249149462f986729037420440d8067009e418c2b4906d209e0e1492847a788be1e9a920c5490e6d2e062b0840f0741206e8369081009e206c035816b02e605c48319213212a49048368ffb2042484c84a856d0cf217cc849868f0302424c2b4906d20720b2c01882ad1702482407491d28f4f0e143d3481ba102413c7fd906d009e418c3e6c569244d1e9e2b4926f0e0b0b549254505870614121d8c38b076101f603e8ffb211a1c141c5856f07630eec1d844578cc60baa229c453091a115a282c447007a12043e687d110461f7c3d3881b07361414327521380c6497a8d9c48b08d91cc608f844702c612043a087990fa51c4633184728e0b01f48d98ffa842715a403181d9070a027c13292130e221c3c38287990fbe208c3dd876f0e620e8c109815f01d549be91d83a2a4d70e843dac0ed0e661ed28d9d26b236549b62b68592a4d741b4840838500c249aa928c2d508be49441d1526ba0c607642b482d524d608428d9c185209d1d9e8d98766a4d71dc43cc87bb24d3117c1d15267812e2902932c03d088e047c1cd81630f4a1cee410873aa4c70b6432745078a0e1404930c2d504211c963dc87250c9d497e921923b23a307648e8525785ae0b5492b9094a4bb166c2dc525b823e058a92cc5230a4a00aa92ac38505ba4874928d24b247748ec3dc524d8f4e208c2eb524788ce129a8eac25d01fd0e660d0804701b501f6846807d0731425e3b3909190421c7403f407d80fa425c83d86990a86424a847c6530a6117be02b924280fb141c280908f0bde418c02a807c8bdf424429985eea11f423c29f907aa12315b48ea48158f3220723f6c8230fda144a392c7df103519ee41088148baf1c7c03b4399a11a0e642eb867b00fe1c7c41187a720f600d484b83830736111434c90928cf719ec836407d80fa1c943ef876f041e09742b782672456424233dc67b212a01fc39287df0ede418c918c1d900aa47462b391d08e6f168c2e6407f80fa000403f467ba0c6015403e871f0e4a208c3ef87a70ede1e3483692590e6e01540ec82f904220a84285867a8e6f15243479097212611d421f907b070600d41cd45d787324234840838500ae418c0ec85690bae47542b6869520da424c913904f00fa1c9c39287990fbe1eec3b783a32496083c22c82d104ba48ac39b9090a457168c2f345d78bae41b28e0c56b0bcd175e840856900ae489c82792310ad2076402b838500f2474c38f87270e4a208c3cc87df0fda1eec3b7924b041e0b5c12e85d68bdf01cc1e085908baf42542b692470a4e17bc28985d72499258691585c888eb17cc35c863087334234847847520c641b402a807d0e3e1c9441187df0f4e1dbc1cc896105ae494484a496183b208442b3924121290e6692d805500fa1c7c41187a70e4a1f7c3b792550f1a0e64827896105ae425423591c092c301540ec821112c20be42b382a10cf642521ccc05500fa1c7c41187a70e4a1f7c3b792550e3a208439d878d05aa0be41508398a4b7015403e871f10461e9c39287df0ede49543c681d905a2084417c850b0ace0a8484a92510cf719ec83d525580aa19fc3449097212a495492cc2d105aa470492bc46b209d49560ec82110416158c12e90910da2040a929c7450ea1493e1198324a38315bc33c85f3249d19468e087a68c9b06940aa45098ca2142432652518d2a493e849907b201b00d4914439980a641ec1c1803507360e6433d843f088e0f9c84a9039201a11840238163023a06840aa467b806a)) (q (ReplayFast.packedGroup 6 0x4184835904d0da60b548458a8b0d2e499a241c09709060e74804845f1479120e2419031209641942bf87f720be44f49414483812e1cc481991bd00b6414c66285dd0d1e414484d909f04ca0b542418a33208e28d2398c05b012e41a48438730a0df15ac2a48592a0d341bc841505380d2414a825d04b20c940ce841869120d517768de867f0d221a2c2ae906b206641cc83b85750be6120c834867320e24a0c363826f0bb9414e203909922921a142ba90528bbb1e9440385dca0a715cc851504b8d224172824c447072d40f634c920495170bac8248a8aa077445c33e4ac188be2b0281ac573229140be02f8f188ee31e4c3a147318ee241f484e905120a640ec16e87308ee315743b8853924ae084481782dd20791dc6825907f206a0b742308770a10f016c5209087030e41f481d84471476114c349909ea10f15fc3fa85e9030e15746628f192096495c817508581360bb2369c07d04ca45b4835868f0d12421c844908b130a120c369908504fa298a844c05b223a42228ddd1bb24a941be92a85e90b01120e2f9869309053316837855d20d240cc662928324ae15d43d2867f0d1617a48398ffb0be60b4433c5099880e45242b99098a41714e434882108283050409551858a6e1a342be50798076487283ac5430735419e7fd923b0745402682684052011414e230909ca08f0dbc13e450d8a1a03b281bc2652309409602e920b208d402e348857e85db0bb40898aaaa013411c02d920b2099401e22f92029b3302a406d4cc5a0d240cc83791bd24ad3256662815f192926162b6869524a11cce546815f15a91c2628091a48a1b1ccc38442ed830a01f41769007203a405c1f19025203e117c6cc8187202a111c6d38daa85db01f40c282ed2526061c286805900fa414c83c900b206e0e0c01d809f07c6047c22383970f4a1c044bf89851b4f13046d1c44f093a0fd2286d04d080a36845538da703a2368a176c07d030a0bb48048059030e414c83c9083201640dc83583830076487429c8691013e047c3d2913d0e021fdc2868578a0ab111c5545009a0124144826904b0ab6101402e803b247a4872829c40508be3682824c45f08c24222176c18505da061c175904900b2414c84e906505ba4a5a829d05320d240cc83a905d070614e416e9054a0a7414c82f903120ce0e0c29c82d920ab1184932505385aa2fa404a8a82a0934144824904b20a6411c29c805b1019409680b82ed204a406416e846105d634b26d3c45d08fa414c82a86971b4d4a5e2308d2c8b031fd42bfc5810a0215fa94ac09f0e0d42162038405210946f68de90750d0a41ba40fc687103d4a4e0348828a52315ac2ca528f8ada1652946c4ed03751fc608f87f0a5170f540574f179e2a3c5c253485183b221447fd870f0edd4a261f191a4a50f15242ca527da24648da8ddd1bb246d49ce91b8539007a1fdc89e839aa4ab016c93e524b8aba083a91bc5390af548ce8c7922da47647ea90ec3e32331483635285f30d45482e2b4826521e343c48c751bf8a6e1a342c051bd8d121a4484e51ad86de0b9a05ec0bd00554646168867ca30b03b4905820ea2fb101c664516d80ba44768ff856904ca43c63dd927f041d20c639c800e905315bc1d948238ace46b2410c4af22f9207e2ae920c9037015490448198aba46fa40bc5350af520462ae91bc901b157491b47b18ac21ec23f8c06310351e9e03187a68fdf014493e47e780aa4922283c05f0a0d1f9603192548fbf0e1490e470580c61c123eec1d722d91f6e35391848fb31aac8c8419d831a06720d8c18f036107ae0eb81ea83df075c0f7419f831a067a0cdc18d03350e561c18394872f0e0c1cb47d785e243c20d9c18f036506be0c781ae835b063c0d6420b83b2082a1d1c3850745083e0ec820e841b076410646cf8d521b3a365c6a90d951b2635486c88f471a9c88e46b58d4e1ad21cfc385073d1ade35386b68d9b1aa436644758d2611d23acc7a30eb11d363d1874c8f231f9c3c847998fce1f9239ac7990e691c9e3cc87268e1f1f7c38747d18fbe1f423dcc7df0f711efe40887be8f07207c3c1477f90521dfa3b9c8290ee51e4e41887928fab203440c4229902e08a23e5c8170f950a4641182908e17208c385472b90461caa1e8c82107a11c0641087008a271fc428947bd8fde144a244c7dd09111e563ec84888f271f5424447918fb612223bfc7d709110f463de83d0860b1e5418247758f260c123b9c79106090a463bf829084531dd4114470b8ee608a2007c70b001d1c26384800e8e031c04007470f8e1e003a902c6b90a9e48b28ffc56900c610141d04b8180ba2e028fdc06324950bb61c582eca3b70e2c8fd51cd8d5e476a0f6c54103d9463e03191cca317064c8c75179871a45e2361c6ab0d8546262709188a2ff1ab48bf412b832a04aa2ffc6af0bfd08d60f082348db31ab436c46dd8d5a1b7236fc6ad0dbd0f661c683d8835306440d4420983be0822103c1df040d080e0ef8202840b077c10245ad8d6216b2360c6ab0d811afe35586be8d7b1aac35e43b387160eca14fc1e3053d10f61c7843c8403077c10041bb832606ea362c6ab0d891e8619d87a0a20f15d4939507b86e6462a071c6ad01c541b62639106a0c701740319018a09f0c6418982e685f710c4236407d85f6061403e47ff82ca00aa281c5030bb5) (ReplayFast.packedGroup 6 0x15342c9503983ae401485580550b0300c48fb8651212906e60eb900503724114018902b215615a43ca85811036097481c8023253d40e681590ab0ad2075c802805503724114018807b0e3a468c1d184590bd247ec16885810f2a06d40bf42bf889641d20dcd03921aa153484d856b0f2a075c80290ab00aa012c103858105720afc0dc871d210e01ea2d5c45905a2419a0dcc123213640ac855856903ae401402a8fe31fbe17a48d191fb041e0e8c168825d08b205fc0dc83250b56179a81cd02b215615a43ca81d7200a01547f18fdf216e160494e9045006201ec40d871f0e3a485c12e913d0bd2468c3fe903923f60e8c1688459230a43649508023225206e40bf52a1a0564a7e0da8104a253004c0559129040d4a760eb9005240643643468537210e486a3cac1d7200a40ac03690cd215615a4035905b24a201fa1e7d13d00aa076401a85390e0e0e6c8d283cf0962104c38a8794a4a31c74846d1a3151519362ae8691232d02f6023864d02aa442c05e502ba16e075c802902b00a242ac928908d20b549460c09250a537027c105929981d64a5e0ac8706a4fb1c9c03f525183ae40148158051208a00c403a871f227a494428090c524cf00c41d75251a056075c802805121564114018923d80ea1c742f4924883d70aa40f5522f8a964182911c181208948762fb829ea40b151c8625061a0c246aa326c0470c99233e0eb900500fe485c46750398a66154c81c90c4a407012c2a982c3040d475629d8038a2f302a48bc51bd8ef60a1a86bc55b006614ec86b42358b5608d28ddc5270a2e18da8dcc02f2353014403c516180aa42628a2c07b0e3e457c01c512387b6469288ec57b21e31ff486dd21700fd435e90c857aa067155c201903287d70e6c8d284b1085e0fac3df8794a147044407e509b83ae401484d909f80aa42aa84ec547075d426e0eb9005210e435c0eb900500f21c742f490ab2133158c917508b834204248fa508988b24522843c035218941ce1559072a10b152c34c8590a107075c03a9004a0ff0f6c83ec5472349417e2b7905ea0e715140f750718a8e4a22835c14d059141a61e985aca0cb0a4c17447898f120be2830c69921b5417e1db91daa0a74574867905187c6331281cd03921b141260179048a09b158402b802f080646e2824c0512091412e3938076a09346dc5c050478e5202ea819d223074100e601c8241233940c601e82a903dd40be02f82d51ff540962a98206a04700fc0f7916123f1084e149836f05d1075e0eb80970425407e14387f90afd4076245847083af075c602501b8686442280bc0cf07ed40560a690ec95b705a409541d78426075c850821521aa42dc34890ab0afe1fd42f4925515b53c662a6820495b7043481548cf8ffa15fc34890b6908f457c3fb857a83af084c08690170426044c815805903ae0794109901304aa00e4120809f030e411408f8095216e0aa44679022907f00fc2a383af05521ebc38981ee875f111c1cd4213830a416c109902b00b220fc8668069075e43541dd88292156116413290b705aa082c3b691fd24b6407a1d7d0b70d2243142bf87f7227a0eba41fd05b042640ac8558059108d0ebe941901e8427084c809804120b601941d7809d2156017c41f90cd108f117c2b483a30f7649fc38290b6907f0eec862901521a91e1e14c82e88b03416c1ce845f08e6309a1d7c2132026416c2c090ab075e42843c390cd0776431486a855d20351e1e02f80a700ca117c2b483a30f7649fc56d45818426404c85b80650082029c82d85810cfe1a4434790d521b2152c855805f05aa211c3b691fd0b22148c292856f0056433408e845f02c51606032905b075e029c2c087870bd220fc855805f108f47541054581a142160441fc2d52155160617c82a9203d0ebe10a90b72156435402f855d1e321a442f487f5232e4312109d05b042640ac2c0883f075e02c48508255048229321d7c187208a42dc10a90ab21aa157480e9203075e4332421c547233a44cc1cd483f80ca02c404e8045214209541208bc28b0302c42c090cd0772431486783f707c62ada2c0d05b01360e7422f84731479084e423905b030e411408f8037216e026c04f80590b0243541dd90cd042642aa2c0c6911086160441f8700908f211c80f48518626095a423c03720b6047c04f8059216e211c850804510a2027403490cd203a42aa428d0b720b6085485582eb21aa0b542ae8850908f00dc05881e503ae09041548255108e408e8d481ea8f9f2a2c22f87b78f9e1eda80fc18720892fb617582d517d940762b48185030e42dc82d90072089406e01f853b0af61fdc89e915f234a46741ed82372429405e0c2905aa02b157491b87f70fea44f42f49283208a060c85b902f20b50ff62ae91ba87ef0fdc24783fc8a0b117c2b282d90a0940262b4806304ce100c8784cc5807a412256dd1d5041d2b5e56b8adb08f22b3a560d27d20f110ee21d85fb02552a2e03090808f6b184429845058d12141202ec05d170209a43da473185364732369c2330a61120e891857885db120c0c2901720320bb4369901f0ad2418c22f83a30f7649fc382901a8da70eec811901d0aba48dc3fb913d2506061c80a45dd8a7e027c01d8245017645148d2448385da01f404b818509061014560902489070bb403e9085030a061c24183bb012e))) (q (q (ReplayFast.packedGroup 6 0x4bf612082451e3d4916922826904ca3d1a922c4a50936124c2508e8f04ce3aa28cdc19703260412454cf3304ca3a5a1efc3df094a065424981971152090c1228e5b03be00ac1fd919b11fa26b28cdc245071639ac7338e5f2336018c2b487c31c2a482601a8906a33714a42918909863e0c548cd4907832e064c082825d241122a6186831f04ae0f7c24984a507f622a48908903022223f2482c35706f9240e0ca81971206241401548fd91fa0f941f08e6691fb39bc1f38f769157043489048a9863e065418a8197032609d497a88ab0056241c45488fd120522ae0c98909120a22ac47ec0e91d2e0f9c72847c3821e4482258c31f062a179c13a842f822244821efc195032e39dc1ef802b03be3c7c120830d063e095c48643df861a0c7c12b8f431cee17540cb819307163dfc7cf803b0ad2018c1ef8f1f0482151c8ce842f0eb50f7e7a1838b1f3e018c2b48f7f0076146c0cb8193040a0f7c7e182151c7a01e438e842f8bd24924209c20f248a3a921efcf4307163e7c03185691efe00ec709831f0316064418a853925fa1eb43dc839b234a41e41d083a309620f7c21784d90efe1f0c20980e504ca09d444580b911f94bf62b487fd0af54bee08780faa5f315dc10f52f780ae01e297ac195032e23f447d802aa5e7090c72d47d989860d1c3ec47b788ba1edc92152f18172067a977c14d03112ab623f8aaca5db2b34975c47f15b94ba61c7838b08dd4b9e2a7844ca5cb12b488186b6a5c713ac331817b08e14b8635892df8b52129a96ec1e104e94b6e26a86a9031a12bc3bf52d98862113a961c2c325854b5e118827aa5ab18643158530a5a70f241e0856f2291404e1af9012a5a344ec27952cf81a606a2966c49d092e11c2965c4d509ae2e521b5c36b06f21bf2964c34d0d814b1e8bc84a6a557132c95552c5828a0b2a961c55304114ade1bb827d8cb613a436e427984fa0c4c13c4d038cde4ada670d2c31a060bd467052c385ee0bc469852c1828e113a95fd04f04ed4af61bb86dea57712b43d152b9887204aa95bc17505d14ad61b284e30d9942de09690b6a56708e415852b18bf61dd2877c0e521dd4abe32e86dc85670a2c17982b2a55b154c2a886c4a027135480952ab869a44fa3edc4b70fb54aa637792a78c421b02894c4db22514a9630087a0a5470d643655053905a414a950c3350c1a1ad294fc1f1052a0b128dac4bf0696139c3728373227e1b7436f85bd236902fe06480bea53b08ac1bb827aa52707c416240bf817e00aa932c1f1042d48be31e815705d540862719020a4470d2c37784bf0d8148160a6845083670d7426e815f0c8606cc17091e98f0a1d4a8dac57122f544ae21a812aa25318fc365511189c203a40d950d98aa2081a86ac33b097616bc35b50cf8d72094a866c1f1058d4316218846ea16f180416450ab819e095a3aac755082540ee2b8903aa1430d94365909fa1ce06c284dc5710ce51f1626f83cd0f89421e05885af04ad420e2ec86cca0eb20cc41387a28f8b1b343e28412a0cf0c6412950618862113282dc4b30c0e1ad2829c6070f41411688886b4a0731e4441c502b8c921b2a810c35f2027190436550058aea4a12101c55304053f8e1ec84a69fc3094411785c89fbf153c3198fdd8a4e17223c4c1570c7a0ba2382c0550ad201ec8da83a28073151c01c45f5888e00f4895839a8a5f1534283c04504090eee1dd929284e741cc155878883af152c81c41a7807e41cc89992288247011c0aa8191034e129a05ed0b703ae401484d902b017a1c8c86690ab0ad209cc7ee908310361c7412e85e92346048a139c1d7210e40120dcc569041d048e38291fb0746048c82d40bda18a02f486681d7200a00d47ee902b210642ac85b871d0ad217a48d1902f041e3fec1d1905b04ba048e1688459037102f60eb9005006a09cc7ee909b0ad640ac1c5806d076e420c8a490cf0e3e1c7422c913d22be17a439d80bd2142141c82d81232026414c9114123a156077c0eb9005006a3f748158049014e00ac0918177208a04141d7825d0a02083a283d0b72156077c0eb9005006a0e0c7ee902b0a0e0b5493291a502c641141f1811d009647a480940bd83ae401401a922921b209cc05e858f0b1a40ac84d854720e207bc1d7839b20260a84822843f014e18dc023852f0bea445c01584e9024611c27eec1d7213e4012467d0f10afd1dd6092829e84e7233c86a41b9836a01ac810817e834b436c3b140bd83ae401485580550372428401980790e3e457c05e9013240a00e205ec0bd20561dd403680a7021203fa06ec55d0a7615ea05ec1d7200a426c81590ab00aa06e4850803300f21c742f4871f22be44f43ba806d07163f8c7ef825d04e609c41078501007246740f79013218a08dc15080a724ce46941cd904507b610fc02380e101ba06943b280bc8eeb4334830909b215615a40eb90050372428401980551fba3f8403c871f0e3a485c8af85e923461ff48ce81ef23f6083c545833105160d6c11187750f0a0b8417990730afa436491790d4a0c306e4850853b21aa426c299854520c2436281cc56b0d32164a3cac4e70db91c8e0369280837306e4822920321b2075c80290ab00aa075c80290c5006a493491441b98f2a06e4866909b0ae6452422c81d7200a42ac02a8031218a40e486a807b088e1c8c89a84810cfe) (ReplayFast.packedGroup 6 0x178c02581f30bfe1b742278ecf0d72111c2e4841f14753e2e02b91b70bdd3a162b585e298e7107c43844b180ea168c2b584b098df0c7c18a81970326107c2f380fd04e923f623a80751c7245747128e331c52484c72488fd1c9931a612e919a988f3dcc789898b80ae435a02ec09f081e017247ec57124e911d623a8e2d18e6233a23ac07513161a4423a8e288d0b3d1c2b88f4e88eb01d44c5807f006a1a1434585390e3e485c89e87fd073649dc23d84750aaa157429c88fc88eb485c3fe9277006a14e438f913d073610fc23a871d23463114623888a88eb3fa47f684751fc9311e2b985a3242e1ff493b871d0bd21c7c89e853911fa1fbc02a820f04ba466c2f28eb10da23ab2622c0570745262e29c81950322262c2be92570fee1ff489e915f242e01fc70a8e1d007600e41cd92291c4610fc722804b16530b0c0aa498b8aaa155c2ac8b290e3e311403f898a965344f45944c4580fe3902594c55d0ab2155c2aa853911fa39044c5ce4924ea393247ec035201a46941cd83db087e23f47f28fef24ea3fca47ec54f11fa3fa48488ff691fb11d47a9488b9f563ebc23a8fa6908f117c4c74767832a065c4c5898f00551d7e0fe82508eb706540cb852d23dd15060ca819724b10f7e2238c0c859b117438241ed87c6293a03ac07507be07b471e80431da6011478f92f31efe00b4223884283db01d4186831f04ae0f7c7bf8e77005a07b478f804b059a3f0c2a08c451e85150603a830d063e095c1ef8f7f005a39dc0f68f1f00960b347e18ed31d4a01442c042cd80fe1c7c38e913d0bd206941668f9f1e86104e0cb81930ad21f9c20942cd9da63dfc0c884930942113c662844707c63edc1db8c6901722ca20f6c0390ec6485c03c81a580aa3d0a03ac3df061a0c7c12b84a509261d6c03a81a5048a0b341fd8541011a1d7c8de81ed11fa293a0f6c3bd07723dec0f68f728ebf09141f38a4e8a83124c25283fb034a09142a088fd2615150608c842683db15042ad81ec8177027c05d41ed908e07b2166c3df0eb601d4186831f04ae0694166842f1c32177471642cd848a0c3418f8257094a124c1fc8e3707ca31c20d2c02d094a124c70a804500860fec73392f31cb639540d28e73059a1d7c47e8e551cce124c250844f088e31ba3afc56b077a421474242cd9caa396c733830d09260c6c2508e7f059a11543b341a58fba1d8c3d6909480eb0f7c01680750ebe39cc29a888b034a311a445c02d0096399c72a90950efb49f43d7475f8eb601d43be8e6b0ae60f7c252849322ba0fe43af804b1cce23f472a914925b2111c6e3475f80ea0f7c01692f31cb61504623875f0ec61dec90b828704ba466c445477d80ea0f7c016805700f21c7c89e915f0efa396c2a08c468efb012c3be4c47a5e6467472d4bc580ae3b6c72f4075861a0c7c12b8075178a311a76dc569120d2f16252849307f63b6c2178245178a3a5a76dc5dd1ef646e490b87fd0afe31ce3488f56988f23f4252849307f20c3418f82571879311602a855d120d30f61228c7095ff015c02a8f3680eb09141ef802d061a0c7c12b84a50926128461e925d009615340fb83fb18e62bfc1f38f571e66015403a871d0bd247447c585f30d2a113c31b4aff988a2bfc75e8ec300aa311a57fc19115fe124c25092fc98e7124c25283fb061a064425086c508aa4c1c6228aff18e631bc30681371db54c1e1f38f571f0e3b0c1568c48a4bb01cc10b4c478a7e49348d24c3d848a0c3418f8257179517761f385dc978b0f9c638476788960abc623475b863e1d6c12e83df061a095c3b3802d178a497470a80451cce4bcc72d853f1879497612282870ef220048af925d03da46f671680451e252f1625284931cf6390412283fb1f060f9c98547678eb609745e28766987b46748de875e978b1d6c1ef804b04ba01fc38f8721227a1dec14382450efb399c72a853f24cd1d9e979828721b61df23adc767178a1d6c71183df260e4bcc0cb819300fe1c843bd8c3d020a3a323adc75b07be1d9c983859b25e615040f6875f100616e41f2877b187a0a1c133819703263a3c79d9161822203ea3adcbc507be1d9c98392f3005a396c70a8541233a1d6c2f491611cbd2f16186831f04ae0f7c3b3930725e62f1472d85410b3600b48ce875f100616e447e92fb1ca209a40478bbea5f7065c0c992fa978b124c25283df07f60c3418f82570ece4c1c2cd92f3032e064c5e2854103da1d7c401877b24ba16e447e8c3d25f63a5a61ec269050d2f160cb81931e260f9c61e8bc504d2022c07d8e8ca617022452753079e46150473d81ed0ec61eb49835309820a3aa2983ce7b005a3e0c981c3e723491d9e1ef830d063e095c25281910926128402583fb0ece3e0c73d8ed707ce091457f8bc503ee311497ec137089e31ba3b3c3df008a00b497e8245260638b479982670ac601541438767041d4c168788816a6070f9c29f8805a4ba201497fc7ad23494bf6022802d1c2a397c0cb819304ce158c02a820f0ede485c082888ba35239421efc31f032a0c540cb83df25fe077c01592fd1116091473d8e5f04ee4c0613389309117124c25283fb063e064418a8e771faa09dc7a18267124602e444552fd861a0c7c12b83df062a09dc97e52ff87be0c3418f8257062a09dc97992fda5ea065c0c9810524894bce97e92f31ced)) (q (ReplayFast.packedGroup 6 0x457c7dd85a30bce15ac2a08fb3008a475403e4283863e0c5408682748167448479d8e6f00720c7c0ca830d062a065c13a8e9f04ca212c424802b008a094403e8241148d00e618f8315032e064c21783df00723e5c0598fbb04ee3cec082826702363a7c2078a62816701d42d18475085e0f7c059856b0bce00e471b8f9700ae31bc18f831504ea3b6c79d40398a0631bc01c83df0e0e1c841f182831cd51c867b98057080a3a5c76d8f328e0f10bc1ef83c11b49140e01c8e1507c638b201cc07508ea10bc1ef80b3094a124c01c8e150e0e388c1fa8e2d0a0649040ef8195032e26b401581f31821140e719803b032e064c72084030ac2017467f8e190f921f1c082913d100e097428191a48e0f0c3418f81e504a200e470a824100ea11d421783df01663fcc7198e4108064684636403987be00e4735805718de399c03c871f227a469428091d3050710145e28e50807311d421783df016601d4252831f061a124c017828303ca00e412883f51ee649048268f82850710bc23a83df016601d4252831f061a126c24984a10506094478b904d1fed0a0e4bf802f085e01d423a83df0166129424983f512861c1c79b8f5b00aa01e438f871d0e421cac2f4877b017642641414943805e015c8db8057094a10bc24983f512fe00bc23a83df016601d45938079209a1c7c390872b0ef602ec828828383be06540cb90490b4615ac92085e703e607c412e802b12860a0c4c082f70b1e26ba828c4a5085e124c1fa8197032628e4900811a964f00bc5935049894a0c7c24d8315092612840cb819304ee4c2267fc40308352c9e02b8f2f23fe15a44838e9292ff01fc38e85e90e3e10bc03a847507be02cc4bf8cff164d3fde7918ff3a342490267fd04d227a08dc01784a50936124c25083f524823e0c8d2850123a6101475489071e8d2c9e11b84a509260fd49208fa321323cda4bfc3df15fd1c1e1e08bfc816712940ca81910926065c7398e391f663e6c017838500ae3fcc67f82411e36077c1fa83c31ef62c9c4bf8981016600ac0258ecf0bae04c689e870702620e5a67fce731c723ecc7cd8ff300ae00bc25281950322124c0cb8ff71e36077c1fa83c31ef62c9c63389810056012c0fe8ecf19fe04dc03b8651072d3fde7f98057005e01e48a2871f0a021cac05d8ea1120e3cfa7f9c3e31ef53fbe8d085cc98d318442ff44b189fe0e040ea43df885e31a471b8e15096201d42a4838b094a065424984a1032e3fbc2d18ff303be00ac1fa8e2d009617341f18e1d03e6113c1ef4ff380ea12c47f785a3085e1524252831f061a124c12883f50b993fbe6348e25085e0c7c18a82771c82099c73fce371c2a129424983f51c5a0f8c6604c69885e12c42b780750a920e2c252831f032a0c34249819718d2397c02a83f518de399c03c871f0e3a44f42f490991cf6168c2e685c904a2077c914802b0a6239fc0f9861120dd31a621784b10ade01d42a4838b094a0c7c0ca830d09260c6c250819707ea31a42d185cd0b9209440ef802b0a6207cc83786110bfe1a5c3604c69805e0e2c0ca819718d2077c015804b1fde015403c871f0e3a44f42f490991f763e0c8288ed69fdf31a40cb81950716077c015804b1e763ccc75e83e300fe1c7c89e8cc498d300bc6348f3b1e663c3401cc039226641c2634c02f00aa01e438f871d22be17a484c8f2300723e0a258c42f08ea39cc71c8fb31e7e3dec02a802f07c601e438f871d227a17a48d285010fce083c6348ea0885f11d4258842f1ce63f1c71c802f1e7e01544c2d207213110be217831f09620c5413d9245130a2f627f6ce5f1e8e3cdc02e8e8e930b12c4217831f062a09ec0cb8195061a261412881df03e600ac92289309f5f09dc8cd4c6f805e00d4733498589620c7c18a8985085e09ea4c2c4b1130a31bc8cd8faf039e491452f4faf930a12c46378cb91aa60a046354c6f883e31bc7d74fe594ce2a747e8c28114a93ebe18f831504f649145334eaba29e172a4c2c9851f5e12c418f831504ee3aac7e8924519713aae1db919b00fe1c7c89e8eab1cce403473f4eab9d5640347c18f7320923a5a755cfa71fca41247554fe9842e16524c2c1970326428c18f84b1062a09ec4c28ea7a48a2f624c2cea709620c5424d80750b9e1ae436f8197032a15242e685290a5600ac29384930b1e3fa44c28217009607dc96c86369fd30c5475383b700ea065c0ca85490b9a14a4295802b09360c6c250819308da0b9c10b817f00960622753c0750b9e1ae40cb81950a921734294852b005600b428f85910d2a3a9a7e8c11115553a9e7d784b1063e0c540cb819304ee45847f68fe91e8e3a9c2b38fd09fdb3d4c2b18eb11fa3014491e4faf8962390470a831f062a389413b85632336386404f805b206e103c8ae8e3298df107c89045eb8bd6083a39bd2ff0ec512c603a85a309623ebc2a487370b9615ac186849b062a124c2f18c6f0b221b8c36086950db93ebe03a84b108ea39cc71c8f7b005e3ebc78d8547228a015479f4faf9c723ebc2aa8573214e3cfc03c871d120e23f27d7c5a30aa21cdc79f8c6f00aa4a0403c8f9b0e3a10bc2b488fd8bd21f9c75044b180ea11d418f830d04a223f42588e73005e3ebc2b892751fa13ebe0cb81951ef615440ef85a309360c54249831b09423f347c58f9b071615cc940802b0a62) (q (ReplayFast.packedGroup 6 0x1241294385806a015c9264131817a3edc0ca8191032e064c490915d0a063e7c71e838500ae01d47bf8035022e4484752842707b6215403c8857141a288438f804701ce04c47694921817a3edc01c8117154d140e281807511f704543b4c0410139140e18f830d0322065c10a803904a6045402080d8817b140c78f8f7f0a8e00fc20b8493094a0fcc3b48ea5017a39dc0c8819711f638f4028807911ba1c7c11b913d01c2011c9338ed291f70c7c1868191032e010412980e091bb151c01f91c3233917ae2f5919c8ed3140c05e8e77082e0c7c1868253021212940c8849307e6037a281c0bd1cee105c25281950926065c0ef80491e861da40158f7f07e60e2c8ee8f9f00c615a42818107241238f2281c0bd1cee065c02481950ed2077c015838b1f3e3d0c18f83151d4a09d428147698ed223ec77e47698ed23e7c7a1831f062a055c4908ea5080a09d446e91c49243019471e8f430ed23e7c2b4804f017a39dc0c9807f0e3a17a4107825d1207042408048fb8ed23e7c7a1806b22da3a9246ec31f062a0394202826500e209d40418cb28ed3013c7a1806900da01bc71e8ea51dfa3dfc01a826500f21c742f4820b05aa3d9205ecf4311ba38f405e8ea5016201d402a806d00d61da246ec0bd1d4a02c4032807487bf06540cb83de817b02c405e8e3d11ba10147cf806900e923767a180e5082e129424980b107f20c7c1868191062a095c13a8265161632fc05c8c3e91a7004403a40bd813e01447a180bd1dfa00bc8dc871d04ca03aa05ecf43005e01448dc871f0e3a44f446985e91ff60b4405e48d38a024a247bf40bd8e3a468c0288195032647fc7cf806f02fe11ac05e91d11ec903ae0ec872f0bd2083c10580eb0a16056438048cd84ca2982455c4e3036122a6036919a91133eec84c8f3a910b3e8c42ecf0101163d1a41fc4bb06761ada418c15f0c923c1a403d0eb06f91f363e18407080a3e8a3e4c4bb0d6d1f0e252849b0926128474f8ea908063a6a3d6c191032607523b4cf431dfa3e7c3e68f648ecf49d48bd43ad80720eb470c806d1c6638940358e2109360c5418d84a11c520b9416a846f08be34fa3adc26719351cde133926f213110be0888100875b00e42178e3300de0c54072831f04ea389413283ad1c42389418a831b1c520b9416a8bce827320c409c43ad9c4a099418a80e5063e09d470a830d075a095c71e824518811cae2038a62875b10bc719821f1c4a099418a80e5063e09d41d683b71cfd0eb610f8549085e38cc2b7803900de16442b7849b09420eb4726869708e11c162b9922a885f38940728039062a0c7c13a85691c2a027c0279249206e1dbc20787b91c82490c72481030da23932049c65b08d9022e22f8704807300e4045809b0e55022e03a80390e560c3418f808b04a207cc2a081f503be1d6c21785bf0a620e2c0f8819109360c5418d84a1032606140c3914b05ca11bc4c48891116625044aa8767026e057c75a408b8072022c0498045032a065c08c885681271cdc01c808b085e065425081970232215c5268043012609048a590551d711cde01c8e5b1cce061c731883f1ca910be01c872b011e06540cb842f0a361474015442f832e0654217802b00ea00e4045831f062a1cdc13b92fb248a247a39bc541063e0c543e18275245510be03a831f061a077c295842e8e57022c01c831f061a1cac0ef8251119a1cdc12087c31cbe0c5496e8e5104ca234a39bc191110a077c72d80b911c2210420f88dc8e570c3418f80390e560114128808b0e6e010c08c87691caa090451847698942124c021844f008a1da40498447012230023b4c30d03220c6c5e38af3026e0b145e04737808601140398493094246f475c8119089e111c51d472b832a065c477802a8e0f117c4e040b38e6e4672049c7691ccd022e04591210116043401c408b863e1c1c0598075062a09d4049808b248a07b4141872b23aa1d8c3d6907911511cae75082651e7d0a0e78682651d1907b62d191c08117024c18a831f04ea0c3438382510322022c47d888901724684490408b81660c5418f827503da00e425281950926065c1fa8283011600aa049c315063e09d40f680391cd6397c7288265012511d637186c081270e2c0ca819701161504015915b11a60264424408b811628cc0498a5e811702340458bd083db02cc01c831f032a0c540cb872b08ea09d40f68e5f1ca210141328bd3124a298c045802a83db0c5418f847504ea1294395830d0e0e0944059803909260fd43e483e3100e21741208c67011a07b242ecf0d20c63a342b48405013e09949354807832a065c0158903134209042028e8c8f933c4c74b8f33048210141328c3e8ef70c7c18a8fae8ed30904789472b8a520c3418f870704a201d428d8fee8e0f02cc01c8075094a0c7c0ca83150926065c0ef804507ea1504015828308ea09d4383872b24564912395c923124e0f8c390c4051d2d1c1e72f8e510a071014132892688eb22ac01c4283871600e47358f7307c62174086838b1e6e0c7c18a82751d36099449140b3807206540cb82831f2e0e2c05983df83be011401540b381663cec7378039063e0c3418a825100fa090408682751d3e09945df808b25e90a0e79d803901660a0c737803907be01d2217c2510b990f7e2b48063032e064c0828e9f013e492481b8769081e) (ReplayFast.packedGroup 6 0x4247ab8e97230a101491a472180ea06440cb87e701c2093c78945d78bae215c03a872100ae01e438f913d0eba0f6c8cc87e68ebb015c03c871f22be01d40c8819701c208dc12787dd11091c8603a8191032e3e5c1f881a50216038474d8237049e014478a80790eba1f722ebc8570bae01d425281910936124c2508197227a457c390919907b6038411b824f0fba215478b472180ea06440cb8c471ee6093c2ad80d923a60424390485780ea168c02488d310ae0f6c2eb913d2332311a469c049094a126c24984a1046e175c8af87dd1e2e221642a8f128baf2bfc2eb48578092011c42b871f00fd215e03a915f10ae3b0c789853b03de1734157854f1f0d215e89e807510aa3b1c15f8fa70a9e173242ac057104701e490b87fd108d1df6098877d10463e8c7b990f124ed208e02b855b23a601e490b87fd10463e0c423c55b246d208e03a840f080649dc4c588230092311a411c7e70322065c74b80db01c2042c127807c8fcf0fc47bb477d80ea06440cb8001005a00d40188f831ee6311c761824f258603847c383f10a6e40cc7bb470782164482342c24f01c110be02a8011005a241a206c21f07d504c601c804f081a1a140358131085e1c1c72f8f371dc600bc2ad925100f11c1e01c868502621034217806b009e1574383802f0efa3962383c039009e01e438e85e92496099c01c806b110910be01c804f1ce63cfc7e3802f130904c634280750b4600e4035840d009e04c42178e6b1e6e3bc401780790e3a17a4925921f04ba02f47d5442f8072013c206868500d601d42d187070262156c2178e591cbe1df69138e62885f064c01780790e3a17a48d1877d1dc6492c12e842e82633e6c7398f3f1df200bc2b487e500f23f3438e813101791c1e03a85a300721a14035840d0fce1c1c7cd8f3f1df21f9405e8fcc8e0f425c20686850fce01d42d1803900d648ac05e87071e6e3bc490f8faa8e0f00e4342806b009e1c1a3f3c03901e601cc1e38aaa8e0f1c1c01787e71e7e3be43f28fcc8fcf01e438e921723461ff42bf87e71dc6208c78347e78aaa2a2a383ce591cbe1f947414685881a1a143838f9a8f6f126c18a831b094217fc35c86dc8e0f39ac74d91b9242e1ff42bf86911eb51a1620686850e0d1df62ad8a8a8d0b156c01c804f00ea0c7c18a82750d0a00bc7288e5f0fde1ec43b78e7b0f72168c1d180bd08ba3a0a342c315063e09d401c804f00ea129424d8493094201e438e85e90d0a3a3c84c8ea91f163ab42b885eb1d611a1601c804f00f21c748d185e9062a0c7c13a8b8100ea49547f685a30bce3e2c34247078072013c7398ea1005e01e438e85e91e7e15a43f345eb8b461b442f245819d1a2e047914503881e474a26cc66f08ed1036039821f0819104e79f8f4724ee3cca206c039062a01b418f82751d4e0c5401c806d063e09d43828074881315cc2f343eb80920faa005c00b02c50fae2a8824f04090f7e089808100710f3e0088041007106961f891dc82b709bc2078123992a2d9a075c195032e14a4295802a817b15c42f3407581d602f47db81231c7a0ee47cf83bd1f863dfc03a8f1f0a8e056c89e87f707be47e20adc0eb017a3edc0918e3d07723e7c1de8fc31efe01d478f8547007e06540c8839b075e10fc769804302aa0a847b286912045048e7bf80751e3e00fc0d2807b02b63b4c03a8f1f1efe151c01f8323094a06540c8849b09421c7c89e915f073607bc21f82a102aa048c469415b80ea3c7c7bf8547007e1df41d7407582b60044024807482b73dfc07580bd1f6e056c7e183bd076e38f47cf803500ae01ec7a1871d0a0617a4209418b8d121eda0adc1df1efe03ac05e8fb7032a126c24984a1032e056c71e83b91f3e062c7ec844d088a0f3c043818300563bf49748706879f02f47db80eb02b638f40c58fd90d163dfc1dc8f9f0ab60f3a0c5c0eb017a3edc0ad8e3d07723e7c2ad8f7f1eca1a440c583cfa4ae3b4a0c5c09b2405056e7bf853903be06540c88197006a056c7cf838b0056013c2c08ed300f61c7c89e839b201a10fc5948fd882b7156c7bf853907d6056c8dc871d0bd21f9c7a1415b8162015c2ad8f7f006a0e0c05e8e1303163a9403c91d300721c7c38e921700d617a48d187fd1dfa3d0c6229277241e118c26c815b079d0fae02b8f7f006a02f47db8191032e064c73b83eb1d4a042c06d83db234a04047a187a50263097409843eb9efe02f4709818b00ae00d403c91d30e3e1c742068409227a468c1f58c4487bf1a447b240eb81d63dfa098c5e9041d03ae09883df1c7a00d40758f431c7a140c7cf40eb9e860f7c71e80350262013c05e8fb7063e0c54036806f1d4a09d477e826500f2297c38e811701d6027c73b4503809e15a40458efd00d648f475243df9e8604c418f849b062a1284032806900ce3a9413a8f9f1dfa11bc132845f196d0e1613282d52352471c105413180ea02f47db811702623f0c7bf8539070a3e7c9408fd507be00b428191a507b6109a281cf7f227a1fdc93b43df82623f0c1c28f9f25023f542ab838b1efe14e40ca8191032e150406c802b23b608dc7a181df1d4a3c7c02d826f007e17aa1c2c4271efe0f6c1ce81311f860c7c1868191093612840cb83851c7a010406c818504a63bf4237884707bd0e1629c8035070a4692213c31f061a06440cb80db01be))))) (q (q (q (ReplayFast.packedGroup 6 0x3d1c7dd8fa322da3aa2018d245063e0c5413b803081c304540d240318326040453187cd0f86103c7cb400183d601d4000831f032a0c540cb8031082603841c583b720be09d43829245123600ac027806f02620c5418f8275248a246448e831b00f21c7c38e85e90e5e03ac84c8e5f1d1e3b8c28182e5192503ae252849b0926128473d8f471d524a6c78040e180ea00040f5803108260e8c2a48f7301c200e4010801f009e01e438f871d227a17a479b90991f46168c2b585e30a62179c217825d0b921c1c10740e180ea06440cb83f1034a042c0708e9b049e01442028f1480630e8c018838503d601d40c881971e6e0154075824f1ee6038401a8f5b07b601e438f871d227a17a41cb91a523a210fc2a1888a81d700c41d18f3700aa0e140f58f15080a3dca018c3850ac600c4075805500a23a3a075c315071607ac18f8275032e06542b1802b03be03ac1c280010ade179c2b04563870a000403a81eb063e064418a8197009e01bc03682750b0249142b0824f01c20f6c2b1803500f21c7c38e913d0bd20e5c8d28685087e140481e820f1ea5158e7758f331f063d5c2b192268d0b00d48d285010a86083c7a545818ade48aa2b0c5810ac23ddc4448035240d16060c881971e463e0c01988dd00f208dc38f80e1227a41fa2b0c191032e158411b80e107b6160484c876b0ede1f2c90b841b00f2101c01a8e968b033c347998033249a41f22b0c7371e1a23747994385870a0e8c01c91a1009e007c010807500021524735802f00f21c742f48f3721323e8c2d1856b0b010e161d180390ac246840278073063e0c54037806d04ea046c63780790e3e1a1472f8e591ca20e14731468586360c5417281930d0a3ccc7718e8f07060f8c04f885b14464a5c54246858ec61a1477587211d111d8e7ab8e930e430f8c4664685862a0c6c16a838505ca3a5c1f18a848ac3013c7cb8e6f00de01b40178f3b1dea3a7c1c28f5e87470e8c63783a3006600d42b08f128b03178c2e4842f0a61158603a81eb074600d40c88197049e038406c87e71e6645b40848e96882700cc01a8191032e31bc78983f10d090e8e02b81eb00ea06440cb83a30e42104c1f881a50216038411b824f00f21c748d1858111ba3a5c5c08f8288271c841d1831f062a064c13b89030ac20e748e987c30f9a104c79d4721874601d400085490b4615ac39085cb046e093c3b180750ad6168c2f3825d00ae01e446e871d1e6617a40dc476380ae01e438e85e90bce09740dc8f0c8e4300042b580750b460e8c18f83150bce1c8413a475d846e0a1a390c07503d604240c8819701b6171c06c47098042473a217c5a3061a124c21743a3807201d400083a30e1201ac2b585a300ae01e438e91a30bd2179c2f1825d03723b8c3ef8f4f0da23d4a384c56b0b462422281c09f25310e8e02b80790e3a17a4281805700f21c748d185e9007201ac2b083a30e12426422f8ee28e1300e4035885c8ac315842b48f468a070e747f69245037107ae39081eb002200e400b801900ea00042a4870900223cdc0168f470ef615842818e8e8e4307ac008800100ea0154390877b248a1d7438e85e92132083c2b48fa28ebb00b403d4721802200e400b80190a921c262d1856b0a6210342d1801700320c3424985e3085f1d9c3db441380aa01e438e85e92346426444491ff1f4510362e480d50b9507ae000801122ba00040088039009200b4206807f0e3e44f48af81eb1eae427478741eb802200e40238049061a0c6c16284a10926113c016807503d63c4c15f8cc51e4e0f6c79586990d723f7a0f5c075082607ac83982371f0e40f47c844138a8e40c2206c011007201240238eb91d86151c765802d000201d40c8807f0e3e44f48af907d233a0f6c11b924101be004401c80471dae0c7c18a810904f63a1c134917c875f15bc008803900920edc10b92868263045c0d2400180023dec01a8f3f075e3e6c098856900aa01e421788fd0e3904c60008f3f00aa04c403980750826103478d43af80023cfc02a81311ef600d403a8191032e0ebc008806d08263a8403c8f1b0e3e1c74127913d0bd20384924870787b61c221d7c38b000204c40ca8197075e3c6c2ebc1df009200aa1d7c13100023cfc02a8f7b006a01e438f913d0a8e104c02383af1d9d104e7bd84058a8e00d40c8819700f2237438f8237227a448c07040dd863e0c54382870704e900c6084819323b1000603f8131080a012402380170062000490b87fd0bae037490b87fd0e3e44f41c580751e66104c75e85a30ae60afc91b8f4b0ab2153c7a785f30a61037690b87fd01b9175e7898f0d0a7215742bd4405806200041c58195032e10141ed85d70e4201e438f871d227a17a48cc8f131e66077c3f7802b00da3a5a390c195032e013c02a802b03be3c322ebc13100621014000838b00e6079410d872100f201442eb80788e430f6c38f9217227a1ff48cc80dd1e65175e0ca8197009e01540158e8f02122102202c001006204c40c8819701c2477411b84050fba1d8c90b807900aa01440848e8e880b01d40cb819101c2093c78680550aba01e438e92170bd21ff43f7924b246e1012018c13100e601d401a80330061101674b825d115100c62068f12800304c403a8191032e1df42eb8001005a00d401980311ee6156c3908c471d86093c96180d91f0e) (ReplayFast.packedGroup 6 0x7dc1654e5586ee178413b4e518c5a114a726c4df2105390647d883a9c7b05cc1d384729c7317ac71bd0e7035d1e262f58789035d38b6246849d07f532560a68295192938a60c283a303a938960f18960998b0d646624e23a56a43bc4554e1d8d6e44541fe4e19904e1d1425d83fd0d6e02c42d7901a9c2b209c3a2834309761c0c1fe86b70632421a709c1450cd9340e358822f064933fe1a181ff0c4a0b1a662c825105a330e2c088fa8fff05ac3ff4cbf80ca0272336c0d70cd932de0ff8625059532560b2912a98df055c9124c6d832a0a5487b4c2f89760cec617819c98cf162431286a095ff03e457f4c4783fa05241654c3fa152416416a90b4829f053c9674c2fa22a1e825e2cbc5185d068e0d180d7258d2f3e31882c8978b0bd45f74bc1863209da5dfc4c107e52e060ab818896cf0d0c18c82b904a12ca62c78f18964f02c41fe46d386320c2c18f86d296170c6418582c695ff03dc0154a6383f2291e04d8220947704f40154a338b1e1a92518c2970bfd283616382c9009608124d0c9df13c614c24c5c2970c2a45da4bfc65b24c1258614a802a92bf0d0c87b910b052e14c242dc4c110b611324a1d0e9036119b626481a88ccf19b433346d3a2161b4c192492786ae0d4c5c449258e1214c401380fe92470a5c19249218a32145433c491d864a442c1178530923701941d149198a8202f4071490989da0de437049078bc214c2333c6670a61240e117906891fb0d4c88148fb8e320df246ec7a1025a234e3008452919b0d5c0d848a98692035c12b488b8bbe41a2444c34901ae4422442c15f10bb13740d7485b893a0fca42bc14d08a521560fc82209097081402283c890871f9c1734823863209623f7c2b904b11f9e32b86610a611f960f882208fbf08ac12947dd8d5245d23e6c55d102d1f2e19792e480f7015403d47c38aae48e23ddc3731a051ede21892c08f63138c850477d868643323bdc03f10851cde02d924885230774148422983b608a2385c1db0e150f461c383d08e0b0cdc39b45eb89c61c12259c35f0bd510be1a3842e87fb0cec1fe413180d204c20dcc06303710afe25992a0807b00f415f406180c21f7a092c2bd02491d9e26592c88a5f0854297476386ca43a441784e30e0a06bc31e815708e11cde25c92f08e4312e41be910125e11c7e271882521d220bc0d8870784d24ad2382c3650d951c0e19d84bb0e8a209c0ce90b70f411a161a3814d0c5a0b222f5c4db2055175e27383730db9160627190e9105e06bc16c86ca8ac705b41754139813e00dc09c4561a2e61b2a2a3c36f04e9150627683790db9141624584950a07189c90244b1a30613ca241c16d06e20b92217c6210d7d104e1a19067058d1016197905a87fb12ec0cf43df8cb61a7a1e7c5c70d850ebe27086dd0db20d442ea875503610eb632c908e87470de49464385806a208a141c109244108460db8377020107ae019853b24350496092921c834b0154925417f8a724034345848282630ee447d4123832a065c2eb40e18b4603762b985e28167153c4b04075a4d2083a027c2d5042100c630f86c0800301d418f8315000200c40278e19016638dc06e80e11c6615bc712827504ca04c40918cb28263101c9158e4082470004018804f1c3238941328315063e09d40708e330716065418d8197032604c40bf81df005601bc1d38e2105ca048a0bfc00100620c54027831f04ea38647128265042e2f4a098ce191c4a099418a831f04ea0eb471684930942011c70e844f088e330a070c031000202cc71b804f1c3245b471240dd800200c471c804f1c3238b41fe8e248167013c18f831504ea02cc0008031009e386403a8e2504ca016c06e8e3303721dbc3dc87b1248639043818e4881bb38941d680dd1c5a39040988e39076e0382098c539103103861c58195032e15242b783af0056077c7f440b3806200041d68075002204c2027c00100620eb403a80b30022013c08581a4809f000401880b300da38cc0358e211c4a15a402780751c6e402484087e51c821eec724927f0ae206e412e85eb1c9902ce0008031075a064c8ec8001006204241d6403187be00c401c819323b200c401c83cf00ea0e140cb831f032a0c5413a80b305062124425802a816701d41e78031007203840cb819501660e2c436802a8063021c0188039010a28da018c3cf00ea126c25080e1070a00c42a0806900ca019c23782ed0167065c0c880d9046e47741ed80b303d500c603a83cf070a05fc0188219013902ce2a380b280630f3c8ee8075032e064406c85bf01c201a4032803082ff0f3c8ee8075032e064406c85c50b2a021403a83cf01c247740cb819101b217142c89285032a126c18a831b0942064c1d1802b080a1a5c23682e702fe10bc3758412885f064c0ca84a1093611b418a831b05ce05fc202819103aa1ba4209c1931182274c4af883113f51016186819109360c54249819309610e8e186819109360c542498193096201d40cb819101b247742e28591070a0654186849b062a124c18d84a103261a6434b844d058e11b4173815502fe25741d18ef11dc63c1c9098ee687470e8c16a82dd1ed90e8e79b8f331e5e3d3c2828ebc806324240184397819e17221c2c191032e093c06c41eb9ee63ddc799916d1d2d02ce01f80b281d7018c3d840318062129424d84930942)) (q (ReplayFast.packedGroup 6 0xd5c91ac4f322a606c2907d20f1aa9489e40381b0a4432d5417a8b5ea41f11fc6a74dc9895a12ac2548dc8a41328f423e8a409aef11f423c8d76979f0b242f98f0f179d388e41790e904560dbc7115207812a161410f52059fd2494c442401d803a00440aa4f978c263e5a829c4c320a545161ac8357176540de0c68137206e3fa25f7c19317de06ea7cdc4c3230e1b023e4c33b0e8a209c1fe87c901624512305c60b1f35480630086c0a3ff05c417551efa3b206a234ec5490a9e1a728f4c147035140961b683808f6f13143db4bfba09e151a5f7c12706492f865f78be105e22fea171c4c5089d049e17181268d7f409410385510d7d4146009905081fb004c00880fca3ab340c05e51d3853e0c928e8c5c30c3a1afa8e7c3c50855471e57f80bca14f08648538216a38b13a495e4127824e47028e1c1f7011e085a8e0c5fb053d46f614582e186ba0b828dcc4c3089901f6154807c84e3059c13851a98c4e41aa41ac15f106919b61a4866ca34313ac912502386de408a8cec28b1f35466e1a080308fe707643f9820ca2fb0cbc35b42df84be0b7a2fcc5750bf145d62a882189c730dbc1b284e323e238e417343cf86960f3a8b9cd41110a37ea8b6c34b0c221b0287ac34b06493fb67f690f4a2c713041fd51618aa217227cdc3331f363fa28afd06d0b8e1b443358903230d4576011801d01fd456e32d9224a29f0cfc1c051458b5e09522fbc5f70c6544ce3379224a24f0354128512386da1bac1c051139f8e1e72878c5fd08720a7a83fc34b0b8e3e1c836501b9f0e1afa6c3c369067e406a692c6411e1933d66928cf51a263392692cd251a2641fa692cd8705e63492877c29b05cd435e1b78e88a19b0dbc88d4e4186b2390285bd0950d99429e04d8590853b1abc14e8324a147149429585e2802b008c00a80daa14343a44178e2289bf136c26f8dd6a13f0ca4842509d8c3e41b2824d0f50f4204b482450979fd2445415f5095867642523f6c6050fd94256419883b11f73ebc47d4031898600c274fce9f1c15424637883809f3704dc7cd508f83e6035412a4e9f9d3e3352843c8250e860ccc87a82a70f4142161ac908385ee0df2840c79b105e44a2689c2f105ea344a83fc2f71a8541f611f878ea0e70eb4831c4c720c541c630f869ea0df17cc33a50638b82187435e4e7386e639ca3dac4c70d861b042dd85c10f690ad609b860b056941562b78530a0a7187c35e4e878dc63a1a828c01101fd3be61b88ef89e77151c13c83191e7541362c7821ea07b40f42a350498c0243b25e0c1ad02ae0bac8f886d1178140f618c91f09f5f0cec7d74271853247c2055c271015540de3a187470f1e1e0c959483586be192441a84b29d57153c75545638cba158a819c54d040d40c630991cca057061c1e45023a1d220bc3c483191c45406e1158fc710661d447114ffb82ea115a7fbc63d0d453fce300869e8c47188c30989069fdf01140c44fed855e1e827f4c333096a04dc0ce4fdf8f3a3f661a9837c9f8f0cec25d8745104e3f1a711c3651c4522161ae88849fab20943d14fc787fa444c35b4fc38ec61d0a7ddc4bb20ea40827dbc56d0cf93ece3a2819c9f5f1d1441390f51f4f0ab43d042e182be137417091e9035d3e8e2a586329f3f0da41c04f9ba24e0ad27cbc6230a613e1e12b8253009240927c1c049008e0b12786cf0d0f35241e2ef89069eff0b2402582c69ef70d7c2c087429ee7138c1b281ae9ecb0d942c048ab86ca22aa0a9c15322953d7e26083fb093a11527abcf2b008a0b127a9c4070d993ab67568f4f8a9a152c1654f4b8baa3d1e07282789e8710c48a54f3f8a9e172a720ce410d993cee36882e69e6f078413b4f3389d21b82797d2b506ca138c84f4f2b858a3c3c1024f278aa2172a364c5d50d913c8e358924e9e3f10c478dc4c108993c5e149848285b70d7c27185eb05b606ba491c6af12453c560238049059511d61a3862108e908d62609162815702ac11a49ab8c421b8c3b3414f89920d140a745998be6166431849a9935226ac01541518c4e13140a8478989c60d94874882f0f113c4e1b992ae9e1f0b142a982c882a305448764f0d905e17aa72cc1491cb13c1e27581ba9e0319741744efda1e61e8273dc2931cf53be6275817b03753bd62ba86749de30a4c3dd4eeb8916113a773c49f0922113a771c1f125893ad62b58eb49db744041be4ed780ca09d2769c17123e13b3e18c82bb04a539fe1a181fd1cfd3b2e29185290bc53a3e1a181fd1d1d38e631e81571c713b1e19d90f49d8710dc32a861514613af634c86f49c270d0c7094e3786ca138c71b92b49d130d947444e198676386275cc29305c9246e033891a9d2702c47494e1d867612ec70e4eb58ada1b82758c1c102013ab62c991ab0ada1b6a753c56d0ce93a9619d90f50e9a414a21ec43d094d3a8626e83650966057c71b4e9f8bb2376a74dc2b906493a5e09681889d271c5c1fe4e1586763852747c04104a13a261158275223603942ea8e8911553a360c382c49d13439c95a4e5f86ee397a743c65d0a813a0e22290b09cff03441284e7b82f60ba267fc4b707ca1ada421c29319fe210a73bc32f0d6939ce33786e09cdf18f42f54843852643e41b786b1108539ae3138e67829a0b2a411c34310460b12731c1f104a9397e2f085df12bd396e87e917a9cb3) (ReplayFast.packedGroup 6 0x3b94798831d062e0b94075881f0ff644d433d8499093e15642ba8f5108e2118416c809b1a5915662ac838b0d621abc0ef85311e6a154c7a6868d0bda3d4416c85f108c2193a2f6c6af0d5a19f422c85ec8ab30e2c35886af0d5a077c2aa85590a623d4479a85530cfa19d47a684590cfe17b622284808a6715cc2f640eb8fea1e9410a881f1ec63d042998f9d242608543fa881f1e821e942998f9d0ad2018c7e78683041e1dbc3dc85b908b203ac2b8876d1ef903ae7a0856900c6083c3b787b90b720c8418b82771f9203ac8048ea31f6a043c08081b508be3bea3b6c7a50d5e0c5c356831d0ce619f41728fd30d263f2c01e81831da11a0e10a8fcf1e821ac4356825d04ce41dc7e445678a7a11141f083948a6708547a086b10642128c1918499062e124424f81df07163df42b38fcf0bf214cc2a8855303ea11347e28fcb088a48a41ca803b07b60f8473a8fb5242a0ee413a8ea304ca32d22b3c2151efa0e0c1c58f411ec61ac435783170d5a0c740ef863d0ace0b5c173900b0a6214cc2a885531f8a3f2c34185f10fe63f243b6903f84ba17b23b6cf4105ae159c034820d0eda1f54844864e8fe7099c2cd87f2a0173d0416b8321062e15cc13b8fc904ce026c649481f903e211e35886ad108e3d6493b80dd1ed1211e1c586b109461abc19184990922077c42385f90a6215542b9900b1f0a3e3c343916ea01714e493b857d0d0e3faa423c5510aa6211c2ae91bf1e99211e40b91851fb5207e35886ad2016429482b825d108e207c81f909b8ae2178a40fc81f246e3dd240fc6af0d5a018c0dc876f0f7216e422c864d0afe207c33f909b1f1d211e7ae88471eb142962ad855d1e7141de2b885e4a0af1ab4081503f9e723cd47a886870c1d402e81f900b1ed140fe8b792770d223d6229bc5390a6e3e22807c05b04ca01d27fecadf0b6a2ada307c53923f1086e2b5821a8a8711142a1860e9d070ae43ba4e5f8aba15f246dc69523e501d62ae807491ab0c6413a48138d5a397a287c50f0b2d200e1a384bf25511ebe3ce877b8e8a209c41087a08ed70bd47ec439b806a14fc1cd4737868643dc68185e68e271cdc05d872d0ed5143e98a928e876311245ef41ef91b2236c17888d481bf1a5c85886952176037c7fe900d0f5e1c9c01a807b2149037e34a8697217642c42a18e830ada037c85a81ef201e0f8c1ca87a52346143c38990b300d20ec2389d0a50b7315a48e5450f88b20eec859845f030a415a0f7c6970d2a42c4020850f217242ec2dc9077007e48a43d787130a8607bc85d85b9207e41da2dcc21507d5143e34b80df216a1a5485d90b10a863a0c33f83e1072a1ea43d5880310264c5c2dc850f0c1e0a843bd9077042a40ca3bdc6970d2a3a0c858877b262f08dc121852f20ed037e98a856d077a037c2ca480587ce00ec40240df8d2e1a5474190b1042a41dc3bd82370486090485c900f07e204542e7876701bd1d863b081eea62b162c2c48c049d073a0c85d4ad789aa2b5c9515313897a1132988c49d091e11323b4c0d90ed140fe1578187207d4c3e1af92af89aa4aba986c4bd21d941ae149906aa617188495950738dc6414c2a085bb20e5466e378919aa6130ddc36d53078b060efa97fc4af142941a62dd9068a2530d9489452fd8652420a97dc333033939460a68e50a5831314960438580ae0e1297bc03325ed318e1968c62a3a30d2c8e844df89aa137a8f6c69323d9222e119888a9c9b0d8c726431f863e00042d7830d04ad2fb60ab8bec9db70cb476d429d832a0a7238fc3550e3d4bd619c86b4a5e712b425788a2a5e30cdc0cf471182ea1c42631c33718c54b964c7847913113b6e76d819e8e7f04f439f4baf89aa135c2688baea5bb135426b8a2ea22b44543ed51a78e8a0ff4058834304ae0c6438150e58e060ff418c90e499530d5c8d34c91992232bc7508ca8a59f1f8c27940d98036004406c5153a2a613ca964cc0108f2300a1d9c51507654b1e24e848f08a14b0e19b819ca5670d1c3624ad795ae20e2957c56109e54a8626a92a2a5370c4418382c6a503077c940529989961b1294bc3590fb94a367508ae698c70cec631528983fa0132833c0db03fa419c7c14141886a0502390c3370e414a1e12792c4a50b0cb40cf528183c2094a8f5c4ad095227322e8c5510ba13c5678a91ea95b716bc000473f88722b6a0b0c73f02c149fe25584a9156949f60ba8eb8a4eb152c2a682c69d9f12b42548d789aff19043248d7e974b296c536828115452cb625784ab09522cb25d0cba508fa11fc5d04ba5974a11e45d64e0586863b3a6fbc4ab095226926f5cdf708fa11fc6f54df79c0a11e46fb526f868e4b54362526b898e0fca21ec295063a0a5c21e526989920fca90dc68d2435499e0ef82168e37135c38d81aca4c307dc026525d819600aa0a0c295028149662a8850695b70a5456d52538c5e0b1a598c4ad095e12ac5984b37895a12ac55d491d8686247251dc4ad095e12a459b4043808628ea928c32d06560cbc583524f80d2011404e5153a2a606ba926c045197d492e0da81889aef07fc2a584129ae735dc6bf847f1ae549260b7846ea21701ac75c4961a21625841924ad78f3213ca556caad15512b2e2788ad708fa11fc56552458a421454318524380d601940c4523d977611fc5d34405880a0cbc881523989ae))) (q (q (ReplayFast.packedGroup 6 0x28045e9900d1eb12f4e045892509320e740ad849f0c7a11b44c2854d0e2611747b58a018d1230a24c2c54d01161ac435781df130924960ad854d01161ac435781df124a26162c1896391de14c2492c9251f1e15b43398f34924b1534045926d093e12442a68713089a022c7f8875b888a3082389c08b0d5e1aac9018ee70c6117767f392031db1103e76a92031fb50bbe7ca900d1fe9056e555811102b508066d285d91b7d056e08b808b0a9a4a4418b832104f6056c73e8e5304d2103c659415b811615349488317064209ec04e84a30932124424f820102b63aa47c285dd1fad0806017808b0a9a4a4418b832104f61ac4251849909221aac24f82010b2a3c9c1ed8555046e056c7a487131d51056e02e82ef1d2102760ad81190116056c02283bd249a0274033875a82b715340ad820101160fac35886ad1c2e258c20e841f1d0a153435883210d5e0c5c0ef8e4300ba386c4c282771249261635586ad0b061bd472749638a9a022c19083172522390c713870984ee0bbe1338bd082b7056c1778e3e82b715341ce808b0d620c843578499062e127c02283bd0a5e4a4408a924d013a019c13f87090ada056a3adc499073a022c2a6929106420c5c24f850f04fe056a08ac321061e0452177c54d073a022c24c8491093e38c429f82ef1c8e1d6c2c9856d089a11b472584450d0211746f4475b92c61d6c72549639c8e38c42a6839d0d621abc24c8491093e077c31e844d08da111422e8dab1382256e2c1853085df38c42a6808b0d5e1aac9018e1f1dce18c433f86951c9611742fa42018d621aac2e441d98116128c24883f507d60fca08ac11504ad056e23b8317063a0bbc24c81bb02b63b947818e8b04ca103c5e9415b82b63a4474a81d91d5d056e0ad8f311ea23d2423282d904d2325a0adc15b1ed23fac0ecc46517d904c63438f58823b0b5c5f9405b8716022c19084a3061e077c09880af04ae00ac39f82008087076415083830642128c08781151d4639d4057805b0056010c08e8ed1088e04e249cc1df0a9a247a3f9c1811d911e9602990928edb1ac43558f270b92093c1ed8e1700764662341c5ef1f1d19ee35786ad1de915ee3458f88848f15ec123807a81d73d0402a89851f91022e075808b043d19ce35786ad0ce619d422c82d10b55022e3d28499062e0c7424f81df0a9a247c04585850ada161c173846d061e0c5c356867b07021a0c3b68d331a5a18fc7fc476d8d5a0bd46ac8d7f1ff11a0e3568d311b8236d43248ff88cf71aac16ec6ad0dea074c37b420d99c2347c67682f31aa9022e0ef854d123e08343d2808b0d621abc29882dd1eea00d435786ad0cf61a0c34b8fb08cf73ce47d692310ede485c03d42dd89320c5c356831d093e0b74173876d0cf6163c4cf89550c9211b44c7467b8d5a19ec3f9868914011fce24c849f0c92190423689d68cf70c7418b82e709321ab424f846d0cf51db619083171ea21db413b93011fd50b7616e8491093e1fcc34b86950b1e11344c484451fe91fce35786ad0d0719cc0ba86748b5748b42dc42dd8d5e1ab479a856905ba3e3c2d586730cea116416891fb247631122d5c6971f290b7679a87f32461083634187a501d6077c71d854d05ba389c1908317063a15b42b582e71c9609dc1068e4285bb247c71a8e270d621abc29882dd1c9615a403186af0d5a1d6c33985ab0ce91d6e34b8e4e85bb389c35883170d5a0c7431e82e70eb60b7248fc6b10d5e0e2c82a49158d62128c191849909223e3c7ba838b0bf1207e2b7821e8fe71dbc3dc85ee8f4b03ac10f8f3106420c5c0ef854d0f4a161c2b582771ed2099c65c47a59e621ac419086af062e14c43b6827726023da23b6c6ad1d951d6e19083170d5a17541338277122a24e448f86410b1e27b2341c0eb25f1156635885338d5a037216ec5e31c85022e18e831705ca03ac24c849f03be087c2a68559011616142b5856f08ee0b747b78f511e121e9c7d642dd862e0c7417282dd0a660c8418b82770d5a3ce47d282d70eb514ce190831704ee1a0c77282d90a651a0e35682d70d063c0c3adc267193a325c31f8c9e8d070b5c299c4651a7d0b76190831704ee0c741728f311dd23d747b482dd08ca14ca045c1df063a0c5c17280eb043e15342ac86b10d5e022c298467b92d2256c31f896281170e2c18e831705ca19ec2c786831c563cc47748f5d01163d62341c499093e0e2c23b86831dca3ce47a8845d05b2256a341c38b0932127c23b86831e12484c779468387161ab416a896912b6258c31f8e4b1f5a3e3c045c035011519ee24c849f071611dc18e831705ca1ab44aa898f133e17b63248f6f1ea20b5478445598d621abc24c86ad0ada19f497485308a67099c64b420f990a33641408d8a841b0b5c3ad420b8d621ab429940eb842a083407585e91ec63d0410581851df5082e35886ad00be40bc16a90990aaa082c81f8fc8841b03ac2f486b1062e1ab418e881f0fee44f40c282e50ab2157492a820f0d5e1264356849f1dd23a2c032820d1e1217b4779846f00c619f484c85711e0517b635884a30646126424881df071615d42fc85510aa63bbc77f8f050ace3bdc1dc91da841b126424f863d05ae484c238820d1de6099c81a8f02841f017c817921f041e42647b48f6f04ba41da2acc18501d6468c7728559214a2a2c79c4559830a) (ReplayFast.packedGroup 6 0xec29a8051223a38c2028c003007614d440292770fea17a403d80511c2e042c1338e6082170694730407ba4ee1fdc89e80030aae00ec0458491093e0e6c9398e1f240611346104051a4ee1fdc89e808b00a24a0c2228e1f2406391a028c00324ee1fdc89e803523321ff490b805107b601ec27e842880f700d404582ef24064a0c03d8ebe80a3042c03d807900a23a42021c0071eea49dc3fb87fd227a485c0218e350f4a3bcc0bf8fa9007a1fca0bfc08b02fd010e0038f750116010c0bfd28324063b22021cf751f5200f40c38ec88077001c0218f751f42022c1c88e3524b208dc1f58e6d007605fc7ce85390d561ab41d083db23321ea489e872d0fee02ec74e810f1e72493472f841d0cfe1bd47d8439181160fac736803b02fe3e741d083db1e724664103c65100f505fe0bf8e351e721ac4356805500f61c742f490991d0a3e920bfc08b077a3012021c08b0d621abc0ef838b127205fc7be8fc507d6154473a853100763d042aa85731f92099c40d8e3b008a01a41dc924f0086081a0bfc6b10d5a03740bf418b87720464927417f82fe001c0458321062e077c7c08f850aa2245479a82770262099c4088bd100aa0ee4718417f908e1fdc89e808b02fe3f5c1f58e7d00764a0c91485dc82ff1fdc89e85390116155c60283b902fe15441d0876d07b600d48d2417f811638fc941817f081d000e35886ab03b20e440c582371ef2001c7cc89391f6a14e41c1838b01161ac42518323093212440ef83931f7e1a2c0018fbd0b36155c3e187f70fea20042db88eb0fd617c43028fc117c607fc2fc40038316077c35786b1000e3e641c585730a6207fc49c8fb507263efc345808b0afe1fdc001855d1e79000e7df8f79227a3ed429c838309221aac24f844d24521114001839518462f7c2d887ec8727001c7cc89391f6a0e2c7bc808b0d62128c3578323093212440ef8553240617e42988ecd0aaa3f047b0868724ad062e7bc80071f3224e47da853903b2062c73881b91f7215ec89e87f70f9a3cf20dcc6b10d5617420c5c08b009208142a983eb1f7207647df8f7909221aac24f844d088a30345e385b5184502760328045020e477c0de91d8800f0e4c003809d01161ac435781df0a9a06e40c58f8f0ada258a0dccf790d621abc46f85310ad63e142018bfe8317153404586b10d5e077c0c5808b000e1ab461b86410c7e16ac79a418b91de256c6194007813a076404581b90a6e0e4c2a6818b025a027404585b91dce1abc35586310c7219fc34a82a11f823d8422380068b7304b4248849f08aa3efc2258c208a6f0f846084393813a0e7404583bf180906e604e81d90d621aac0dc8391a2c23ee20dcc18b025a02741ce808b0d621abc0ef8ee70722154c2808447180223940dc4391831604b4773809d073a022c1c88577077e111c6004391831604b4773809d03b20e7404583910afa112c60083bf07420e4a1c8c08b07c6303422585371f95062e0458491093e062c901844d072115f60458fdb07d63a021c8c3910316027404592030eb63efa2bdc03b26050e8635886ab22c10e46045818b240602740ec86b10d560e841f083910a9a17241c9c54d01161ac435781df1fb60e4c298856b1e8a40247eb4393888a23921c8c3e307c2022c901857b18020e441c981870afa39947408e751c2e1a3402b92190c1d15f6045920307d63d9c7e28fdb243638fa2bdc09d073a0efa1d0c09d03b2022c1d08c0c8a6f3dac04588e30d621abc18b831d03be1534298856d05ce3d347f882d717d50e86045809d03b2238c5fe839d0d621abc24c849f03be0efc2a685310b0615b4609846d08f6303a1c2c08b07c20f8c17cced507d6395a0c5cec1013a0e74045830f0d560c740ef8ee70316154c2a68f0f1dba0efc492418b873a1ac43578499093e062c2368edf08ba1a244738c03185206e69838530831706e40c585691d7d06e67738ebf037216e476887b90ffa19320dcc6b10d5e15b4298867311ca1a542228edc83171abc35684591d7e018c0c583a124661ee416887fd0cfa19342b68ed083173b3435886ad0806426c76c409d8116062c2ad82f92406140433f809d0a72495c76081b91dbe1a4c77041b98f663afa04ecf59013a3bbc3d38f34813b0be42a9808b2406077c04e8ec5030a0e741e28e3100ae47dc38e91a303721a0a17cc18b0ab602741ce808b0d5e124435586ad093e077c2268537070a15ec7c4857d0fea1fec8d1916515163bbc2fa84491d8a060c1e28e31124a17bc62282a11f1e11647ac81b905f214548c845f59f12127c248844d01160c3c18e8c01078a060c76285f51eb10e160c583850ab61c4c22284471ed6391c76e86910306465c782908d0fe91c4e24f8491089a022c610418b813a0e7404584990922127c7be818b089a3f2c2228c01078a1c4c0c1846f1df6117c60f47139ec63f2c187831d1da217d616482ad17bd062e04e8f7d073a022c90185011dce3b442238c0103160f12280c5530e25062e33f8f7d1da2111c0c28efb08be1f3c28085f4800f1174003818a930b061c76841b9a34617a435886af0d5a237c60585310ae23cd47c2918f0bb206e2492cc09180218345ee480d85ce467a3d9c0631019056e7a0863d062e0c747b182e705ae2fc204ec15b124a02744c28499073a127c31e846d011611742f787b3227a)) (q (ReplayFast.packedGroup 6 0x163c04d83c480af022c01381a50976015c01e84f30fc603be3a288271d8e11243d0408b834a12ec267805709e61f8c3a288271d8e1e8422484cf034a12ec02b84f30fc6042c4e34057834a01cc0c1403d87160e3c26884d309aa26d404989bc804f0694039833b09760e340c18027007a0ff43a487450e9a1efc3f1882d09e620fc24384d30b5e0fa40178bbf1372416c4d9403d8162009c0d2807303061acc28d838d0a5a00f402b808b1346463431881d91365022e0d280730306009c058803d00ae0cec25d84d309e61f8c413883f20b616bc1fb80798216269202bc4bb135e26e41fb84d30b5e13cc89b883e807b27b40d28073030612ec1c5838f007a13cc23e84cf09ae01e201ec0b909761f8c41387a3104e20fc2d7890f234e252a013c1a500e6060c4ca84bb0d66009c01e808b0162015c20f86ff135a02e448789b7067e134c88484f312621f848749189038a2302045c1a500e6060c25d838b071e0ff43a287e309e6133c26b84d100f3134c02ec8b7249226d2017c4f3099e00bc4d74057834a01cc0c1833b097621dc42f84d309e61f8c3a288271d8e1e8482d812d0c02114c431403d834a12ec35985290a3616bc41f85c90dea20ac1f786ad0f3213cc26784d709a643f40c988b6805f0e2c1c784f308fa135c4d392491169009e0d2807303060cec25d8f911f2a009c87e84cf09e61f8c3a2882701163b1c1fe8037005e21dc82d8862805f0e2c85e85290a4604640888fff20520174863803d1f164322013c38b217a06940398183132a12ec0cc86b30a52148c013841f022e046408884cd20223ffc814802f00ae027c02e90c70bce097408587e300f213cc38e84d709a61cbc077402793da06940398183132a12ec0cc8019004e11f40bf810b09821f8c06d84f32022134c10383bd21861a448584207871642f47ff8057005e46dc1cf417f88fe218a039c17f09fa13e4039417fa1823de47bb817e83b3181c85f41a5834a26520dcc35906f9069620b838b03170f0404b8870830714a4291851b0a5a26820bfc4f709f643f2098c9d3023b11e44e34115938211f44e5410f936e10644d6410b8e8a209c46e8ec6820f13ac92440eb8e8a209c763844b0f4102761c784bd013a113c06ec601025a30ba04ec38f2625022e1c78745104e3b1c87d87a080f702c470e4075888a111c61740739f223e5427a90fc80d3168c2d3827a80b7145428f85cc807f151401f87610a8501562188eeb21890146316906a80871a4c2a786b923e500f636a85e280773dc43488fd2806b0cec881883e800f11bc33b4003807a001c49c803b000600d429a80431e6a015403a881904ba082c7c240438006010c01e40359efa3d0401a853f07c2081c8d2403d800e24e401d805b1f023f1401a85391e8a15741234007807601cc001841703b2001c0458f7501ba0f0c01e8fa107d639b41f18bfc807b001c7ba80dd0006105c01d80730786076404583e117f900ee001841703b2001c190830f03be00ec2a689391eea38d4297805b1f42095c1f0803d1f4a371404e8050807b1ac4357856b135a14c201dc007007600f471a4051880e3a7201ec0070116000c7ba8f9d00b63e8401e8e6d07c2105c0ec8113147100f68528ac08077000c20b81d90076014401e83a11c7d00f601e805b0d6214cc7eb405b8006105c0ec83a0807b000c20b81d9000e077c01e8f810aa206e448a82371e6a04c4133901e807b155c001808b0a72016c2bc87f7227a41e4941803d0afa480c17c403d8aae000c29c805b0af21fdc89e803d088a0e540c3838480b7000c20b81d90cfe140434583a11fb5014601d838b0006105c0ec808b0d620c84357831703be3f147be8e3b07d6154473a853107c63d042b98fc904ee099c658809714c100ee1c580030d621abc0ef803b00a2016c7be8fc90ae614c42a98fcb0ace1eac39c8185030e3bec7688f63055a497a02dc05b1f0a077c35786b1071615cc29885531f12022c248849f089a3cd47ac923f1dde060c7ac830f063a3b1478782ad0761016e021800280a30144001403b800600ec028ce3100870f8420b81d90116304201dc003082e076404581df008a00ec29b853500d20e2c18e849f0086014474c900f1e69014608380a723be00ac09d81850255010e2d78321061e095c73483e5187900ee0018f7d07c23df4001841703b2124424f803b0aa63f2c22684451b8d00ee001841703b2366c2ea808b062e212c7a0911b04ce3302001c007000600ec2d7804300f6016c7ce80511c75016e045854d127238d41de852f2522045402d8fa480f7010c003807b1f3a0376003808b062e0c747ae80dd01d615b42c18fad1e720b9c344811c81d7153404586b10d5e077c4b140dd8a9a022c35886af03be037446f853081bb3d7418b831d0ada3eb44068f3880f724e402185591efa00d40754043800e010c03d8f750ab23e1203dc043000601ec003808b0922127c06e8f5d0d2215fc3fb913d25063b249018fa9089a1d6a06ec6b10d5a014406e8e4280f701ec039857701160f14602407580aa01d203dc38b00061ac435781df00f615542988553119e1a2c3488f6a80f74c1401d405b808a17540458321062e32fc79c8e9d04fe09bc52f40518116062a021c003007616bc045804300a2011403483b9249e043c08a805b07660812028c0030aae) (q (ReplayFast.packedGroup 6 0x133a010c01913c6022c01e841d070a0be401041318032278c045803d112e11f4450410f8032278c26b808b007a14e41c5838f07d213a4237815721be43a43cd87e1021e04c40ec844b082e13cc9798e510805076600c89e3011600f429c899912aa155c4484131811613a400c89e30d5a1edc17783e323d613cc2438528821f00644f18539071e0e2c04584e908de055c86f90e90fc21d4c3c28751104e11b431e83e909ae04c408787b705de47ac223848709e504c600c89e30a720e3c1c5808b09d211bc0ab90df21d21f843cd83e909ae0d5c01e84af065a13cc1be841708963382087c539111a1f5c447408b8032278c08e8539071613d44fd808b021e04c44cc88b308fe081c4c487430f6e07644488385025a43820ecc131021e1edc0a682f903b1062e72690e7231104c6098810f011600644f1847d133104c64c7810f821e04c40458c73089504c600c89e3071e37dc96083c2821f00644f1853913f6047427a8131082e13cc3f090e9105e14fc29c801913c627ec08e84f50262105c27987e1105e4a843f4871921d2022c1c7810f21be045423092c113ae225c34481b8821f022c4fd811d021d04c6045844a821f230c31f88ba811700644f1811d09ea0e2c04587e10262043c257818a821f00644f1838d0952271c087838f258215721c6c13101161f8400c89e3023a13d41c5818b831613ca098c131081e2242098c08b0fc21d0c29c801913c6047427a84af065a009c0cf84f3133602c420b88590a520e441c6408b8032278c29c83bd004e0e2c4fd882f254218f4874856721be055c2398579011604c21dec38b0a7200644f189fb105e4a8431e90e90ace437c0ab8473021e15e41de889e8af311844ec43bd871614e400c89e313f620bc950863d21d2159c86f815708e604741de4567823a23022aec08b1145156638c8557865a1daa2aac6fd0fb1151637e83ce840f43a441790df040e4a8a2a1c4e70db114fe1c592a30c7a11cc0ab90df118106e619681b88a7310744bb453786ce419229ac3692235033606682508a6704b40ce452d8dce45fa28dc6f1085d0e1628d852d0709045608a847f08f2275a251d0a122710e361c683f509460fda280c3210a0114a64c184191301148e0848038894714a428d84a30b991406001825289f704b4058819a89f30d1c95344f7866e09140cf44f589aa135c46544d980060c841878252899f112c4ca44a3898e172a243c4170032278c01e844b8a46146c1c583c1077e164c04c8870888f25044cd82bf1311108619e8380823b06fc438403d807a274c08789f5011604720c5c417031510760e78870881f07244384403895e12a444a43ef8dc60f3a1f4c4e907160e3c1f443eb883213ca1f4c17509b10f961bc827c87c30f8444143e38322132487e43e1804e231a1e1c4af0956224a171c14705c50ef627782ee8773051c33643b3a1e624121c9c35907250b8e1c782e287630d340d443a1898e11d21cfc62107370d1c164439585260dcc78043938652420484242e185160bcc32182e087230e342e380cf22610e16229863305f30e3c261844e85df1aac0c884cb21f909fe880819c848f07c416541ad81ca06b2103c1570c7a11ca087c10f12ee009c0e5889e822f0cf4812410f840e043c08b8027110d043e00c838f1322009c087889125824b92103c207021e0e3c9608130840f00644c8811711d1043e013838b0e22043c44781c910a5043e01e8027040e043c45381c910fd081e013801911320724435410f840e043c1788941022e235a087c4d5095a0d4c197838b071a0e3c7ec87cb0f361e7c2d7882f0f324a8c279863d082e11b424583f3021d081e26a84ad007a0cbc1bd80270d6600641038e770c02091c7ec879b105e4a8c31e826f8df61a7a123c4ad065e009c10386b70b5e39dc30084d506a60e34123811711224b140de81f1116624042c085b50fc22604279841724d1091e44381c91089081e1c58711007a20944168719040e091c137899f022e23e2137c353105e0e3c26a8581254618f46258883039220f2123c82f21d20e2c388803d111e25a426a92a3037a18f445784730417055c86f42079fb20df41ac8968804325ec01089cd08fe27f44cd811711e9008601089fd034b189c42b40738c7a4a82010c38b08fa27643db814d00aa05bc0ba88a302ae231c4b3832d21be43ac3b5401983a2081c0d28019040e00843558072840f26541c583c101362112010c9f5004e073444f4019804200648ee803883b3266c0138890838b18e435241a5883a108442c418386d246c2076c80f0e6a03b20bfc119085503ae34980e2813b0dcc79d409389d2129a045c61f071e46e203cc18108a500f6274803c80e70e341c7807280eb135c1ae915280e713e427a84a680bb0a4c1a1929280af4454382402f83b607743b94027804e00bc4e3402780ea009a017c09d005e060a01ec38b071e024a017c1a5097600f402b802f004e1f8c3a2882701d63b1c1fe87a1107e04b405886010b5e3d7c4e34057804e015c3f18745104e0ff41f3883e80af069425d803d89e6133c26b84d109a60e2c1c7805c805f069425d8057005e13cc267803c80af009c3f180eb00f100f61c5838f09e6134426a89a7012626c2013c027034a01cc25d808b00ae042c3f1803d0305015e02b89c6807b00f427941178716) (ReplayFast.packedGroup 6 0x1820e3c3690456013c871833d00660ae4192812304e606840678ed70702071c27e91ce84e701b413a41c78456013c871833d06d200cc15c83250926068425283f283430da4115804f21c60cf401982b9064a065c0d081cf20cd013e1b4822b009e1714141827480cf2b6420c8ac2809f0da401985af000243dc15e822b067a011c13b83810b46068413982a90ae215ac0c1810923be171c350806680670da419e8381063a1aac35783210d62000c00382c7058a00cc28082510a9e013c31886990b920fc4815404f867a0c7400182c506d20c84019825103420b1c280854f025a18041c080070d621abc35586ad0c4e09dc37a81c709fa013c1df8c2f118a3a2450243bf91023a24452404f80be0a442b583be8067074c19e831d00060b141908369009e00cc13a404f863a0cf400182c70c020b1435886ab0d5a0da41c08ebd1e7e013c29c81cb0a6114e600182188a6304b43558bcd185e2bca294c27b1e6e0aba27ac01b0022036a267c807035d12661e18742846708cc834449183922a32243c4cb027606a2232d0eb2311112e03186dc82ef10e40bb8470888f19ac332805e883b1d2c0dc441b8b8e2222076c0ed0bb509fe196827f0371103e3a288272091100e87490de87d313a436c43e3897e187c83043e18e8a209c76390fb0d690f7637283470d810f6620c83d181d248e21e1d0e92311093627384bf0dba018c36f424b8496093419243bd8ada17ec02f43bb8122021c01543ad869645b48e8913f0b7a017a031c571227e168c03143918cba175a148c5a30ae6017a090c12105a60a4439e81628147167405183dd0802106c1e887c682733b1c09c83fc80c3018423287248153169405483d880330064839438f803224721c6c01924dd0e2e00c8e24870b00648e3431780322582187c0191f350be600c8f9685df00648af42e380321ffa16ec0190f690b4600c8906859b006431142af80322bfa154c019102509ce00c895e8487006436942418032210a103c0190ccd080600c83ac8247006409141eb80321f9a0ecc01922a1069e00c92d4817f006405f415b803246d2098c01923ad019600c918680c700648bd405f803214c2015c019005500ce023908a800f00cc2bb8003000e0874602403f8e3200ee1788fd8800f0c5c18e803b0066061417280030aee086401f805f09321ab424f86930cf6001a02fc6ad18160c5c18e82e517d2126424f84710bda300a01fc317063a00cc0c282e5000615dc10c830f09221aac24f82c7089a2fa44928f6b1e9a0b5478240338066017c35586af0076019403180030d620c84187815b026200fc2a48253093e124422680030d5607640d389251e51076624f8491089a1aac4928f6a834f2f0c1218f81034e3f6a01fc6af0d6204c41908317252209dc35586af00ca018c00186ad007e3da47928fe7034e3e12098c01924ce04c20adc6ab05ba00ea033c1d30de90196001830f063a0b1c34c82170b2d017e019803b00061abc1878499062e1aac18e849f030a061c16282e500ce11c41dd805f02b6018e34c8fa280bf127c24c847100060c7418782c500be018c7748f311ede1fc47ae4063862e0c7417281d91de63b94784806300c907660ec8f511f5a15a480341d985b21184671405f9d823afc75b8edf00be01920adc00302b63c4479482ad1d75056e8d782ab055e3b02098c58524e1019e34b820680cb1a248ca40338076000c10c803300063c747b1806500ce2f72032c0650065019e154898480cb000c187831d1d1900ce0018f1d1ec60c3c18e822100660b1c7e582ab17b900ce019800304423e747b18321062e3d040988fcf0d2619cc2b887091f9100ce71d80331f9e000c110815a80673d040018f1d00663d8c35783170d5a0c7488385751df60b9416a86750cfe1a4c1398fca809f000c032804f1e41019612182411cf1013e1228e5c807f080465c403b80063cb47b880651c9e019c01d803f1fa614ec0ec81eb1f62441c7858053009e3d520f5c00303d63cb20ecc03f1ff23dc400180651eaa0874098403f80ce00ec7b880031e5a07647fc82cd1fea0aac2f8803f1f290b360ec8ff900ca393c0018f2d0066152c168891f1f620b347aa42d183b23fe47b880671eaa0b5c4a941d98032019c7b880031e5a1ac4357830f063a15b410393150d2a14c47fa82c7055624fa01dcf710cfe00ec10386891ff1019e16880031e5a01947278317063a3d5417382e5220e3ec48fd876f242e4bda032cf7106420c5c18e81d900ca019c75982751eaa3c2c172826505aa324a103c6af0d5a3a9a0eccf551ee2061478581d90f4e3ec20ecc0191e16017c7b882d5062e0c7417286b10d5e076433d8575040e4c544a98530840f3dc47e9920b1f29076678580031ee2126424f8ff908e21184414821917d904c618b831d0c7a203208ec01904ae094c053915480d708ac2a3836f064a47c4000806b0b5e00e4129411580320dbc115829321f231b40cb831f1f0600ac8858274821f0db4799408b86320c2c162403d8032030492e40398032048c01c402788323692010c1452525006600c89e3011600f408e838b071e0084461847d08fe22ec45c84e90f6e11bc1f0818105f1008600c89e3011600f4087811500420b8c09840218032278c045803d021e045426b8539095e009c010812d21c21d143f184f3082e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174614c92b88b97195c14d82e88acf0d3494c453b832a02fc18f452b86b2135485b452586de46c228ec4e90cb61b8c1bb86dc8a0304dc13f44a586220e7a225c4e90895120e178827e8497000c1254027804e366a22ec31111a9112e0ba9132877b163453141e383c60ef21dfc4c3077d05de275817680a30d1c028443d8a96236a121c31304850fb62488b1287231ba41c840a987da02a21f8c5bf12050e5e19b903686431aac72d41a38322068a177c2ef079d0c6e18d843c862f15248ba42ab8a9235da121c321048509ae27491710466111a133c4e9088e1b72132c4e906820db412fc6e7089614b2126c6e3006107be811879a83c3187c0a3845281f712b407d8a4283bf0db4375827c81f712b425781c915f50336372824c803f0d2c2e390aa802f2434295852503c2078c0ef801f002e0cfc94082510b5e00040f780cd01ea17941bf853b047e042407d423f84ce40b413290ac819b072c06641ef83c2078c356836d064903364f881e103be0cfc12880b1250216bc70e889a802f007c48681e103be0334940825521c60c9c1a5834912e6251c058889b07e209ac1aa823f019e005c0f7818d0162077c35383fd0e861d3441687a1054a0aac3c7825f04c2042480c423f87e2226c0ef887910d2117425d884f1db608fc17b887284d70fc444d81df126e24ac22e84bb07fa244c3a6823f105a1e8c49940cd921a07840ef8973019a0c1c128886d0226499c47641ef894a23ca066c5af000207840f180f5019a21b207ac6ab21e903360ef81e1019a0e5c44d8343128e172c4f8401f803e25cc4868535062e1ab4851401f921a21b400f81df03c2033444d402986ee0c9200fc86d01ea174400f81e106de09d40ef84a511e60d2c012c10904a1007e1bd81e303be175c01282f5003e12944788343058e188447940258ace0cb40128095005214041358569118900a6295851d03c2077c01480b104aa09441a585c88053159c0e88016804b07840ef88f306961404128848311c1007e25281ee802f005c00f8029004a3b6c20684af1351175e25288d88ba3077c0f0886d019a1acc1cb8343128e172e22e83f10a4a14740ef88ed13be257411f90a688bb0cb422e40cd869203322d5c5ab120914c638388aa872f14ac28e81e103be09441cb928089fb0a2c41a44838162103625c8eda862f0da429840fb803e00940db80fa85db1b0c36286990df90b9619684b9033909ae1f889e4847f3fec0f1823f0cba0dcc173423f8906226c4a383f1065a103484a823f119209ac1be8faf0ea223dc25282e484d723245d7840d095e0cb40ef879b0f3a1e7c8748745104e1e6418b81b121c23fb4279815701ca04b420b82ec847f251c44d8483081a42545d786a7065a06340f081e303be4a84366863d0b961e6c3ce90e90e8a209c7d790e107fa3fb42be883f054e02c43c7823f05ce0bac27e905d060e055c128826b21be2d4a2e5d095254218f4196837d1f5e0bac3a8815721be22f2241c1e30905159630085648b73060423945b7825a3eca2d5c79b0aef43a441785768b3b0bc42cbc32f11fa1ad22c0c4ad07670cbc17b83b30f45159e1a983550ace03d4489457d895a39da2bdcefd06f915e619685688aef22ac7a592b48ad3135c257837d1db61e6c3cf80b121d21e640d884f301ca105c08d456786ae0d4c4564565825a4c3207ac1e106ea03d22aec4d50d990ec626583b08ab73c340dc4539a4ce14e40f0855b10da043413a827906ee428a2adc92f121a0a044b9453f905e1e3c13186cc8a77073c424426784d2099c81340f581ea09d229cc53b0a720254436453b83be085c29cc1cf108114c60f081e3067e4a0456d83248a03171c1a5928089fb078c8d644a5812a499a172c35703c62134178884f1ff6219426e81af02ae0b9417583730c7a17ac43d445d85e21f247ef42ed85da0622206c35706b223221f8c1d110d90efe30f90ec863b13a48ad43179192437c4f342fd8dfa44fa162c4d709c613846ef42bd85e246f215cc2070f150a1633583e885070bc48ce4273811e075e0f98216824718b480a40618ade49e2027cffd14a900ce0e7825d06f608dc030831f00660da4115833d063609dc1c0804f05920b140f881d7024609cc0ef811523da0a1415e82830dd6309c5f8864314810a0e8f685d50322126c18d84a103260cf414182b916a22fdc61588850c861d4461c87030de230ea15ec49b094211b215cd1ed093612840c982b9169619242368b4c850b00047e68fab0ab6205c3fc82848573175424d84a11c6e055c23b8a3d106228d2141cafd15d22bd471b8ea102ae11dc57b406180660da411590f700c20ae48718e0503fe09dc1548283019e035c83681c1145228545708d8715bd0a0e0e7822b00c20da415c90e30092072c14142b986d20cf41c0804f00c208ac01982750a6a029c12782cb0a9e1ae411585a3081a490c18b4283a3be09d20e3c5c70de901861b4833d0456094487f81fd006643dc030838b04ea03c451f41a1944a1064511406186d246c4921804f845600cc19e8369009e2d9c18f8324809f00cc1b4822b067a0e04150837b04ee013c87181ff03e20ae416183250942126c0918ed70342033c13981c7235619fc34b846d030201847b68f5b08ba2b52030c2831c8a38cc71080611c910a0e17e90db0f1901862b285f105b2) (ReplayFast.packedGroup 6 0x24373812312a100262618123127900163c5867b001200141968758801319ec1ab8758800b19ec193877109ae06ac3c584af03321b543ac837b03aa0e0c04b870709e6105c002800d02ae11ac86f83c721d21a5c3cd800913d500363b8878b095e1b540cc81ab0cf61d641bd838303aa025c0068e970339003600283270cf61d6436c87450f3a00244f5865b13f100263b8867f08fe1dac3a0866f12ad00163c5867b0eb20c9c22c877109ae12bc0c68389070e00143a1874521d21e4c3ce81af06fa003400440058ee2135c3c584af0daa06640d5867b0eb20dec1c181d5012e067409680051702133a002c6d50f1606640d5867b0eb20dec0ea8383012e2e0400243838db21dc44ce89870dc611fc4cb400987063e32002c78b064e11643b884d70db212bc28883830012001428587111f1a3bb4344864b030a20748258e2e801b1b64288800d0012142c34482d90fd6192a3acc6d90ee21e8c3e686e70e811c1e3f187450fc243a43834735812a0622383c1ab0ee21e2c0cc86d506f6437c87081d50da7055c369467b8ee2135c3c584af031a1c1c33d87e309e60e1c1c484890e9a1c643ac832708b21cd43d98975065a0d5c1be90df250a43840ab812d0312025c3d58797047623fc1e787b48f57144400487aa8f6b009c3b847b3839e1cd23d5c2a302411d0636c8771100a27fa39ac32703561e2c0cc86d503aa1cd40ef88008e6b1b6443e43278ee20c9c3da87350dc61c1c3a08771064e135c3c584af031a0e241c384890eb21eac86f81570f66062404b809525910e6e310839a8f571dc419387aa8e831dc419387b50e6a1b8c3c58741065a1eae3d581cf0f651d06096877109ae1e2c257818d07120e1c0ce87430e0e1e4a39ac6d90f721dc2383c3831f250c9e193873513d50c9e3b884d70db21e2c257818d07120e1c8cd874109121d643a6832712fa1c1c8708157025a2674358887c864f187c3c58771095e0934193819d0f5304b422947418db227e41c186e31f251cd63b8867f0f6a1dc43c587350e8225c419683570f52263443380970ad11d0623e87708e6b1dc423e87f88db31b640e7886e8db3203440788bf0ee20e241c3878b25b620cc95084af0d5213541ac879d065a0df434487350f7e1d0436c480f8ee213543c584af07120e1c96d87e309e61d4441988b1256a22ac203896c901b06fc4374807867a41aa402c47f139d20063b8886108fe21d23ffc4c300ca1af23fdc12d25f51fe60e78866876b45241da806d07450a6e14d8c688fef197c32a805e8feb04b41df475b8f1606341c483870eb51fce26186c10d7a0c242e085bb040e0ae48e682d08c170cb40af84dd099d17e621b8a3086431ab436f85f9060e0c8425385a5227d0bce14582f30c151fc62e186c48fdb05bc18e46818d021ad23f5c74102c51f9e20f8da6890f0d341d88487028600aa3efc17301a61f5e0c083b081a70314069802a8f9f1b4403147cd92f211fc4b747cb8a9615242b347c9883e4c441fa47c790721e641f547c38c12165a3dfc00d00120e241c3818f06ae1e4c388879b02c60b641be47b993b611e44e747b58f6a275423f89be8f6b11f423c89c88e6b0e241c3818f20720d9439a47b390ce11e443047ab92e211e44b746d987120e1c0c7877f0db11d8627987610d991ea617a82f712b201444a247a786f219bc73d47a58dfe15023d1c6f10dc625f23c6c37923151e2e44e81c910dd1dc636a89e08edf171c80b476da56a1d8620388aa8eb73b1c25d87708acb209c3a28ec70aca1e823a4c4e524491ce60ec844e8e6b1c44396c4610bd51c962ba91da819b0c5418680cc8e3b0ddc066466782f619bc8d0407b8cce180442d93110b5e01ec8c647138c021adc2d7885a8e23063c1c4838709121d640d74709865e2412383cf73035e0d5c4be4701a1d21d5c3cd8839120a1a2495146d986ae144428588330ea21e742f581af24c6241236ac1d110dd1b4e09686b1812e062234ac75123111a4627590c48d1b0cf48e441bb855e06ea345cabb08322b1a343c36f04ee0c6471c4683a1d220bc298439b85260e6a33dc38707121dfa339c36f257d199e2608c2f0f4204b44158e931b45104e260861f262211345df84330b76017a155c58503e2438c1558413045e185402f4651895a41d4809464d86ce47c417583190c7a1b2413b464386b20cbc256837d0d121a3c82292a084bf0db41a084c704bd18ce83686fa8c470c44886460f86ee446a303c6e90a8514ee2b686970b2114e62a785a500bd005e00b853a84bf005c12f4265802e0992133c01704cd09ae00b826a8573005c15c43bb802e0eea148c0170521111e00b844680c7005c03143ad802e0eb2066c0170199045600b8114823b005c08e403d802e00f200cc01700310e3600b838c870b005c1c2430f802e0c3a17cc01705f10bbe00b82ee85c7005c17142dd802e0b72168c01705a10b3600b82cc855f005c1574241802e0902103c017040d0c8600b83208403005c10041eb802e07aa0ecc01703b1069e00b81a6817f005c05f415b802e056a032c01700c9017e00b805e805700ac00bc8ed002e14e22fdc65b1211005e11b80168bf30c5424d86de8bdf20bc87484e30bde06ba2fad045225117be91785ea8bdb0dd407a45e983ea1f7a2eec4c70d89175e08f80590e01143602c809f0a19)) (q (ReplayFast.packedGroup 6 0x18f433192a110761c640518a7d00762a42051c4d5254220e43cc84f310761c64419882706b21aa4197857d22fa0df43fc818f0f62028c3c8844114ee0bc454447f9944e0afc50d456189aa2cdc54b87f910561e641f58a9886bf13542e98007166e0d7c2b08e3d0caa1234245865102ae204455d8a2d158e1d8c3f083ea9023206c5144561828a32dc26a8b370c7a1fdc950822f106620e441387990ac22aec383c3eb158d158639f8145069215f48be86010b5e311c408825686bf174c0038b370322287c1af82410e0d0d7e003835f0c7a38f432a865102ae287c54b8a811532106403a435f89aa2a5c5408a9906be15841f5481b89e23dcc3a888270afa2066300826e8ff32a6c55082bf14e1174e3db8aad0f6e001c59b81bd25ba11a43f785d30bff1fe45718ab9158a192c2ff47f988fe2a6c568858114ed1fbe572847f15a5174e0de84690fde0e9c32a848d09161d8c3cd85d28fdf06f43f7863d1c7a46cc32a47ef88d217ac41d87190ba7174c56e847f0c862a6a32ac349028a1cfc3fc4651891a40722ffca7b057e2b3a2e9cad108fe2b8a2dcc5ad00bd15165518abd1592106491c4469944e11fc51543ab8776062210ec3190fdd001e27880d70cda001c10e906d08d21514308861d0836040c0a1813b07e20fec1d5805e88d341b41e7866d0dfa1a4c2dc421d89e21bec06b84f1077219b40c381810ba6001c0a1813b07f60e9c55683ab0992064410e8467a59a20c210ec46908ce195440d805f262a1a942a9821d146d174e06b80070cda050c09d83fb0302061c03845bf8b8a16fc02f43fb903200aa0f1c4ad09522b42003c007037a106c08040079c2619b406b84c9032213c40f1806d0ba606f40a1813b0df600ac1ea83fb000e491c351905f07e90fee036919301ae13241a4819104a2000c1fd92472249174e0f1806d0cda384c06b84c9069206440de91930772050c09d85d3155a00ac1d283d502020944001924707f6194488b85ff062209da1fdd0d907f519460fa805f0b7e22a20f1c66d030203940f181bd08e618f455887b11441078e33681811c2603940c881bd0772050c0c38473020208ac421884103ea22a42df87f70b5e07d431e92dd043e078c12591f106a2194441e84a9104a11fc54f917d15c5210e11580d706920942420d033078920f6874882f03621b2c51748358c4241b2418c42b07e920a6666847f19b120760018e9a87af02bc96683d70fed16262c1858900bd06ee1ba81ba90374b841f842f988620be478d481982624a2a409c4eb01ee204c15745ff886e17fa40bc023102710e47f1481181860eec3df81888f9b08ac87f880d1cfe1f32407c175042520360f88085042d20160ba82ea80770ca401d47bf82e61efa400c4ab0952371a3fcc1a901a3030c068476786920644115836f0eb21bf43b392ab0fd7170c31b4487815e121a3e6c0c300551f16178860d0b2d140e21884c10a051efe0b4802a8ca32b3c5698ad114ee1944544470794ba0d8454c80e914ba2a8c54b8707153100861a480208d9318f436482788f7b022c86782ca8f7307c487f82550d722c2a289d05320e216ec0f542db869600c2158d1d1040107a6100930881a3034401541e7866220bc95a855f21d219147b282db02b20ac40f381e90a251ed626581450c424c2c94383b08cb31b8c8e883ad22da0b4432c9308801f47f400747b38b8616f402f47ab9e1a155a01fc7e9065200fa3d1d0230e851e2e1978faf12091e16199819e8a1f1a7c28786a489eb13d48ec47718b5e38b2387d11723a5144e38785128eb712b427991370fb51d563a290e4845308a43aa47598d5e45a22ebc34304ad001600285d68a1b00142864139800a04e2007c005001d1d5600287bc8a270014289470f800a1c3a3a9c5d51c811d066818bef22ba0a7a39ec41700f51c4e38986b48e230a4c381409d813a03945e047078bb210643e242df8ea21d4c3b9878505bd1b6626a8419079a462407485d90ea91b5620c85d9252d1a5e19780e512861a263cd882506fa19ee347857c8c9744dc1f5453786ca1aa40c790e9105e0b6c3c74511852638e2244c4bb0e86209427b883e876b12e41b2840d1ef64a121c4c0050c1201648828c2f1056047c099871702c60ff494a873c870f1d4441985eb1ee618f40ab8536864f130401e8da2864315d41da4005901a0012006c7430fc220941fe8cff09e5001600288be8013025408d40058ee2135c3c584af031a0e241c38009000a1a9c19d84890f221d3441587a110422712004c0090d4e001600289f2801300143b884d70f1612bc0c68389070e1e44415800908a618043d089f280131e2c0c6877109ae12bc1c3838909121d34002812d0eb64bec0a6894e800b0c9c00284310986002400684e907064b9c18686c10c2e142c1f482850641142e031829108d90c362748307061a1b7c9708266870713a421884c30d561af489f8629060e0c3413392df0dbd002636c89f907060d5c19380050012142c32590e90f36420c3b5844b0a21192e3b8878b095e142c19384e906ae001421884c321be055c912866f0c96420c3ce8745033a04b4227464b8862130c3c58771095e14442ab879d0e8a067409684510c5a2522288c4c3024624ea285c6e313d50e0e1938005098600341328974801b1b644fc400989861b643c5832d0666) (ReplayFast.packedGroup 6 0x5bc1a189090ca211cc71e857324561cdc1e592b28f8f2ab4051c4f1000e041c0ea816f0e7e13ac051822b06ea06ec8c581491d1e492a051c4f1000e041c05192ff156e158457040a39d8607543d686ad07ca196c3c684cd1212028c16885df1026052465b426d8da209b23e0c43108da01bc9124725886205348a543858f1a1504071915d20a20e12383d2ef01364012333c56f08e519563c680a3a0a2457432d890902de028c2398e3d0ae603fc098922b014e175a1e5c2bb23c901ce03986a0873b131c1c6426d87e2111a083ca9d000e13c40ea8ac30e4a001c27887c1020e130c1e5870704da1f8c3a290e1025a4b62136c4d325fe0fac55b41078f8229e456187250862001c97f86550f8e1f843f187e922861d1438c90e1007609b409680e51e86041c1ce84110cce2aea208c4d3079a106420847c789a60fac56f866786521b5c55c82f70c1216742bd8a8506b2199c55e46558f8229e456187250862001c97f92e30f8e1f8c3f48719007619523e3cadf09a60fac36b8ab68f83001c50a43cb8d561c94218819309d6130c25383cb15861e34072810718960e74177801b0f811c9639292ec8eeb285c23f8a128e4b001c53c8a15159a3fa43a2879d00763fec5464723825a3d0a383cf1f04b60f3a370c2d104d51b5e78f80dd1e85197e27486e31e2509b63c68ef904da2a4a32aca910fda3ebc0dc8a928c9743ac97e46338862130c30f844c8bff12b42578b228bdb12bc2548b1a8b23035403342f98cbe0be22b3cd7b19fa3fa45924553893a49aa243cd1d1bf23fa45a344678696123421b86c10fd644fa222c16f09d6312c392846e887316442a6821687f708ac2f643e58dc60f921f4c04923bd0c4e3f187e90e321e2a12cc75121d21e6c3c5421194f22b3450a909715bd0406183885081af196c349863281670d2c30e87f08147196c29e406787f6031c01540078f6e001a00dcac308322ada003c00700363bc41b9907b0cde13a473982110692064427886ff07d2019c2f3822b0eb2017c3d985e91f0e159a033c1750ae611ca010c4d709a6289200dc0a3000e0084383801b0871008627880070146384c21482110dfe1c1c01080670caa0e9c04383c080cf019c335873f037a13a41a48191091a123c23783a701a2035c11592bd055207fc12c80b32589035e0688349020202f436f8313015e39fc01540bd817a48ac32240679c7a194432a40218e7e05140de834902e61954068848f030a019c06b846b0dae0f1c0108eac81af13a436e831306ee1b82051c211000e13a435684f10e0e028c1f484390cca19ac22387b30f96159c2a984450852035c12a4445899606443ba83c9102e021c06882548873111426581bd09d20d2471e8471259a10dc21c80d10e46119c24340a38422001c0de84f103c61bfc32580a309ae17fa3c8d0dd09e500a6356822b00511dd606b87678b8e0fda395c35725f9050e1a4802b01a2050a391c34901a204c40a1c14303511c1e1088aac8cdb0bd42cb464b943e1e445164211800e196c278864b085610a471e866d03020842370c101015e4a243df464b800e196c5558e3d042206148968a3e8c8f135c91a42118cb613a435683490322194423892cd0caa10dc21c80d10352050c0158131015e08441928ffb0ee914f629e84728c8b08bc12b453d92121c8c1d144678422040437085e10f664422222c17302d203443eb401b899619540b9801b0e7e051427483490cca19ac3e787b3071a08bc2d6849d031211bc1dd900487d316f48dd8566843b0aa413b413b8cca19ac3d9838d043a340a033c4e907d2019c36f40a3837a13a41a481910992035c3368e13028604ec0c080a306ee4af42ef88890dba171422340a3a0f613a408083fb01460c4c22286d71c7a119a222c3e9050a19942df825681471b7436f92b123a9019e1888bce80433b8c010809b2422152c1e2400795c21edc003927f09aa13c455b8067153a028c29e81bd0f6a06647fd84448ba71ecc12b406780ce13ca222c3ed1452111453c456195861b54533453d8146001c93f8a9d09e22ab429e81bd08d215142b0876706bf174c23f835f1589174e55f818b14c915862b0859b951e11fc544456189aa15845628a7b088a0faa2b0c4d508fe404c3e38abe8a8b2ae423f8ab48a7b132c0a2865502e6021c0c4444586521092220c64115b90d7e0c58a6884db2a3c84f8a6e8147028c558835f0146174c003826d037a1edc59b8aaf1ff61e44541832f198a2aa415f8a72884b0d643f08cc30fd10d7e0518ab10ba6028c5578ffb0ba6001c051815109e2109413681bd166e28845528a83065e05146628e7715522a9c222844908324102136ca9501471edc0038b3701462b9c55e8ad3037a4b741368a7f057e20ac3cc83eb159109b60518007037a28bc59b873f0a8a2b240748a6d0f9a2912051c5d3000e2cdc11b81bd06be15841ac844101462aec53e832904da0df41788805152109b626a879f0f321c1a051cb370ac211041ac84d509e2028c136826f0c0239dc412882b0e3e43a44178799204622ac366872b09e509b65118a250c961fe2051cb370ac2110459b80a30f220cbc1ac84d510221f1466282d90c8a191c2be917d06fa390429e879b0b3643a429b88ab03b609b405082288f8b2a145448a6f150e192c15f4791944e28743e28a1a8883))) (q (q (ReplayFast.packedGroup 6 0x47046374015800e007401986e70396070401081df00364bfc27987e3104e019c02984e9229a01a43688015244a487403c405380364bfc003801d06d208ac19f84f1099a014c1ae864701ca45340349179012616340004093836e024a06ac0010b1a0c7a063c7e3005b209c01640679456286c95d8a2c80a7078c3e28a90807329a48c48ac4803b007451f402da1aa1d5200ec0071d62001c00e914f06da040c11f8a66803b001c7588039003a065401c8aab003a3be4278821b00ce014c01640678b1e198c11081f30a790076555809b00722aac00384f1067e0dfc0eb904d042e087c00181f503e2161c0bc801d0206071c37a83f120da017c83780670a6a11ca033c3a7076e019c1fb8249053900761bf833f09d209b408780d524560494063801c807304ec01c40478cd243ba01cc007067e036c1b384f1042e087c0fa81a3209a161c11681030dea00e420e8249049e05d421385c900be011c1d785ac883b1074334805f0f66191201cc21f0b0e085c0f981f5067e0d9c1d380390872092412785c9008e072c6cc85608873107423586690872174a20ed0ef209e174a116c66f1009068e29d880481b7036c09dc09b1555036e55584f10852036c1e041258346035206dc007067e085c0fa8aab043e161c0f8837f02f24134278841d074e00e406d86f5005a153c26181d9089a08b409280f481b7072c10b83a70072087c1bf858703ea0cfc27486e701b6035409d810f031219942238e831a05036e10b81f5043e161c0f8817903e6000c826854501b5092e2c8824a862f0c5c23945c986ce1d622d1c22b23c60a7c23884a106490aee27987e10fc620bc3a287810c9a066c5788b110576191a2cac4e90da211da2c8cfdd053d0fa6115833f07d116362d7842681271ab404940d5a45603522b6c67105d50c5e21b867482ab022c87f413b867e0e94235810f062e035632285e680a7086c37a906d0b8e423c02982eb0ce204ec03240c781aa031c3df818903b201c41d381548ac3130c3d986c50b5a01922a7c4c325b1151637a86ad09d2087c10b858d03e2092419285f700f248949588452832b05d40478194843713a4739866f043614f602982ea843707cc847821b245514d60b98169042e07cc0334439863208bc174866900bd0e660f887bc832b02141cc401da11e031c3df8189032a499400e419581aa019c10b8003049206520aac81f02a90e660c385d100cd0c5e18b85a30b921b9c2f241558872087a023c33f039605d40c480470732478401181f102a9036e26680db23ba49ea1f4d12f07d2094a290c54f04a9127e35785bf09b105e62508178892f163c04d821e88d32edc41f8aee883b070400343cb89aa135c5dc43af892e43121d5c4a1036d0e16290859486d71dec3a8435f853e445c29a406986d208ac19f912f04ae01a42e44195832a1d9212acfe104a90bfe0f88b0b21fd071690681c484af095c2a8825085770bfc15b417d82fa115a0fec22b23b2094412b85510b92168c95f41b7893e43c41924179886e43c4681805e82c31fdc8e08d0282630cd41998b2282470f3407483ae800f001c54e41079b1611fc6ba40bd867602f2080c0e90c8d035e275816f037502f63bd88328147130c091408789d216f42e182a9088e45c2029c17d02f2019a016c46906be1fba003c00709e20754029810704560d0c0b7873f09d606ec0fe91270059014e01680bd02c213c400381070e4a07540b784eb0f5a040c1f880d7155a0aec237843700a619c42df867102060fc439f8087036e442c09840538c7a4bfc33a87ef0146166c56b82f5082e290404d8052810f05bc080808700e10aee2788007020e00b439280bd02c2040c1f880d70dfa2ab41e7863d0f5a07542ba83a7026217142df9141052e19a4051859b05ea1df452041318e7e0d0c08081b720a2479409881ff1246017a080d18b00ce035408040d781ae1fdc31293150d4905862788007020e1c940ea816f020e1cfc1a184f1189611cc21b816102060fc455683a51c7a16fc02f81ff23ca16447164161989610dc0b78473106a1bec34f86a30c4a15bc02f813b82060fc205ec4f1000e041c01681d50e4a02f41bc878d02de1cfc3d683430276199433585bf155a05841c2822f04ae094c063881d0755058637f86d107e20e7209dc3790d5a05bc29e854107961bfa05ec65503a900b6278800703aa05bc083873f09d600b4218814d244a11bc2ba80bd06ea06ec8c580130756476a05ec02d017a13c400381d502de13ac912863d25fe006c56b8ae0817b001c278810703aa1e340b784eb244a10c42378575034a0d0c0b090510276477c05e80e282c3476c3c640a38eea1fbc20e92a080ef2af420c8ac880a715d42b683c6805b028c27884290576006c278800703aa041c0b7873f09d606ec0a4802d035611641b5904320b22ab408f80912002014c0b0807686d7041c00384f103aa05bc39f84eb037605241ba918b06861eb411589230dfe1bf41b5838f812206221b5c16f088a14f4246849d0da219ac3d985ad07190aee051800709e24bfc08387c70276151415d85610fdd0aee00d84f1000e07540b781071de230fc2cd413b83aa05bc39f84eb0f5a0d0c37c86ff0dfa0dac3c683cb0cca19ac3d9905123be175c35d862b02760e3c15d88228baf4144959848d08de0e9c09885d68797) (ReplayFast.packedGroup 6 0x382c5d88ddb09c20ac466a81ad1a820ddc3568e09042207f4688834318da30b4406824e83fb0cb41789097027607f46f68157063a37ea108ce070a460ecc2bd83431a2106b60df8bb11c120ddc1ab86ad022a34442908e070cba08447d7875103590ac66ed8e0909724624874879b0ea2209c8be878b0b5e469c688428582ae3a5a133c65d06ee08ac2e582e905a20c2414c82b084230ddc1ab832d06fa1e6c87481b101ca46c20f6cc8300ae3822043c0871b0906ce0ab80e508e21b4494e40878ba6382c0df82671762376c04386e305b6075c6f68d111fd21d0c874918919aa042495b8d41240a37ea043c1bf1762376c27086ab1c0e06cc1bb81090a463504115835706960cb41be840d0276168c3ce80b102ae37ec3a2910904ae13a404385bd1a22111c7f492251bd906ce7038bb11bb60d2c25c8cd5231203a43a890e90e8a1e6c29d82e5016204b41cc8c2d02aa344417b8fe903da37b46a084c3051606cc89f86c11bf616f42e1861700ca13a4108828483db0d2c7f48ded098630b489f80950b7a170c15c81ed043d0e661a5832d0b2a0bdc61683991a21075e371842f0c4216f40eb869e8a170ddc32c848b257a1b742ef81d6850b142c1424523845633d45e28c6d00cf2034033410984560ddc1a58525021203cc29182570eb20b443074267837e16446418bb11bb61c143a190e9231233541338e07256e060c8b942678e0a1d0c874918919aa0ddc2708357035e055c0d880e5207a35044428dfb238a30b42ef826707d637b41798d11077a36e21f5c43107d5175e16892bc8b2306fc3718c831762376c70380b90e0a16441ab84e1081a1d0c1bb82f521d202746a045d383922cea0c1cf130cba18d424a848b0bc2177c0c1805f0c3a1a7435e45d185ee489a2e4c591190505560f881548b6b0bd439045ada20232a22d5cc9919ae2db42d1c2f503f91656482837d06aa2db20eec1db03ba1e3a2c8ccd5050236122c6c609066a17d220ac463082915ee88987088adf19047a387b087c30cec1f040dd83e243fc17f80dd0115158634187428ab31e8c3824545865e0bc42d544fb9a4a427a1ccc7b909f60e6229ec2f103f914ee25c92848a6b19043d54529879215bc1e0411f823e04e2290c60905ee058227cc6e9256d13d632d860689b3055c3a444cf895a45f2266c231005512c662a8705162d03d607a8b1889430a045ae445589861ae422a41fb83f60b4224fc419166501e620c8078893708c41d7446d86320c2c164446b94961c1450544678d922fea22bc1f105fe13ec165443989a2134c6ec442789120cbc6628537047a20fa191c2410646045220ec32f06b2190c344879d105e209c34092a081fb03f43b5440f8de213e21c4d105104a43a47b9838911550fae26192e707050fa61958329149105ee0bd8456876f134c26a8d70826704cc097850c835b0bac1738157035a11721d7c36f23910e0620c8b9c86ff03c41b6c0f300550d9e04c904c843b0ddc27492bd0bbe099c36e86650bc208ac1a580870f6617a480d408786960ddc1158087092600042d790e30d8a09dc0ff861905a1021e1bb822b010e438c0ff821c81ab0354592400d867612ac006435f8fc607cc6f242bba1423f52158c0bf04ad0a7656f87db14a90a6e269913b03e509b626984d5173d093e0f880bf1cc6148417f424b87da1c146284249942a1c1452a423f943202e452d422d89a607ca10dd1891bc908462188466841312ac36a41fd86ba182a0fac4c10f9107ce25583ea83af1b8c15841c786de43ba0dbc343253d05a60b487de83470d9c3464195800e2b520c1c657053505f61b7916682f30cec2074161865a15ea09dc357099d04c619d87ae824b0dd429441158686045208ec35506b20d5c5b840fd8e96404a07ac70518b103866b080db883235b206ac70518c9024e26984d7172101e61b0810080d712c41be40698ab21fa2033c0bf21fd012e59884f280932acc2da8a50808f2a5c20c8a9880433b0c312805e803b082402580490761005692881310c75001e003833f003a0da41c08007003a0da4115833f09e20704019801502ea072c2b692ff00ce127c0108ffb030603948b580530dea071c83f906d225e094c866911900d6047430080b103ca011c2f182891dae18dc2d48189177e04b420b82ba80cf0074003801502ea15b40e5836904560cfc278806701aa1d6403486f50f660fa42a3406983820da419f86f102fa198c0fe818280cf08b400a40538cde0baa00ac01d000e13c400a805300d200cc0e0836904560cfc37a81c703061aac83f916b023a09dc0338173222e126c2d14069839600cc0e086f1030603f4108843100d2065c24d91210f7e01b423740698382060c8b5803306d208ac19f80670b8a058413b911701c20a7c8f3846c80cf0da4115833f09b21c3c13b4053802a001c00e803303820da411584f10396014c37a818322d613d418f835f01e9014e01981c106d208ac19f86f103060fa48b584f5063e095c1258250802b001c373801d03820da41158015030603f40298197094244843df827700da1652029c007038245ac0e584e9003a00cc1b4822b067e06dc01491c108e248740c0850904210056003801d067e005406a8028802b001c00e80330dce072c0e0802103be006c97f84f30fc6209c033805309d20054072916b0e36)) (q (ReplayFast.packedGroup 6 0x31046608c9b19ba02e41da46098c420d1c2ee85c10b763b0c3fb86a100be16145ec46078c421b8c1ef8cd30bfb11e466645f9839217de176870d1fca172c3da8a6a8b97172c2f4c1cf14cd179617a85688b97336417685cb16de135c25685e5125a32ac5868357065e179e344847f21d2437c0d8811f0e8a1d343ce882d0cf61c2208fc059023e06722f2c1c914cd178e0ca8fe48b57135c874882f1eca437c0d892b51db609fc0ac84070b55172e2e585d399b211f466945cb99b6028c41445c9812a49922e1c0cf023516ae01b850c8a670cdc2994595898e103a14fc5fd053d1646047912c845f1ab40c98919045e1d022b7c321206a24222b5c1f924a515361fe883f01621dc2176c1bf05d915166a8847d1aa914ee2ec8d6c85db07041768a9c828306d40a041799aea35f40bc8d8c8a63209c3a2833b07fa3b1c35b80b1025a16bc7af4523904e1c4a176c1bf05d9147e1a182fc8a27107c03d450b8502321a280c28116050e763a2882709ee133a176c39d09320bb227dc47115a912d61408a56893311c40ca4485886205bc3488707189511c623e8adc873b29e41768195071b28fc0f88e6b06e711e456642fd8c4e46a483586a50d3e0a5c7db42ed86f63f920bcc4c102f10b764bf82cd1e3d0aae27186a906c2088c19887050e8643a4417878f1ee622ac144815705d218f413486ce85230d84888427389761a9c244803520fa3b6a0f7c4c10e7105f61b9865d026b059c3c340e7a31a0f4c1fb8f3f03e902361b7878881070234041802a802f1aac29290f901e6005a011c0e702fa0d2c01180cf0b8e44240df827281cf008c073813502fa0f3c3738d84826b073c6c44023839e008a073c1bf05fa05f41a580e703920b7441a80cf0b8e41b41e79181221218043718def17662cf41488d1481cf0bf416e8bb10ba60cb40be834b019e171c88480e71a86377466b81ef1a26398c5e240e7865a05f41e7837b0dfa0d2c06785c722120f6c493823705da331c4948c990b56138417a8557055604ec3cd879d02ae43a43a281b101ce0e3466584b5250a067409a8005208d0e3627482ee85db0cb40be834b019e171c88482ed1cc62f140f78dda85db05f41a580cf0b8e442417642ef85de489217ec1bf05fa05f416e83cf0dc6382a17ece070ba60b745d8817d079e19fc1bd86fd021233540be83cf0cfe0dec37e81090b8e033c1768e6318590bb61968ddb03de0bdc68842e5883e1dba16ec37b00450ad641987510a610ab607892d685330a6409f912a855312d4280417d82fa073c6c2420788620b9437086171e3d079e20f885a8133026420f811a82fb0ad41548d4102fa382c1568dcd098e320c1bd81c91676079c68882071d4216ec2e08dfb05ba0bd47038c2d0c421fdc76186a10b0a017a16ecc8302fa0aa46a081c91676382c0f38d111d4237ec0518ded096a0d641958fd91db61e6c11d853683cf13ec70382f109fa37ec271832b13ba3f6409d879b0f3a057441785370e8a1e042f58227044a3fa40f387f51bd90aa60df82a902fa382c5d8851117620ab46e682a902fa382c68882dd05ee30b47039207012a087c263837b1c721a1c18485e30b760bb216ec1c916760d6465485ef0f3505f61548c8306560ab46e6817d1a820ad426382fd06a6072459d8ca903d2381c3cd879d21d21d144428dfb04d60e3468882f31bd905f615a82ad1b9a0aa46ed81e91c0e320c19584e1185a05f416e8d1102ae0bdc09d42b9873a1fcc2dd85c10c2e0b4415c42fd85e20bd468884751c0d0ad60df8bb085530aa466a4207868e4c2c17e417d898e081c95982b502f9081e1a383770c56081a232c41f25a50f9e31e880e873b222c3f987ff0c52178415c42018dc6418c126861f20a60c2418391770b76080402f86db0ad61a6a1ccd0630a2509ae13585bb0b821b8422386190bf109ae26392b311160e7431585e104d50e3627484311e8604b40ce8485035e055c91286650dc20b963148f1a840f081c8b342dda3e20c2404a82eb043e085c2a68207898e1f3c119820683d30ddc371906303d20b7418482e505a208cc02f42e58dc618448bb41e98a3e17840f442b58b76170410342b18b820e72156c37b07b6008a155c1ab19a207bc6eb401d869a132c956801c85530a04641429185063fa464c84991a6d07be232859483db08c4171408783de0df2011cdcd1b0a06fc5d881c9010e008c14881ed0456382459d8c2d21ae35041da80b121fe151468841b780ce04f40db41ed83da2cea148c0870d8e008c37d85c9185a072459d84b91c12335438f85611cee45f41fe8ec70c020f9c09682471a220ab485840239b0a30b40e481bf010e025414882ab04222ec459d8d4109c612e419682a900463444178827f050a04ea154c4e30552381a011c621101a019c123802303590aae1ac81bf0392320c5d88b3b0172138c25c92f10e8643a47b981b102ae039481e83b51a810aa62b782f50ea50a460df808704e72ec466a818b1bb5094e371850a83ff0d2c115825306ee07fc13b85e10bbe0aa4249838c849f0ccc15a41838dc6060a0fdc09503f5084613882110a4907ee15587e4838f19748ff809517f609c410b81c70ce603c40fd802a842303cc07882730055019e115806683fb11cc3288291227d06b609e81490055021e6c28087037e072459d84b903da) (q (ReplayFast.packedGroup 6 0xc641858f7e8bfb49d45064583a0761a7a250c6250c2a1a4c2c14215842a1282266c275099a0c647bf44cd899a09d22b5c3190ad6090a2fbc337095e06722e4c74525fe172450a45ef86320a5c2f1c2d104ed161e51a84b31489087e2c3821e8b930ff49788a588b070b444844317862e11ba28cc33d1f3d142e11583430ebd1286585827488c308c494541538862054a22bc5190a2a19f21e1c00d0072073c56a403982a20f0c0068039039e12ac03c8ac2807300340e7803884bf2d0c0c58b3281bb11fc6dd4039956e054400683c3039600e412f8725142a17dc1b084d70bfa06c408080dc84bf00341e18151039600e42ca80a315ba11fc2fb403989d2097c0ef8725142a0f44566810108fe00e21e8ce0d08fe37ca1e1c00d05da0dae0e78a2885ff2e742ec8bb885fb04048c442d3800e282c55080571495040619d836a81bb2b1c0c58ae6818f062c6a6402d94a611fc52b400d8202054417680c715aa35f45d58355031e135c06e8dcb09560bf470086a7065e0a0463e834303922ce400690e90d0600b40d890df1c061e741308157072a32a43c782d31a7d0bf631081c916720cb41408c7d03ae380c2b0819f184e02c417f40dd85fa38040e48b39050231f406780dd184d0bf641a828118f905e60e48ad4818f04040a882ed02f2128406382fd0c0e0f0c0ca8b3107a2115c013809708c2127e60c84191821115e1a184d7247213cc07487e3005a378a1e8cb2f093e0f4459943c385da054408084a105fa05e430383c3018d0486090878e8787135c28082810a1631c463a83c300190f6624f8b2e85fb05e4063862101460bf440085830b92178c1ec818b0ac2115c60c43d99ba60f646f245e3965e2d0c36c8b328b93031c31082fd050231d40c58c888b0707243da8fd0818f2e642c1860715de0a045ae8bb706862e74063822c8b072e641408b5d03ae2ee41048b9c89430bb40a8810102f212842f785830bc618241a185c9186a2be460c802d0d291826928850305022c0c6438c7718ea46243a88745104e20842be45839d860d1c31083a10bba17042dd805f0fee1a842c18da5031636fa2f7c2ed02a217bc08046078392178a2fec0e9158517de6ea818b1be905a61a286210bba17042dd87f71d86017c0b486670d4112860bc85ef15de17dc5db84a105022d7406780dd169d128600384a08bef20d40ae45ef839205e42f1c0071fa105e65c984d702f2358454e81c9163e178c6c6800d0bcb43a42f345e39ac2188417e8d8f0db235b20bccb930bca2c7c2f181790bcf46246b641799b1a0cec25787510e8a209c0bc88210d6917960e48a9c8bc70e84267cd8f031635b21efcb1903162c92142c825105643a438b81af050a3b1a17ec6e307bd04062f1815103920bf426b8361020235f459c8dff13a212bc19684cf0bce3802267cdff08fe39446f3410182a20bf42f181c9099e04042f7832d095e0d842fb8de31bc210746f28da51de2025c2f28d388bef0cb42578361231203a43a890e924721d1420c928521c202c409685fd0d1217dc7a18dd08bfb383410780dd186517de23f85f68bdf0d845a08b3f065e1a248749189166504060a883611b1a362c58f84ad08fe35d436b80e1020235b2267c2fd02a2178c0e484cf0bde17f41408c850b9230ca2fec47f014617de6ea818b231237d48748ef10f36155c69d45ef967e11fc0518b348bd312bc2548b34899f362c23f80a31ae912c62588d4a85fb0bb45d582ed02a2178c0e484f105fa1bfc5c98355176a2bbc5db84af083a2ee483d8b8b05ea155c0b084050f3a1e7c3008ba30e8a1e642188ec7025a14241dacb99045a2e7217ec2ed0146091e5da847f174505762508b9282a302e464741398e8a047a05cc5e90171045e3888386817f1bac08b40b98b960bb405c83b5048e054408e80bf027217bc1a186b309e21bec17e8ffb193504e61238cdd01720bb42e583b5048e054405f811d0bee072458684f10d661bec2f7832f198a15f426786010b5e1a7c35281fb0c7a037c67d87b11eca05640ae88d10e8604e22fbc5ef06861acc00384f10df60bf617e8ccc8bdf17bc64d84791ff6334a2f7c5f703922c342fb84d7068602f40988709005a1d4486f82d90d962f6c65e8505812a11862c787e4817f091c17685cb01720ed40a88b71017e2da473581f1169102fe2fb81c915da02f423c92a116d62d9431e873f1c7a02fc06e8b4882a30d0c5b192cb195e118465385050c4e41ac64881510a0610c45848ca30ec60032230ccaf14ba072458480bd256a0d0c256802d0ea21f8c45584f3080e3292123c5cb01720ed412384610bde072439f865b161a32e471e80bf01ba2f622fbc479032917be0ca8479048f33340a68627048e2f621dac5cb034a17dc2e580b905da0ed46558fe5199a07245868131195231041ab848919ba3d942f78c9a8bf305240c445f785da2dba1dac1a516de3f9466683b508c311e466943b5995607247788357065e063c3538c41161a326c2448131195243a486f82d30f1e08f411d8e1c8173172c17685f70172336c0eb81c916de32ac1da8b0d19ba17e41cd812d21c21d0c874882f21be17ac2308cd28bf3326c7508cd2876b135c0eb81c9106a3fec586832d19ba330464d842503e6332205cc5cb034a0bb42e585f916de336c65586070bfa334c58686091ff6) (ReplayFast.packedGroup 6 0x18045198af8842b04840fb8b2b166a069c23c8b3883ef04840f6cb3f08fe2cd209cc09704de0a149524121947609dc0908139042a37cc23c833709ae09746c68de315be27bc7008e111b7a0d5c39f81ad012e352421281f309e637442d585150e864bc496180b1025a020c0c48c35026307dc3df41218272085411081211aea12246fa842703da34ea090c2a108f20484149836f035a380c3c484888243135c0988101017a015c19b818f05820d5c24490df06fa06c402c8121050a025c04a8c0482431a9c19b87a1107e180c11e8120858313c437d8d611aa6363c6938d6d083e17ac95a88ab1ee60b6420390b484ef28ec09c8215039e2b7c0e78221959a1a9c05e810109ae063c5618ae1256a22ac205840709e61f843f187930e8a110c9614215842a37cc23c8dbd034e380210ac22104ee135c1608357091243a486f81b102ae03941ca8021042a379c4428d3a842b11e46d98097209a309a010c3771d86196c4bf85e10bbe0b4401086a1042a0c2c13a42c19aea11e46a981a71af909de566847915aa069c5554221839e077c09e413982720f4411084f10dea146413b81070912383c41784270bd60f9c6a3427788fe35d420e8df4827304e4110c2211be211e46ff422188fe11f46f3413986ee13c477884e925da073c37f91c50dba177c22383d10272351c102c47f1a7504e619b84d705420d74083848921d206bc0d881391be203741de8c3282731dac23f879d138604e20fec51903a907b6149808c835b198c40741a79d86196c4bf8c6705a1061e20b807b003505fe25684af160d059623c847d18f1052641385310c0205220a9c04516b905263d092f515d505061bd80450e190496612847f18710366690847f1a51023e0af813a811737ac5d0847908fa3a8469e405585263b4c0d68197093501160df837501b2011402a808b01ee03e40d682cb08da023c29786a10d4a1b4413b408f808a03640c3808b80aa0dd41d1818102fd015630a84a0808b06f406c8125123607042788e2901ee01540d680450136023c0a0847715aa11f40fe4045868e03dc48d83751eae0e2c2f780450c560b2a02ac4f1038203643d28125123603dc0d6808b02de1e9c0a0838f011e40140a980550c0228ec0d3408b81b2049448d80f7035a13c40e087a501163c5c047892105c60abc23b843b228219e42368e548117070406c8125123603dc0d684f10f4a125c49085070596022c2f98148824b03640928187074605940b5834706ea1334315861903d907f623c8dae82ff11b413a412581b2061c1d181810382049427887a502fe24841ba827508da17cc0f6c2d104f1069e5f48c09180e19b45fc418781ee03e40d6924a82ff0a4c0b68ed30746492c07b81ac8293395433c40d9837a125c06c413d86e62b52092c16f0bf2050206cc0d9034e04940e081a705ad04962e784f1003610a4027c04f21a1036606c81a7038205fc09282d714662aaa092c0d902fe11ac0928187059601140f64125834e03640e0817f08d613c40a481ed16160b2c09e86fb0b0604920f6c2051e32115c350414982fe05243038375249609d20bfc0d9034e189c0bf81fd15aa11e4554809b0b1e08840fb83750326000c160915705860c940f6818883fb05bc0a0814903f905fe27880d902fe2b54313847918410b5e27886fa82ff0dd40b7918b028205241c78189088a1da4246849d01f705fc1fa40d981f6036472c831702831cfc06b40d981f6069c16b8ad5087210dc64a814d08fa121424a814108ee1184279841701b22aaa23bcc9505c600ac04292ee88c311840588476892b069c242814d087200440479261016211dc279841725a62aaa242c4ad095e2d1223bc5c90fc510de0d380fb15960b5e1ba84eb02de462c39f848501ae16649228149011e07dc1c791db08ee10dc3188f4f044103ee07d82d7062f215c56542d781f60dd40b7918b0e7e035c0a9c14903120e3c92682ca81f703ec20b82d7192a05340a98a3701b3452c6d3849501b24b4c0c2809103750b5e0d3924515960dd4275816f23161cfc06b8149062d03ee0d3854b02a62b5421c80fb05ae13ca0a9cc9502a6035a18bc38f23b60c5a2a5d20906ea05bc8c5873f01ee03e406b81ad071e2ab20d3c1a7092f0a4c0b691f0834f069c51f8497155511ae275816f0e7e06ec0a48fef0595035606a8d6685af1f844178586843f11ac54b41a7838213c437e81a715aa28fc10f84f1003610a416b421f868e131c360861905621b0c2dd805f043e2aaa16bc67721a642a485a82d70a95087e04d821e80e3061c03881ac834f13ac0b7873f037605240d381fd811e06220d3c1c102de13c437e81a7003610a461f8a34834f13ac39f816f0376052427886fd068e131c15886c30d8216ec30c81a70b260dd40b782770ae207f22c9c3191eae06222a5ca8f0c7e2a4a10bc6ad06ee31b41a180cf042e0c7c0144217819e145428582170055045e19e81168a9304b42fb45178a520f242c9854b0a92216a041c5150106107c08d80f3009a00aa28ac23101e20f5406080ae8433107c8c6421781e6235210ac1f90432085c2a5810d0429043e2f0866b021d0ac628a8517056118261a3824c8873135421c414182820aba2fec417225a2aaa250c625094110be371842e8943128416880e288bf416422f90ca86170c6418585fc8c0f))))) (q (q (q (ReplayFast.packedGroup 6 0x30d40898af904f712b41ab84d70912090e1108402822705343a6882d11a615f2086c73f029a0a4c1b78ed302ea203c2b68453031219a4317811301120434121805f005609ec2d480ae834f0a8401080d90392073c05185ff0862135c0a6843f18be363419c81a7104a20ac87487171a4e2c7c1ae8277835e088687486a7031e06c40ee811e834f4bd43ed86010a123582090c02101b207240e7814d09e2025409081a704e209dc1ab9251055a0a540c4815721be43a4110429583fa1e6c8748294855b0d5c0d482959702437a138c29304e23b4c8e1802b01e208c42a342778bfe135c0fc826b09e6105c0c4815704de09dc41290e9035e0d74691847d1a5109de19c87db0e263582137cd8108fa3642135c7e121d2349c4428d7c83f3318423e8c5c834f073c0a6862d0fb21a141678e6708da1bf41888297052a07e41688275055a0db2090c0d9012a00840e4814d014604840c48157034e0d5c92890df21d21e6c0d481fd04431a242448b3e83fb2d046a485571c1906a6874879b24a206a43448c8483532c1c645855718a5069e06c81cf0042072405181a709e21bfc21884d7029a17fc2798c5f1b1a0ce40d4850901c106a6300862f0c361ad441290e9035e3dcc1ae8d2b09d2175a0d3c4d70fc243a486f81af06ba349a0b4c62708a5036601081a501b1043e4428a8c81b3008406c810f09f5054e23e8c8a829f11f4642410f898a053496c40d9947e00b401084f1021e1bd437f80d909f5043e02284f103f9036606c87250b9d03660a6833d021e03640a78e6705924b1c0fc829705a216e20a7c3770c5e186c2f140d98ad6186c236402d9ca2008601081c9008a00b451440c59a5602a675084791af500b601081c9005a04f2042c47918ed00b62788045004200b405481c9010a372406c40858e7e05141a2814f0992021406240d989ae006c27987e3104e0a7455b40d388f235d2062cf2b03520c4418c80c501a61efc76b8188810b1cfc0a28345029e13240d480c501a61efc04240a9828a132c4d583b1039218841cf930b08da0c4405480d902d23c5413a40d989de0c6a016c0210392008401680d902a628fc56581451de20cac26b8aad013606240ab813b0b360bd456e41538392069a06cc0210396041a02ac1cb153900b602a802d004206640e4851101b20cac1f680fd15b90216042818881b3015401081c9147e14440e481450396483c06c809b0312055c2208cfa80ab00840e487ee805b00840e4802c8043011402a8b5d00aa0084581413988f23a84627407398f611e46404021804201cc02a815318be04e4257807300aa135c279841714aa2f2c0edc095225a31aa09cc3570c42135c3f087e321d21d140d890e101ca04b41cf846d062209d206ec01b09e501ce1108055808a0154577804500aa008406e813903b601cc0f6cba308f22eaa039c62103da2ee45cc8b970e0a1d0c5a7882f0b1e01ca0f6c26b172d076e02a80451726008406e815386d21bc4210414186d62e4a06ec04500aa091a05ec47d1755020e3f187450e0a2e6202ac021017a054c0418b3503da015419584d709522d0c1f684251d4213cc59c8b2b04d60f62041c153017a008412e808300aa037469d81411be9037602a84d704ba11e406e814103b501561a386ab00aa0e6a0edc6211a7e34bc1358d350e0a2fc43a1858f105e39bc35041418d5212bc1ab832b031e04c43a1879b25e24b0c482823b025a0e7c1448797060a20ec3ab85eb05b2437a098c4d7095e109427983570b56076c29b40dd9b7e380c1358dd30e0a1d141af408382a60cac05e84d700420d1c35580831be237d456687010a6a437c6d68d3b02ae025c02a81888107054c05e814108fe11e406e8e0f1bfe020c0908d4681071cfc04b89e9095e0d5c19584d704ba109427985ab0e864bc49618705016204b46e78189010614540988c3282a7054c58f81cf1429054e0a98d7503ef073c5664153895e02f426b802102a611e40fb81cf1afa354c13580db9ac21c143a287e301b613ca135cec30c420d1c15885dd0b761fdc10ac5890d4107de5708a9d03ee2b542078705091a122c7e141f7953a165455b415388fe041c0e78adc82430dbc93e40bd804204e40f68021027202f41ab81211be211f46f38ef104d634ec2da8dc6824312bc010813909ae11fc23c8dff04d6373c38287450fc61e4205ec021024202f209cc3770dc6188423a81e9085e122c36f92410d4902f605e81cf1ae902f605e8a9a824312bc1bb84d7004204840e781390dc6188423a81e9085e262c24580e10dbe13cc16887e30aa21d1429982ca8273008409081cf020d048623f847915aa147456e40bd8dce1462010c12102a60484581802103ee048410a8a5518ee0d5c1bd84d709e202f423f8c85191231ac2f5863d027100860908021160508f62c58854804307dc0908215034e088463b835709ae040423c81b101ca008463e422198ee11fc64241a794a600b423c8ad5034e293210ac12114aa073c62f41f78242321a0d6ca030d5200ba090c04502422bbc0908045176e04840228ba3008a04840d684f108fe28a40e786fb176a2e5c0e7804504da02f45c98bb9169e4a8c2c78ff6835b2e8c12384791756069c5cb412182422d040fb8215024228ec2788339142a073c37d8b1f16562d0c59a8479167206b41f68cc525ea) (ReplayFast.packedGroup 6 0x13ac0b7846f00da03fc78f83d5014e3aac8b1410f80a606fc0098ad501f63f92086c16f1e0e0d4495740fb886213ac0b7846f06ea462c03680f703dd035e21884eb02de11bc912857503261aac11a83d300ca3c6a02dc1bf15c1004e0de81c1002606fc00d84d125fe2854279805b0fc62a343a2816d043e4a1407d80d715ad03ee11f8abc802706fc0e08fe509e2014c0df810d151a05b414c8011055e40f2008c4c1002600440a581ef03121274020809101f504360df81c100b7016c57080851539034e0a58452817f008458740ab8e0a3412054c2f104e5029630f809703ce107c29485c10825014e0de80bf014a06fc01080d303821e34029847f01562a7a029c0a9037e034c052878d0042014c17680ab1fd21d143ce847f14d20d5414092fd14ad014e05480d3037e02943c68021021a0cb40b7805b1fd21d1c3a287830f3a00ec087837d0602093c029410f85ee014e0298a8e821b070428e834f021902ae0e0837907ca196c2fd834f189602ac2b183aa821b0de42b1897f0cb602ac1d58c4a81b3008462440d3837e11e456a40a5814a02fe0df8acc814b06fc05281c115390296054818d095206fc19680bf05da3fa409b87430e8e1d1441787830f3a1f8c01d847915aa05bc06986a909aa0d64950909f09e6157431e855f189610b43c985a107fe2a1c1b882e905121e3c05282630bb62024405870b0faa08e432785f1056d034e1bd8ba4817f02a40df80bf02da034c02d8fe90e8620bc95080d78c7a0baa069c47915aa05ec3f740bf895211e456a80bf09aa016c7f481370e861d1413f882f0fc60bc417b92a109e62a3c31e841702ee035c51f8591155502fe01080bf0e8a1e74069803b1525034e0108a7e817f3fa453f40b9940e0a0450440a9837e2852042c4b30e9600ea039c2f105ee2c5202dc02114f101467268de2808b1404586402d896635f2010c2a10042014401682ed008901460e782a1004200b41768a28808b057405c402d80b601440228145005a00840b482a1078602e414080d280b701140e482a100420f0c23c8045028a00b40b48a5280a3072c022c045005a01440d28a3a80a3016c02882a100420f0c23c80b9005a069406c405180a2016c1508021017201cc0428281054200841ef80b8810b0a8401083c308f202e4022836109a2318c04281130f42180414082a1004202e401680a9031606946b440a990ae35ea042c2a1004202e414082a10042011405c8d95031635ba039c045054200b401083c3067a01cc14991a908f2073c509833d052646a4568811715a501ce1508021078611e419e805b008a00b405c81f723520a240e7822306c2063c03986a706721dcc3a8810e80e74a346a4405b8542008401683c3034a0212028c0bf005901161508021078602e4016804500b611e4054807300a203661408d74815318841a386090dc60e8423a842f0d4a122c92086df06224a6c7bf8b290502353a039c05b054200841e180b9005a011423c81a5050202a4690405b854200841e1847900b6014463b405b854200841e18479005a016c3048c7680b700b415080210786069422c813900e50116150802d00420f0c22c840f0926122c2ca86f10a361884355869f0d4a4c54920852d00b6173429385a7034619f2016c0d905420084176802d01720a040228b92805b0a8401083c3021a11f40908485005904861508021078611f402280b9039212d46c5402d854200841e1847d008a043405c802d08b204840a48add05020504590414988fa0a046c841418a8a015c2898d6282430a8401083c308fa043405c8361005a053421f84d111a6322c582833b02261e82086ce51005903661508021029e0f0a051c47d153d01160e782a1004211c41e1402d8542008405c83c308b2011401682811ae500b60e7802c808b0a840108165078500b6150802107861164565402180420694051804501b20724577802101b207240518045095e00b40a08121021a054c5dd8bad00ae13445cd81490fc605fe39e84f282a7008406c8121021a028c02280bc8243028c0228bb5028200b406c81210146011425781c91716155c3ce8745104e13dc2344141805a048401080d9014605340228b6116be2d640a9810d0281054e269832d095e48845aa81531fb2165c218879f0c0214243cc81f316ad054e5af814188fa2d6a090c0a3008a0502051c021034a028a08fc0e109e5044e412882b21d21c5c13b40a381b207240908af900420a8406c81c90146069c08f805102a6494421f817f022609ea0bfce0d08fa38020a9cb0302fe49441ab84d70542053421f84530c02054c35a8113048620920a9c15318fd047e0d380a302420a8401080d9039210fc0169251023e07e43cd879d21d21d140d483ed110a2ce20d4c27b1a9238342d18e00823f069c150802101b20724016925106ae028c26b843f02fe321c0d490df0362044c08f8b0508fa2c0208fc35709ae088408f8689122107e657c8c330aae2fc20d3c0a3004203640e481cf09ae07e402885ff04d613cc13781a7082e01ec070426b804203640e781c903f2014462f85ff0fc6209c6c692f50c021f6c58f85311ac107e6051802101b207240e784d703f2069c257802d04d613cc137841700ae01ec6b1847d1abd069e590847d1639028e09082a1004203640e4843f014604340d392511796)) (q (ReplayFast.packedGroup 6 0x41c23e80f9021a025c289841f079238342c78c34821b09741ab84d71b7e36f406b909508ce34ba07cc47d08b2145412e810d012e107c05283c125a6383c03780d701f1043623e84af04ba0d5c6df8da51b76035c30f8d2f01a6005431e92a1255e33ec3d888330802116c96d41078042041c68780ff1a01041e23e8d171a02144c0528d188173145402180b9167203fc59540b988fa02e207fc097083e3d0c1e083a703b1019600880a7008600440108b7f16ba2bbc0328b990e0a1d1407dc7e3076901960328bb7017f144c5cb406580ca2eac2578207177202fc5da82f70e4609fa05fc3bf1ff604b42418b8a80cb11f45da80a5172d014e2258baa8087014c02180111aea008458f8b9319ee32ac7f485e50e85014e0218011017e35d42f68021163e014c3a287e31726135c08f405380a6019205fc043017e35d207ad0e9105e1cb47b940bf808617b40088b1f1726135c23f847904ba008467b8c5f020e0cc47f490970e861d146c690e90fc607a42798d8f06ca22ac05f8f7280170cb4257835709ae3fa43a187450ac243a441781310fc6437c0d886cd09e611e41438059080e002c3bb40ed84b24622075c2f70e41035e196803b02621e6a054c32d051602a2047c2f1011d02fe4178059031e1aa436686cb080e157c06b878f017e14dc147881481af089411380ec817f063c35485370f1e0a340b140438086035c05f80e301d631c463b8fe90e8a1f8c1168c7481d7010c06b80bf01c60d5c0758dc705021c846108ccd05ee0bc407d8df11a76071c6fa40eb817e038c7f487430e8a43a43ce87e30502437c01d815701d6332481e8d3881d708b4660903d1a69038e01080e31a0a08b468440bf965a02fc26b804107b213ca06bc04301ae03ac07a8c77095e135c7f4847f0e8a1f8c27984171796076c64240f58086035c07580f501fe0d5c1408ccd021a43a43cd848900764bf407b8df0821b0a04666832d06ae437c0ab8c21012a40f42b482f11a7503fe02180d701d603d46fa80ff1ba903ee07f89c3065a12bc1ab84d704ba03ec3cd879d21d21d1486f81b1033a04cc0cf40ff895e0d5c26b8281199a03ec3cd879f21d220bc3cc876081f700ec69d8e390632151a07ac4af06ae135c7f4909708fe11e43a1874521d21e743f1828121be00ec279815701ea03ec1078cdb1936197c66940fb81ee03e681e8d4681ef07a461a81c71a91002e397873b001503d626b90e9036220bc07a8cc91ea6337207ac4d721d206c441780f50d9a408c2038d3881eb36fc61b83671c1d03ae0108d0b095e135c07184f3082e11fc0108d011a2e025c8968be281c70cb425780210fc21f8c874874521be06740ab812d0e6a2f8a06bcb3508fe02e659f8af906ce2caa027c25f161901063f087e921d21c6486f803b02ae0102021c043002200845bf804d009e0ed2056c22d1731010e00880a70022010c02680ad1746425c23f8bb503d22eda056cba31fd21d0c3a2882f0f3a00ec1368bb908ce2e2a053c15d16dd02460298c5b00cb3fa462140538e0a17dc6ae813719dd013e3f187451fd22e8a026c01115dd010e0108b7e8083011481e83ec802b47fc1b781350055004e101804c8023070405681bd00a6005400881bf002613c4214801b0b9e01043f686ff009d010600881bf003613c4214804101f2014c07b81d9002a004c56a856f00ca029c04882e308be1bfc0218452814f03e4053406589a200445988013037e13c40da84f308be1f8c3f486ff0e32158c032404380860b3448440a781ee07649254041837e004c278878d15aa13441d1816d002200545988429003613cc3f187e90e320104032c745004229cc258803b1519016e07a8d5a802b06fc00884f1002610a402984c3002a010407b80f903b2153c22780d725a501063c6805b0745006623e8dba802b06fc55540118382014c0df8013037a008400887ed014e1e32008c0ad0042005400981bf00a613c400c8321069e0de427686ad00820e8c07b80f903b2114c0218eab017200448fa4043859a03aa00cc4ed12121e9416680d308a604fc0c081ba802b06fc7f28013002a0c841bc84ed00a600641d180f701f2076422986290c2e0b4411980651d6a010c8a583c501af10d41dd40438026014c00c83a301f203dc0ec84530c52185c1688021002a038c02181bf09e210ac2a9914a8033005400986ad09da064c029801902da24840b5804908660b440da8278817338b48a540ad837e3f92020c4c1032605ac09380491e460c9424e823103b20b8c229843d1e7e458c1f98041239d016e0b5818525a500560df805b1fca004c48483a300a603e407b81d90029016e009890900a606fc0c080151fc9012626084a707aa07ba00ac5e10bbe019422940138382035c0298013037e2b540de80ad1662008400a84eb02de489431e805b01721a2c0238359254220cc41788270d6e012420c8a4f14ea283c0c68faf210e09ca05cc0d700a6004c0df8ad5037a02b4275816f244a18f402d8b3115ae0b4c54b40ad80a6130c00981bf15aa10c4275816f08de48942ba863d037a035c02d84d500424bfc07d80ad1e0e3be4086835106ea41bc02386cb08a20fa405c85b7106502b6275816f244a064c218846f09861aac923806d015a07642a740fba5fe10c4971801b261e2a3206bc1c1021d029e07d80d70862) (ReplayFast.packedGroup 6 0x8400e8a3f1556163c523408380a601960088a2880b70ddc32e82e680a70724009404d99f211f467940459af211fc6c8403d9b2a35ec84b8cfc803333c423f8cf8802b0d941b08cae80270134257818d008a006407280110042024c032801301c2191c279871b06060d941ae87e10fc603548a1874500b6024400a8c57189a0f34208844b0efe118c62e4013808a2a74029804d008a008467b8d8d212e35d439e8045009a008467b80531b1a425c6ba80ab00ca004404984af0032039432384f306ba0d843f18d271956209c05380f101e6441401e81d90026362a029c0530156019402280110126013400c802118be33dc6b68083082e354c04b80f701ce35d207bc47f1fd2362c3a181e921d246246554083866e12bc27987e30e8a067c041819c81cf0f041e480a900c103660a88fe9194d02ae0228a9d00ca01140088093009a12bc0108c5f19ee35b46c7811f25e217dc041cfe9016204b46ba87e71aa50196022806480a70044386404d963e011600884f103aa011400c80e5009a020c02984d706ae06c43a880d9095e02ac91c40d98e8a1c141408cc080a7135c0728357036243a43cd8751095e48e402980ab98e2106463a40538e8a014c38283570042009c0558dd100764bf407380f903064372041c4d701ca0d5c0d8875121d21e6c3ab8083020e135c072835703621d443a290e1095e48e406c8fe9025a4a14058841701ed041e2578745250a0d5c1968ca921c206340298281047605447f492fd05460c14354820f19b633341008cdc8107135c072835703621d442579239010612bc3a29285016243840968417004231247f480f79b4e31da041c0f106ae135c07281b121d21e6c3a88745095e1d5c91c8053095e4a141ab832d047632a405890e1025a06340418fe900764bf415183050d5203dc6f887e71b7503de20b80f7186e02548968dbe8107105c0108be3020e02546858d0108fe44b468b404d808a01340088b9d16ba020c05640a782ce0a62029c4af073901360228011014e12bc008802116fe04cc0108011009a2dfc01d8127176a2e2c23e8053048d049e010801116fe12bc099802100222dfc008803b1716071c5a7404d895e00440108b7f009a2ee41ac812702671e743a290e1250a3fa409680b102632e8c3f38b96824f4bf45da404d80222d3c1b38b96808b0044386804d09ae0064072835703621d5c41c90e90f360084587803b25fa011457c812702570fb40e38b3e824f01141f68b43256a17543434121812e119200cc01109e200640ea411f8e861d1408692ce80f3359403c8cac821f32846aa91890e9e4aea06ac0d51ace0a6c6b840c7818e3282086d0e9105e1db2075d23904d24a5a071ccb11b3a062c6cb40db895601e2065cb75045a2dda060c5811975010e25790e1250a04b4058811b010202240c2802b086a11740954019803203040658043163e32ac069cd61095e01e46b640438196030400c8043163e02946be80d30152354a069c4cf1955032e06084d70032010c06584af18be036c28a80a51afa03fc6a940a588fa362c6a980a50a26363200ac7051ac1004e28a865d038e0054044801301a5035e0b881888197006458f409d86ee0272060c01100322e4a032c0111725006602180650032011425780c11882032c64480d718e201e463a40d781ae31f40548c6a81af11f46428c6b0402144c64340cb9882062c63a40c18086019400c80450182032c07580e30152035a075c45901c6144c14085d30402336a071c2811971030606080cb85023324660829b0e09030626080cb01ae02e407f841f01820f541fa40d78502334a065c47d0172144c1408cd9014a336a05ccdbf1b4a062c65c40a9812e107c1e086ad086213a407f83a70083065c024401980ca0d5c26b80430042097400c8041065a02a4624890b18e202e463e80cb1912112c62882f1007604ec206879b0f3e056405b90e90f3206c4116850c81970084624825d01ae043c62840b988fa32146358367179502a61ab80b901c6032c054810d01ce112c6e580eb1bfd0436086811f02420d9c2258c2681530d5c0c782f1007602a4390879d1ba2372c3a290e1022f04b42a740cb81c6097406580e7021e372c2ac8e0281970d5c17880d70e42374a05cc02108fa02e429e80cb022e043408f83671822015c61a41219a6a015c6a4411f9b36015c6de411788fa373c09087050e8643a4105903c821b060c07340cb804211f405c853d019603e607380f91b9e156470740f986ce30442ac8c3681cf34d469c829b0495032e6cd8dbf0ab234ba05ccd171a020d9c5f14041803201940108b0f165e0104037c22d166500660328043017200640378c870a2631aa037c0211892145403780f918fa03fc6354019817214540328043020e04340378019019638042898db281971304218844b05ba452c226812d0c0217dc61787450f3a07f200cc515020e11f429e80190a26107c0738e0d1a92032c32e8014803314f4257851509ae36f400c8d2f062619740be84f3002a47fc20b814b064d01be19683570402081c08b8097083e0f04969806f207a047c090c47d0a7a351a08bc0191b65043628a810d0242045c28980ff1c0104860868515020e0cb41ab8117012e029407f811f9bfe0bdc2b44117821a1454083825d1b6636fc06b8d2f021f05d481e410d8a2a))) (q (q (ReplayFast.packedGroup 6 0x4fc0278521028306fc5db413f827e04ce0a2813306c605020a2c1bf023904fe27886fd00920f3c02784af027e0edc07084f30fc220bc09986cd0a7605060df8b62827f4bf43cf8799037e0ed2099c1bf1729004e099818b12d6004c6b74133922e004c656410f85ee15e2060cb83083a2e12007cdbb0182003c09981cf021a043c6a984d7009e12bc19683571b7a11fc032811321d21e8486f868f0b5a0882087c10d1aa6013c199804906ee08ac087813981ca09d2099c00f0182043426b80490456013c25781090002007c01384f30fd21c640e7820d1952354a087c4d706ae1742060cdbb021a013c0078139039e04fc15080c1026608340a0810f1aad05061b0833309ae160491380e91b5104e60e78139027f11f40738d00827332e46a9810d06c2013c23f83330092135c00784af0e560bdc23e879f0276489c3cc815701d213cc6d084e91b3e0bbc0134135865a0d8426b918901d21d447d79226821f043c6a6413388fe04cc6a7847d08963542099c58108fa36c42258db681830304650412f86ba0d5c694412b99ee155c67341299a4e35d415984c308aa4802093c1bf20f602f208fc1bf1769003e0e78dbf1b7613c437e811f009206fc02784af1aa62e5c19680fd083a0d646978dbd002e003a08fc1cf1b7e36ec88f84f10dfa013c024810d08fa039c007c47d1326354c6808013001e36f41e78d9a821b06fc5cb410789aa12bc25140b7972610745db4073802e2dfa037d1051b1901661e18b7e801f14d4257847d065a1354354818d05ee427c76d827f0276489c3cd80b5016e04bc02c925b03ba003a035cbbd1c322e12033c3630d5214fa027c1cf03922c7c03381bf15de01ac5a08581009e01bc5978073024e2c3207fc4ad0d4e0d5c26b818f065248e427982610fc61fa43b988270e3239dc152890480e72ccc11687e90e3200ec07f406f865201cc5868b33095a46243a88b2b104e107c03740738b022cfc26b832900e62cd40208b39011e03fe0958af880e7012425684790c1a2ce42ce8b2b12fe196c1f68e3d02ea099a027c1bf15de019c0358b411686013c25684d70652012403984f307b22ccc20b84ad021a2094037c713057e2cd2035c1bf15de019c02484f1069601ac25585e9165e033c83685c7079e442412d80ff161901ae024806f00d62c3407f8127165d03fe1ab83cf0dc62ccc59f864b231101be5a1804f065208ac00f8b2f00de01ce3f084251c460fb2035c35709ae0ca411582530212007c03983d900d5019e07f811f165e04a407f8107168212b4587804902662cfc20e8067168504ce0248b0f0266019e356837718da019c57c413380922c3c19183ed023e2cbc07f810716820cbc5a1842500dd047e07f8107168212b45878049023e039c099847d167d04ce0248af90a0a2caa08fc0cf065e0d0c115821722120c7c1288b430b5e000c8be83af198a0fb2083cb0f0092041c597811f02530544093c0db1665047e0248001168615dc3f0806e820f0d0c06785c7106a442459f847d01cd03fe0df8aee80031ab41bb80c918da07fc1bf85af08ba000487b406d80da0f02020c6ad09d210c418e8173008207ba00ac35700290326064850a8073116401c40f98542172a07bc19307f503c60a88c8c802308dc00840e785420f0a062c129053d020e1ad82de80cb0cbc344405b89c61c02029c07b082e13cc3f18745104e020a024c04900222952009cfbb0711004600980490022016c25784d7003613cc3f187450e0a2ada009c0130092016c032805315ba2b7c36b80c480270124008805b00ca014c0098add01ce2b8423e84af09ae2b0c56a811f0a923d0a073c4c104ca031623e8ad480c3025c07f83c100c20f22055c41f0a2d0196008805b095e014c26b804900ca015c0c384f30fc62adc048c745104e1304041c54d07c1019602980132336012456f405b8026072c0248a14802300440248a2880a7014c0248acc80a7014c02492ea80a7012400981cb002612a400880211452135c53c847915aa077c50a8ae11fd2047c5614049839e004e0098048803b03146c1401380a6295400980f1010612ac029801d004229e41ab84d715ba4bf43cf879901b9004e02980f10042004c02d8a7900ca1e7c3cc822d1585019601d8ffb0921016e02d80e701e2004c03280ab01aa014c26b8adf0eb6024451f40f1803a014c55b40e7802605e4008801300ca02ac26880e701aa00740298a2d03421d6a073c01d0022014c51140d5869a0932032c05315aa02ac238806501aa2b84750828101ce0a745338a8d20462092073c01d156d03560f080128157014c09e409b88f2289a049cecf0d6a18346ba401d803a01260298a9c803b00740298a54803b004c024801c80b7014c27d401d803a014c97640498092051c7a1404980a613ec00ec0130322024c356805b09d2196c00e84310f82012200ec09300b6196c029801d15be12b40298013004229e4566860d0b3a2014248405b810600840098053012629e456a8479159a051c26480111fca026c32e805b17f647fc18491ee8137135c19584910e660bc409d409380a6024c56a8013004229e45708fe50f6e007404180530026078c56f8acd0c1a0afc2ce882520461242049c01d0106135c029801315c23f94750849120461f8456f84ad147e13cc048caab013617f200ec01300a6) (ReplayFast.packedGroup 6 0x430f804f037e02b400ac7e30e8a1ea4870400d801a06fc5c98049000200541f7804f172e005c0278bb716fe144c01c81ec802f2edc84b8513174500560278001095e01245b78355173a02b43f18745169e4a1487080b1025a05545bf80651fd22edc5d186e305b500360df8b93037e0f2c0248015019e013c08e8b6f05fe2ee436688330e8a005c870813f001a04b423c8130802f12bc5b782ff17724a5c20b80cf0a561d9c5db4015809e06fc5c984af16de0bfc5dc929707022e62009cd6b08f235a2007c7e900ca1c6401d8bf480070a8c0334001839e005c00080490026003c0278003004a0f6c20f82170029009600090dd0002362c0278025095e135c27987e30e8a1f84874800f0033437c36990e08007005c000804f0092004c0df800f012e00641ed80cf083e145404c811b01e60054064800300561cfc0458dfe802b005468b40198002009402480130456013c00c90dd06de041c7074017839e005c02480130456007c00cc001004a04bc26b804f095e43742798d8b004a1f84874804f09ae06bc0ab87e30e8a003c04b8e9721c1005e02480130456007c0008025009e12bc084836f0a4a437407281072472364a000c1cf004a135c0278049002612bc0008017003200a41a1821701c213cc3f18fc71b1900a6000802900320094027800f1b1a11fc01e841f00f635d201ec4d7095e038427987e30fd2209c38c9105025500a600c80130092005c0008025009e003c27880030dfe41ec014841f013235ca014ccf7095e135c07084f30fc6209c0374019804a013c0248013001e025c1ab857905ea00a401e804f001e025c00c80248053013c0078097004a01240098357021e000426b82110006149434b8be4802f000400b80291b1e009402784af002e00040148d2706ba012400780970c821ec495780e5082e170c0704029809e00940248013001e025c2578357021e15e417a8029007b06dc5f8402999d2107467540178002013c0128049002608ac007809706de08440018017005202ac07084d7095e13cc08387e319fa443c6ca4029807a00a423f8cf0805312bc15d8044802f12bc0878be7083a2f92000c04f004a0124009822b095e0d2c00f801706ee0004084803f01c200a466f804d06ba01d4274821d075606cc3234029809e009425784d70026012400b822b003e00fc07084f30fc61e043a2810900020d2c199847f0f0a4bec058812d063e0944884802903ca0314094403f8092004c00b8109001e0004012804f012e00661ab810f0af20bd467340178092004c115801f002e009426b804f095e006407084f30fc220bc69390131b1d0066027800f012e00941ab857905ea005c01f8204802f00fc02c802509ae013c02480130422005c29280e500320cb41ab81b100b6049201fc05900920d2c02780250026003c27884c30aaa1bf489f85bd061e00fc68d8cf70a6a339a02cc04f004a003c04b847f021e35d4027800f012e01240098025021e08ac00f834b09e2130c37e913f0d8216f4300830f007e0ccc26b84af01c213cc3f187450f02067c058825103ca0acc693403f8456025c1b7852522b204441e04025839e06fc5da81bf172600fc0248013037e013c035806900b20d0c00180250aae1e747e3923c804b11fc5c34003868608ac08a8003004a1492034c04f007e012400981bf0456007c03981090002032c0348b7280e701ac027803f0092004c0df8073065a2e2c07e847f175101ce0df807280d700fc0248013037e08ac007804f015201ac3568377016e02f40648c6d06fe09d205ecb8316e6144c2ab9183019502de0358049037e112c05b847d16f501ae0278049037e12bc0608343016e01ac2ab8b8f083a2e32035c79b0f3a20bc7e3806b20262e3205bc0c9014e0dfc29240a9807e012400981bf015200045bf40a989e21bf43ec8b7e807f06fc5c981bf009e12bc27882f708fe036c05b86ff024e00fc5d387c3170d026604b80cf0a2a02ac0308098807f036c05b84f10dfe049c0df800f017a02a401f40b781b6013c0df84af016e2ee206dc049002606fc115801f01b6042401fcb9d171600fc05640db809e11fc17b81bf095e2ee45d1839304fe045c5d540159b9e383403d90971be1004e0e7811f0026378407c80e7002a004c007804901b6373c23c80cf1be205343f3411f8026345c009811f1b16004c6f0804f002a004c257804901d204d406d92391c1a373c20b876e823f004c66c406586661f8c47d87e8802b047c009c1cf002611f40738cf70026054400a847d01ce0d8426b800f012e01240698d05019e107c08d80e5026606c487480651a3104ce007841f0ede0122069c0db1a11016623f8b78802b004c0df847d00b1004e0e780150266003c009804f08fe025c0878d7501a611f40a2841f015201ec6c0414589ae12bc03c80e1228e4412069c04905ca013c04b810f01a504ce0e7800f002a013c04b810f195501e603c8d6e821f0d5c0874015839e003c0df8b6f172611fc5d1804f095e0d5497e879d0e8a4bec096879f0f320bdc76d80b10fce0ed2009c1cf0266004c0a8847d01ce346c0c58d08802704cc00a81451b1e04cc00a847d028a013c27886fd009200542578013079e052607087dd0a7632aa0a2c04f001e025c0874133826604fc23e800c827f06fc5bf4133826604fc0df8b92827f)) (q (ReplayFast.packedGroup 6 0x13c0008011012e107c0098d8d1ada32ac17e8d74802701241f783cf098e41b40598d8f02061a6430883f1078e017c1d28013031632aa008c0051aa5002e0248009019e000401e8001001a002400280c71ab20104002804f014a35f2004c005001203840278005001a135c25784f30fc21f8c87487450bce0362004c005009e003400084af00920024005807901c2013c00684d7095e003e279810b0fc5002e1a5824d1b1d0026002800d009e12bc1b28148800b00340278001095e0124005800907b6033c1f7800f042e0014008875121d21d143cd90e1195200540488faf01de342a00ac12d082e369c6f981371a3100461bb822b06ae135c09c81b0800b135c02784af0092004491c84f301ca1f843f187e9004a43a43a2871921be4a148708ca9006e027c05d8729000a2534178852512c9003e008804f001a002c00483db009200041f7800f082e033c1ab84d7002a005c04b8579023603940d887510e8a438400c8faf01de38546854019825a37cc61a813702aa346200bc017197100560068011009e002c00483db009200041f7800f082e033c00a8039002f36f46d281352312340470a8750802b105c03d8cda801f0d5c19684d7095e063491c84f30fc21f8c874874521be4a148708037013e02ec3948005005e1a9c49a9189137500260008059009200241bb822b009e12bc09c92388013011400784d7009e12bc278923909e600a407287e10fc643a43a290df250a43840ab80b1025a1ac400a91891832108c00440158fc61d148708151004a04dc667400f800201240eb86e3001e135c02784af00320132007c0490696135c02784af09e2108c013923909e603943f18745216a4a1487080b10236025404486bf00fa016a005c00d06ae013c26b8049002213c400780150456005c1ed80cf003e1bec01f84170056025c2bc811b01ca06c43a8874521c204b43588043001604047d78d0a8087033c04b811b01e6145406487bf25a5002e0cc84871be6002c68c402b8092004402783db0456007c01f841700021454067804300a2025404080890a1e00ac1fb85c500c21cfc9644061838a0e1431c405186ae135c027811b01ca06c40808dac80870124115801f1b7900fe1ab832d09ae12bc0c6923909e61f843f1802521d21d1486f928521c2027c01b80bb0e5206b40024017801a135c0278001095e005c04b8019007e13ca00cc7e10fc643a43a28018802f005400684d7009e12bc00b802709e61f8401285771b8500963f1874521c21f8487490df104e0d5c19684d7095e01943d084490441005e024822b09ae013c00084af09e20d2c2118027247213cc07287e30e8a4a1487080b1025a4424128811b012a022413a84a521b10056007800d002a005c20b8069012e010c00a8017082e01240678357009e135c08d80e503621d5c41c802519b6014470840258eae20e401287508087025c02480cf035600041e785c7098e41b41fc80b30c221a641e983d500be0f1c1d48105023500960778024802f0f6c1ab804f065a135c257818d002248e427987e10fc643a43a290df250a438404f803701761ca4002802f0d5227da00ac045009e135c25784f30fc21f8c874874521be43840ab812d0d62013c25784d709e61f8c3a2928501621fa438c8ca921c21f84874923901ca13c4211811b012a00540a880eb04350056196818d026e0a8c612806717a9003e00680010092005c2188043002a033c28185151ff6003c20b8061010207ba030c5150862046c07981ee801f0124115801f07b60d5c26b804f095e004491c84f30fc21f8c87487450122437c94290e102ae027c0968037031202ec04a8729001e25340024043802e0034000804909e2005408183f105f2010c37d86a30d3e184c2c480b8802b003400b8061012e00540218459000210fc33f84f109021f4c3e887270ffa1bec24f807f0afe163c8014061804e0052021c6330001005626b804f095e13cc00a80288073025c01c4017801a012400b80cf00d61454021841700da025c030811a80db012460282111b7e36cc7508d2e80d7012400b80cf001a010c20b8069012e0484036811a80d302e400640438092033c02784d7095e13cc3f087e321d21d1486f90e102ae04b40c481191b4d005e0068001002e010c02cc02706ce127a021c0490456135c02784af247213cc07287e10fc643a43a290df250a43840ab80b1025a062408c8059015e010a02cc49d091e113a00bc00d00b200a4000804909e21bec013851f012e016c826801680b705440698d04802f01640148357009e016c04b85791822106460d8c15183a03d400b405b81c610645ff402989ae013c25784f30fc21f8c874874521be43840ab812d03121ac404a8029181101660008049069646042e38015009e12bc26b804d89e601160138097000200fe826849e802b000430f8015009d00f604b841f007307d410c83f70a52184c29c40259baa33347268df4802f1d0c4128fa721c100360df8b93001a009401c80490456007c067804f037e043404b841f0236005c0f68b7f01921cfc1bf4039809208ac00f8141009e06fc05f4025809e012400681bf004a00e45ce80ad0fc63f1c1a18ba3212e2dfa01cc0fb00531d1441388dd21c1009601281bf173a012402781bf015a2e8c3f187451fd22d3c0db8b7e804b06fc5db81bf173a) (q (ReplayFast.packedGroup 6 0x7c0e88023004e382400081bf228a004c00d8be118621a9c25c832d031a137c02b802f212a3b6c13f837d1c8200d40b092a3016a0a9c3cd855f005a16cc2d886050f1e0774114401b80360004618401b800206fc8a2832d09be008484a86cd005a00cc00081bf228a015c5d8832d0036021a019c00117ad00b600085d9182d008600084df097210fc6868b7d1a0e044c01087a101e2180481187430f523b1a009c00109720cb40118095005a00cc68a8dfd1766004c6a240338002451426f802f212a4a8c31e881900021e842ce8285171100be0008d0d16fa3a84672402d8002382c000914509be00a484a86cd2546175431e86731d3d006e0008faf0ea22f2429280e50035008625b86a709ba063c1e68e4d106620dc41c877f0e2a1d5c010402b80022cea014c0011a21007e000801f03a2381a00fc001003e00a40e88e088053009401381d1037e000417b9105105a1c646548bb0804f00040e88b3a804b00040e88d108043136c14885d901d2105200fc00103a2008a00dc2c51199006681e8fe4802f0004616401389ba023a008c0011c11003e0008cd480170734003c00115b100160008e0a80073614000c011001612bc01780010042000c1158005003e001c25988330e8a4a1405890ff147d001e0008003000a001c1ba800f1519002e002800a802300040108003000a00cc54e400f82da3ae2003c001000a00840018033001d00060028a79000a001c0058001003e11e456f801315990006003800b002e2b7c02480030002361c0e08a288003001c005801715be007c2688001153a0d64032801080271304257801f09a2014a005c0011429001e00280070682000c1b490910025001e0028019005e001c00f80851519001e012802f0032009c19984af09aa000c024801f000e002c261861f213a00a407b80c508a204b40ce801b25a100a65408ea1143d009e0008a0a80330014024834b0026006426191810c3e02cc2de81eb0e62085455540258146007a007c70d0003001401481910006012400f81bd03960094013800100560d640078a1b145a384c12084ad143a19240d092ae801f000400f8ea1005a003c248402d803e00047508003032201240e58025005a090423c8a88805b11e453b402b94e2287c1208ea11501000601380030092072c012801f037a06440008a7f15ce28bc7098241095a2a4c0af807700e9009e02481cb004a1ed453c4025837a007c012802b004e003c0428490801f01241a4800f0186051c2628003045600b2013c01f0136007c0428049000611e486b8a88804b00ac02481bd003e00940138a1e805700ac00f84d1000601240de822b069200045738a2f066a11e456984c50396051c0078aa30186023c549802d86de029c0a18ed701ad00ae02a81e1037a28a40248003083649fc00f8017010a134400d84f30fc2408c5464029800a004a00fc049000a0652001c00514ce00b4015802f006e007c1768329005e0d8c26a8049000a065497f8003007211e401e802900ca05fa014d2ff06c628442ec8e4d0fba00a4419403d94262afc2ec852a8073007c176802f000600140248195072600f2001c00525fe135401c800301b900e65088209141d00de1b18049000a00dc0ca92ff1532282c23e85d90fba105c023807b007100f60ca8adf15ba11e484e8acc807300140248aa1153e427401b4003831a0ca41b187e10fc61fa43a2871925f6000c1be4037800a01240128194805f001400b402d8382007a015c1bd003f001400f4029882e148a013cea10692003c06181471502029c06880d707762a5200fca2914ce005c00ec18b1585005e0008ae0802b28542ab8adc8023006c0254001800a01240008195071a004a000ca79002a0004024801d002e0a8400f8011004e158c56f8049032a11e425784d1159a2a341a9818700ca13ca013c0150002009c50a401186f21b8c743834b04a615043298010803b001400e8027800a06f40248019003e001c1dc8ad509a2009c514801b095a13cc3f4871906521f8c41386b70d6a1a9c11b818f06ae03fc91c8905054a1dcc050859f0e161de43ae40278032005c06a8ade8033006409e401f800a007a012c4791535007e00a8a9c803b00543864019800e012200bc049002a000424c4015800a012419f912300271264024401189da08ba007c4c523d1003656682f315190026442815f031e0ca4178828b010500160e78001801e0124004822b000a013c0068001019e007c0088097083e046c0728013042e36346ba909719ed004e6c68d8f115604046ba4001801e01240048005001a135c02784af01c213cc3f188270002363419d8fc70686024c67b40018002004404b800d09ae013c257800501c213cc3f18745001e0124004822b03320d2c12980130ace03241918d27003a01d4761873f02ae0dfc0c4812d033602c412b910907ae1ecc1d280708027003426b804f095e001407084f30fc215dc004400f80020124008800f019e00f2007c005001a135c02784af002603840074013800a363400684d7009e12bc00280e109e61f8c3a2800900020124129861f0026069422987fb19f9004e000804906964604004800d09ae013c25784f30fc220bc8748011045600141b292af020e388c7b9863d0622349c0ab9031005a11cc1d287b2801735d423c8d7c8013002c0048005001a) (ReplayFast.packedGroup 6 0x381d1000e06fc00881c9005612ec0028025003e000c197800900660d4c0068001005e1dac01a8edb0f3a091470a803c8003005c000800f039200fc0158005004a025411e800a801f007c0e4803f0056001401280110046000c00780170502025401e823d03f60d0c0f887e5009200642c287510b7e1d145938254801b007c0e4803f00560014012801100060004004803305ea00bc00b8095047a002c0078281007a385400e400b8022002401981b7007a12248748885008225fc76182d0800b007c02380030542004400081990976004c0df803f0766425c0178037063a055c004803305e20044197802080030014000800f000e008c00f86fb0392004400181bf007e0024019802b0a6a00bc2138015007a3d943cd804a8003001c00081bf007e03a401c400184ba000400380451e5e0012004c01f004e002c0238011004e00fc00f800306ae002401281990a42006c7fd802e8013001c023801f00060a4c013803f06ae00a40068009000a138c7b988ab0bd61b340ab863d042609a4007400d800e0044419882f001900a6003802900210026003801f0006004414981bf1de2072401f804100560d5c004839502ae2174014c75121d200363818489068600f2004c0070022072401584bb037e00fc778804109ba007c0018357065e0a4c150802f001a10fc08987a1002e1804138877d0011009e0df8006804304ec2708038803f073c003401d8ea20122005c00b03a900661a182970c2a0b1a00ac4bb06b206e40b0879d0c02209c01086a4801b074423d80368013003c140803c800f002451481c3000d002600381d30032001c54e832900122b84271800b142a003456e82f7072604ec2ad82a915aa055c31e874915990036003800d15be1bbc0068adf001628540048ae10d522a741ab8019000e005454682f109fa2b541f18acd0506180400e922314a90076178828b072d00560068adf001628540048ae10032063c00a8acd00620b6c1cc8309060e295455b824905561d0c0468a66802b001c0068adf097e002c50a800915c200647f4874321d23dcc455815701ca005452a801d14ce0bac02691f0803b0a0454e4015875a1984175400d8016285400a8a9c8013006400384e700122b540068add0dd213e427a865b039a09f450a83151fca007456f9097159a12f421882fb25c2102200ec0070dd209f418384f914ce139c25f8027227e02cc20b804e801b002456a8a9d06ae0064003800b142a148456f86e520f6010c0064009800e2a741ab8019001628540048add0a420bdc170847b15be2a3456686e502b629547f282b90e422ada004c00b142a001c273801907221ba454682bd240a18f456686dd003e0c1c533803100121a9c56f4019805200b4570801915ba002c50a8535151a0094288801c805b001c0e981cd153a285401d8007004a074c54e802d09ce006456e84bf0dca0d1c38e913f0c5a18ac5338acd08f62b5427f84171fa2013e00386e509ce0f3c2de8ab7088e048c561403b802a2b7a016c007005a074c54e402d800e009401d802d15bd00ee25f83dc805b00b40034019804a001c4018adf00322a74016c1cd002a285200ec01d14cd00a654e801983a6001a00ac01506ae0dec0148007212e14845668add005a2b842738f13151a00ec29e879d0aca2b5200ac4bb06760094029802506ae0dec0148199000e1d443ce804f19522b3402a81af0362055c072801515c2015c399839115ba3a9451f812d00ba006200ac75106ae06643ce8055035e055c419837b00a20ad4365801514ce18f41098a8c80af41ec546801505aa0b6432d90ae809f013c02ac4e11585013e1ab843f004a12ec19d8113029a234c3d0402989760cec003802915c21ba43768add153a0ecc01280550ea21e743b58a8d052628fc3dd8ad509ba02747f2804f00ba05345664055800e00a457086e915ba12ec3768a9d0766009419d80538e8a209c1fe86b7048a385452a40298d66001c01486f300a300b45669097004a2a740288a551fca109c2888a8c80a30d0c02887090af61e6c3418a6680a30d942718e1510661d4415a86cb1ee6299c16c8323151900b654e84bb000e00b456a8ea1151a069401280510e861e6c41292fb1f4e32a2028c6832046299a014c6c715be12ec19d80070dee2b740288acd005a2b542fa858d1d42180401488071519014619d909720b600944128827105e0e1c8108a8c809f425c01280070dd21bb456e8a9d1d4a0d5c202812d05ea28fc02e8a8c809b0c2403186228097012c01281b7002d012e01d80330422005a024c00f231200e2023c1c9005500460118010808b06fc01f4043886212fc35584e5019a0e0c1f584a70b4a0c34223830f0a8615cc17d402983a600a2000c0011d3d008e0008022808300046fd403f80022ec201ec001190500e60008dda806f00046f6403380023502017c0011c0d00b61b284e30aca20cc3a885eb035e18f426c4025804a29e2013c4bf0dde13fa010c0df1fe639da00fc3770f29006e0008d85002700040e880231c12000400981d1003e06fc59d8dfb17620004688853d1a82000400d80011bb634440768cd48037071c6164013800207440118e090002004c0e88b3b1a22425c6f64013800207440118e09000207440098b3b1b9a144c6dc40138002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34486 : (runProg 6 (evenMask 217) (s34486,get4 s34486 0) p34486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h36 h44 h56 h64 h76 h80 h83 h92 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R Z6862 u64 64),(R u1 Z3 1)⟩,⟨Z930,Z4728,Z930,Z930⟩,⟨Z1981,(R (R Z5375 u20 20) u36 36),Z1981,Z1981⟩,⟨Z2946,(R (R Z5858 u56 56) u120 120),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z172 76),Z4122,Z7531,(R u76 Z172 76)⟩,⟨(R u24 Z1203 24),(R Z4838 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),Z5498,(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R u44 Z3055 44),Z6092,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4332 u36 36),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1473 29),Z5096,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z5613 u36 36) u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3317,Z6278,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4556 u36 36),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5244,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R (R (R Z2654 u20 20) u36 36) u56 56),Z5741,(R (R (R Z2654 u20 20) u36 36) u56 56),(R (R (R Z2654 u20 20) u36 36) u56 56)⟩,⟨Z3564,(R Z6552 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,Z7087,(R u65 Z27 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z4774 u8 8) u36 36),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2071,(R (R (R Z5399 u20 20) u56 56) u120 120),Z2071,Z2071⟩,⟨Z2985,Z5966,Z2985,Z2985⟩⟩,⟨⟨(R u1 Z206 1),Z4180,Z7559,(R u1 Z206 1)⟩,⟨Z1307,(R Z4857 u8 8),Z1307,Z1307⟩,⟨(R u109 Z2324 109),(R Z5532 u36 36),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6146,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z420 1),Z4386,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1497 93),Z5145,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),Z5656,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3353,Z6384,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z708 80),(R Z4590 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1788 u36 36),Z5292,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2693 49),(R (R Z5762 u36 36) u103 103),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3619,Z6584,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3986 u8 8) u20 20),(R Z7249 u98 98),(R u65 Z62 65)⟩,⟨(R u24 Z1107 24),(R (R Z4796 u8 8) u20 20),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u44 Z2139 44),(R (R Z5427 u56 56) u120 120),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3006,Z6014,Z3006,Z3006⟩⟩,⟨⟨Z277,(R (R Z4240 u56 56) u120 120),(R (R Z7747 u64 64) u98 98),Z277⟩,⟨Z1351,(R (R Z4877 u8 8) u103 103),Z1351,Z1351⟩,⟨(R u109 Z2360 109),(R (R Z5555 u56 56) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3207,(R Z6192 u92 92),Z3207,Z3207⟩⟩,⟨⟨Z495,(R Z4432 u36 36),Z495,Z495⟩,⟨(R u93 Z1530 93),(R (R Z5188 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2529 49),(R (R Z5698 u56 56) u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3430,(R Z6428 u83 83),Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4652,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5314 u20 20),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2777,(R Z5787 u36 36),Z2777,Z2777⟩,⟨Z3680,Z6624,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4023 u8 8),(R Z7492 u83 83),(R u1 Z103 1)⟩,⟨(R u24 Z1151 24),(R Z4817 u8 8),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u44 Z2199 44),Z5461,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3034,(R Z6052 u83 83),Z3034,Z3034⟩⟩,⟨⟨Z298,(R Z4278 u20 20),Z298,Z298⟩,⟨Z1383,(R (R (R Z4900 u8 8) u56 56) u120 120),Z1383,Z1383⟩,⟨(R u45 Z2397 45),(R Z5588 u36 36),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3263,(R Z6232 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z534 u12 12),Z4503,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1567 29),Z5220,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2587 49),(R (R Z5721 u56 56) u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3493,(R Z6504 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4695 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1936,(R Z5347 u20 20),Z1936,Z1936⟩,⟨Z2831,(R (R (R Z5832 u56 56) u103 103) u120 120),Z2831,Z2831⟩,⟨Z3758,Z6683,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3820,Z6918,(R u1 Z11 1)⟩,⟨Z934,(R Z4754 u8 8),Z934,Z934⟩,⟨Z1990,(R (R Z5380 u20 20) u36 36),Z1990,Z1990⟩,⟨Z2959,(R (R Z5864 u56 56) u120 120),Z2959,Z2959⟩⟩,⟨⟨(R u76 Z178 76),Z4134,Z7537,(R u76 Z178 76)⟩,⟨Z1254,(R Z4842 u8 8),Z1254,Z1254⟩,⟨(R u45 Z2312 45),(R (R Z5505 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u44 Z3062 44),Z6106,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4340 u103 103),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1485 93),Z5104,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2496 49),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3321,Z6288,Z3321,Z3321⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4564 u36 36),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5253,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2668,Z5746,Z2668,Z2668⟩,⟨Z3582,(R Z6560 u98 98),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R (R Z7136 u64 64) u98 98),(R u65 Z31 65)⟩,⟨Z1065,(R (R (R Z4780 u8 8) u56 56) u120 120),Z1065,Z1065⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5405 u20 20),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2989,(R Z5986 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z227 65),Z4194,(R (R Z7611 u64 64) u83 83),(R u65 Z227 65)⟩,⟨Z1321,(R (R Z4861 u8 8) u36 36),Z1321,Z1321⟩,⟨(R u45 Z2330 45),Z5536,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6156,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u65 Z452 65),Z4401,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1501 29),(R Z5150 u36 36),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2516 113),Z5660,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3372,Z6392,Z3372,Z3372⟩⟩,⟨⟨Z722,Z4602,Z722,Z722⟩,⟨Z1801,Z5297,Z1801,Z1801⟩,⟨(R u113 Z2719 113),(R (R Z5766 u36 36) u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3635,Z6592,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3994 u8 8),(R Z7309 u92 92),(R u65 Z67 65)⟩,⟨Z1127,(R Z4800 u8 8),Z1127,Z1127⟩,⟨(R u44 Z2152 44),(R (R Z5439 u56 56) u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3018,Z6022,Z3018,Z3018⟩⟩,⟨⟨Z285,Z4250,(R (R Z7768 u64 64) u98 98),Z285⟩,⟨(R Z1356 u92 92),(R (R Z4882 u8 8) u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2364 109),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3232 u64 64),Z6200,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4455 u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1534 93),(R Z5194 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2549 113),(R (R Z5703 u56 56) u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3455,(R Z6436 u83 83),Z3455,Z3455⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4663,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5322 u20 20),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R Z2781 u120 120),Z5800,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3690,Z6660,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4030 u8 8),(R (R Z7512 u92 92) u98 98),(R u65 Z118 65)⟩,⟨(R u24 Z1158 24),(R Z4823 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2232,(R Z5466 u36 36),Z2232,Z2232⟩,⟨Z3041,(R Z6064 u98 98),Z3041,Z3041⟩⟩,⟨⟨Z320,(R Z4296 u20 20),Z320,Z320⟩,⟨(R Z1409 u92 92),(R Z5057 u20 20),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2420 109),Z5596,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3296,(R Z6252 u92 92),Z3296,Z3296⟩⟩,⟨⟨(R u76 Z542 76),Z4512,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1581 93),Z5228,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2591 49),(R Z5725 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3500,(R Z6520 u92 92),Z3500,Z3500⟩⟩,⟨⟨Z901,(R (R Z4709 u56 56) u120 120),Z901,Z901⟩,⟨Z1946,(R (R Z5353 u20 20) u36 36),Z1946,Z1946⟩,⟨(R (R Z2837 u103 103) u120 120),Z5840,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z3764,Z6694,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R (R Z7000 u64 64) u98 98),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),(R (R Z4760 u8 8) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1999,(R (R (R Z5386 u20 20) u56 56) u120 120),Z1999,Z1999⟩,⟨Z2973,(R (R Z5871 u56 56) u120 120),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z182 76),(R Z4152 u36 36),Z7542,(R u76 Z182 76)⟩,⟨Z1278,(R Z4847 u8 8),Z1278,Z1278⟩,⟨(R u109 Z2316 109),Z5521,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3072 44),(R Z6120 u83 83),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 Z388 80),Z4357,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1489 93),Z5126,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2502 49),(R (R Z5643 u56 56) u120 120),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3327,(R Z6360 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4572 u36 36),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1729,(R Z5260 u103 103),Z1729,Z1729⟩,⟨(R Z2675 u120 120),Z5750,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3591,(R (R Z6566 u64 64) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R Z7202 u83 83),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),(R (R Z4784 u8 8) u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2110 109),(R Z5411 u20 20),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2993,(R Z5992 u98 98),Z2993,Z2993⟩⟩,⟨⟨Z247,Z4211,(R (R (R Z7696 u64 64) u92 92) u98 98),Z247⟩,⟨Z1328,(R (R Z4867 u8 8) u36 36),Z1328,Z1328⟩,⟨(R u45 Z2334 45),(R Z5542 u36 36),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6166 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z466,(R (R Z4408 u56 56) u120 120),Z466,Z466⟩,⟨(R u29 Z1505 29),Z5163,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),(R Z5669 u36 36),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3384,(R (R Z6408 u83 83) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R Z748 u16 16),Z4620,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1814 u103 103),(R (R Z5303 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2742,(R Z5772 u36 36),Z2742,Z2742⟩,⟨Z3642,(R Z6600 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4003 u8 8),Z7314,(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),(R (R Z4805 u8 8) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2185 u108 108),(R (R Z5450 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3024,Z6030,Z3024,Z3024⟩⟩,⟨⟨Z290,(R Z4257 u20 20),(R Z7811 u64 64),Z290⟩,⟨Z1360,(R Z4887 u8 8),Z1360,Z1360⟩,⟨(R u45 Z2383 45),Z5572,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3242,Z6212,Z3242,Z3242⟩⟩,⟨⟨Z504,Z4467,Z504,Z504⟩,⟨Z1553,(R Z5207 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2555 113),(R Z5711 u36 36),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,(R Z6444 u83 83),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4677 u56 56) u120 120),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1894,(R (R Z5330 u20 20) u36 36),Z1894,Z1894⟩,⟨Z2785,(R (R Z5812 u56 56) u120 120),Z2785,Z2785⟩,⟨Z3730,(R Z6670 u64 64),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),(R (R (R Z4036 u8 8) u56 56) u120 120),(R Z7518 u92 92),(R Z139 u83 83)⟩,⟨Z1190,(R Z4827 u8 8),Z1190,Z1190⟩,⟨(R Z2238 u108 108),(R (R Z5477 u56 56) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3045,Z6072,Z3045,Z3045⟩⟩,⟨⟨Z329,(R Z4302 u20 20),Z329,Z329⟩,⟨Z1414,Z5072,Z1414,Z1414⟩,⟨Z2435,Z5601,Z2435,Z2435⟩,⟨Z3303,Z6258,Z3303,Z3303⟩⟩,⟨⟨(R u76 Z546 76),Z4531,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1591 93),Z5234,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2612 113),(R Z5731 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3506,(R (R Z6532 u64 64) u92 92),Z3506,Z3506⟩⟩,⟨⟨Z920,(R (R Z4714 u56 56) u120 120),Z920,Z920⟩,⟨Z1966,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1966,Z1966⟩,⟨(R u49 Z2895 49),(R (R Z5847 u56 56) u120 120),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3773,Z6704,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3855,(R Z7082 u83 83),(R u65 Z23 65)⟩,⟨(R (R (R Z1037 u83 83) u88 88) u92 92),(R Z4767 u8 8),(R (R (R Z1037 u83 83) u88 88) u92 92),(R (R (R Z1037 u83 83) u88 88) u92 92)⟩,⟨Z2032,(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),Z2032,Z2032⟩,⟨Z2979,Z5958,Z2979,Z2979⟩⟩,⟨⟨Z186,Z4172,Z7553,Z186⟩,⟨(R u93 Z1292 93),(R (R Z4851 u8 8) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2320 109),Z5527,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3089,(R Z6132 u98 98),Z3089,Z3089⟩⟩,⟨⟨(R u80 Z397 80),(R Z4381 u36 36),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1493 93),(R Z5140 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),(R (R Z5648 u56 56) u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3339,Z6371,Z3339,Z3339⟩⟩,⟨⟨Z671,(R Z4580 u36 36),Z671,Z671⟩,⟨(R Z1735 u36 36),(R (R Z5281 u56 56) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2680 u120 120),(R Z5755 u36 36),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3613,Z6572,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,Z7207,(R u1 Z41 1)⟩,⟨(R u24 Z1096 24),(R (R Z4790 u8 8) u20 20),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z2122 109),(R Z5416 u20 20),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2997,Z6006,Z2997,Z2997⟩⟩,⟨⟨Z267,Z4228,(R (R Z7726 u64 64) u92 92),Z267⟩,⟨Z1341,(R Z4873 u8 8),Z1341,Z1341⟩,⟨(R u45 Z2338 45),(R (R (R Z5547 u36 36) u56 56) u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3195,Z6178,Z3195,Z3195⟩⟩,⟨⟨(R Z483 u12 12),Z4420,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1509 29),(R (R Z5179 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3417,(R Z6416 u83 83),Z3417,Z3417⟩⟩,⟨⟨Z767,(R Z4640 u103 103),Z767,Z767⟩,⟨Z1851,(R (R Z5309 u56 56) u120 120),Z1851,Z1851⟩,⟨(R Z2757 u56 56),(R (R (R Z5779 u36 36) u56 56) u120 120),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3649,Z6612,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4012 u8 8) u36 36),(R Z7376 u64 64),(R u1 Z99 1)⟩,⟨Z1146,(R Z4811 u8 8),Z1146,Z1146⟩,⟨Z2189,(R Z5456 u103 103),Z2189,Z2189⟩,⟨Z3030,Z6038,Z3030,Z3030⟩⟩,⟨⟨Z294,(R Z4266 u20 20),Z7846,Z294⟩,⟨Z1370,(R (R (R Z4894 u8 8) u56 56) u120 120),Z1370,Z1370⟩,⟨(R u45 Z2393 45),(R (R Z5581 u56 56) u120 120),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3258,Z6220,Z3258,Z3258⟩⟩,⟨⟨Z524,Z4491,Z524,Z524⟩,⟨(R u29 Z1557 29),(R Z5214 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2577 49),(R Z5716 u36 36),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3467,(R (R Z6496 u92 92) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4688,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1920 u103 103),(R (R (R Z5336 u20 20) u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2807,(R Z5827 u103 103),Z2807,Z2807⟩,⟨Z3738,Z6678,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R Z4042 u8 8),(R Z7522 u98 98),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R (R Z1197 u83 83) u88 88),(R (R (R Z4834 u8 8) u56 56) u120 120),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R u44 Z2243 44),Z5491,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3049,Z6084,Z3049,Z3049⟩⟩,⟨⟨Z343,(R Z4312 u20 20),Z343,Z343⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R (R Z5084 u20 20) u56 56) u120 120),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u80 Z2476 80),Z5605,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3313,Z6270,Z3313,Z3313⟩⟩,⟨⟨Z554,Z4543,Z554,Z554⟩,⟨(R u93 Z1595 93),Z5240,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2649 u36 36) u56 56),Z5736,(R (R Z2649 u36 36) u56 56),(R (R Z2649 u36 36) u56 56)⟩,⟨Z3546,(R Z6540 u98 98),Z3546,Z3546⟩⟩,⟨⟨Z924,(R (R Z4719 u56 56) u120 120),Z924,Z924⟩,⟨Z1974,(R (R Z5363 u20 20) u36 36),Z1974,Z1974⟩,⟨(R u113 Z2933 113),Z5852,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3795,(R Z6712 u64 64),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3813,(R Z6873 u64 64),(R u1 Z6 1)⟩,⟨Z931,Z4729,Z931,Z931⟩,⟨Z1983,(R (R Z5376 u20 20) u36 36),Z1983,Z1983⟩,⟨Z2952,(R (R Z5859 u56 56) u120 120),Z2952,Z2952⟩⟩,⟨⟨Z174,Z4124,Z7533,Z174⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R (R Z4839 u8 8) u36 36),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),(R (R Z5499 u56 56) u120 120),(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨Z3056,Z6094,Z3056,Z3056⟩⟩,⟨⟨(R Z351 u103 103),Z4334,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1476 29),(R (R Z5098 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2491 49),(R Z5614 u36 36),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3318,Z6280,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4560 u36 36) u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5245,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2662,Z5742,Z2662,Z2662⟩,⟨Z3566,(R Z6554 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,Z7089,(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),(R Z4775 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5401 u20 20),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2986,Z5974,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z207 1),Z4184,Z7562,(R u1 Z207 1)⟩,⟨Z1310,(R Z4858 u8 8),Z1310,Z1310⟩,⟨(R u109 Z2325 109),Z5533,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3103 u92 92) u108 108),Z6148,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4388,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1498 93),Z5146,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2513 113),Z5657,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3355,Z6386,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z712 80),(R Z4592 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1789 u36 36),(R (R Z5294 u56 56) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2708 113),(R (R Z5763 u36 36) u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3620,Z6586,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3987 u8 8) u20 20),(R Z7271 u64 64),(R u65 Z63 65)⟩,⟨(R u24 Z1108 24),(R (R Z4797 u8 8) u20 20),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u44 Z2140 44),Z5432,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3009,Z6016,Z3009,Z3009⟩⟩,⟨⟨Z281,Z4244,(R (R Z7758 u64 64) u98 98),Z281⟩,⟨Z1353,(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2361 109),(R Z5559 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3208,(R Z6194 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z496 76),Z4436,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1531 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2530 49),Z5699,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3451,(R Z6430 u83 83),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4657 u56 56) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1867 u98 98),(R (R Z5317 u20 20) u36 36),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2778,(R Z5788 u36 36),Z2778,Z2778⟩,⟨Z3682,Z6654,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4024 u8 8),(R Z7493 u83 83),(R u1 Z104 1)⟩,⟨(R u24 Z1152 24),(R (R Z4818 u8 8) u103 103),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2204,Z5462,Z2204,Z2204⟩,⟨Z3035,(R Z6058 u92 92),Z3035,Z3035⟩⟩,⟨⟨Z299,(R Z4280 u20 20),Z299,Z299⟩,⟨Z1402,(R Z4901 u8 8),Z1402,Z1402⟩,⟨(R u45 Z2398 45),Z5592,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3291,(R Z6242 u83 83),Z3291,Z3291⟩⟩,⟨⟨(R Z536 u12 12),Z4504,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1568 29),Z5224,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2588 49),Z5722,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3495,(R Z6512 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4696 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1937,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1937,Z1937⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R (R Z5833 u56 56) u103 103) u120 120),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z3759,Z6684,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3822,Z6950,(R u1 Z12 1)⟩,⟨(R Z957 u20 20),(R Z4757 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1993,(R (R Z5381 u20 20) u36 36),Z1993,Z1993⟩,⟨Z2962,(R (R Z5865 u56 56) u120 120),Z2962,Z2962⟩⟩,⟨⟨Z179,Z4136,(R Z7538 u64 64),Z179⟩,⟨(R u29 Z1255 29),(R Z4843 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2313 109),Z5506,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u44 Z3066 44),Z6108,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z383,(R (R Z4353 u56 56) u120 120),Z383,Z383⟩,⟨(R u93 Z1486 93),(R Z5107 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2497 49),(R (R Z5634 u56 56) u120 120),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3323,(R Z6292 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z618,(R Z4566 u36 36),Z618,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5254 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2669,(R (R Z5747 u56 56) u120 120),Z2669,Z2669⟩,⟨Z3585,(R Z6562 u98 98),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,Z7165,(R u65 Z34 65)⟩,⟨(R u93 Z1070 93),(R Z4781 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5407 u20 20),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2990,(R Z5988 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z232 65),Z4196,(R Z7625 u83 83),(R u65 Z232 65)⟩,⟨Z1322,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u120 120),Z1322,Z1322⟩,⟨(R u45 Z2331 45),(R (R Z5538 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6158,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z455,Z4402,Z455,Z455⟩,⟨(R u29 Z1502 29),(R (R (R Z5153 u36 36) u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),Z5662,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3373,(R Z6398 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z724,Z4604,Z724,Z724⟩,⟨Z1811,(R (R Z5299 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u113 Z2720 113),(R Z5768 u36 36),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3637,Z6594,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3996 u8 8),(R Z7310 u98 98),(R u65 Z69 65)⟩,⟨Z1128,(R Z4802 u8 8),Z1128,Z1128⟩,⟨Z2156,Z5441,Z2156,Z2156⟩,⟨Z3020,Z6024,Z3020,Z3020⟩⟩,⟨⟨Z286,Z4252,(R Z7775 u64 64),Z286⟩,⟨(R Z1357 u92 92),(R Z4883 u8 8),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2365 109),Z5567,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3234 u64 64),Z6202,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4456 u56 56) u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1535 93),(R Z5196 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2550 113),(R Z5708 u36 36),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3456,(R Z6438 u83 83),Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4664,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1871,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1871,Z1871⟩,⟨(R Z2782 u120 120),(R (R Z5803 u56 56) u120 120),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3691,Z6664,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4032 u8 8),(R Z7513 u92 92),(R u65 Z125 65)⟩,⟨Z1161,(R Z4824 u8 8),Z1161,Z1161⟩,⟨Z2235,(R (R (R Z5469 u36 36) u56 56) u120 120),Z2235,Z2235⟩,⟨Z3042,Z6066,Z3042,Z3042⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4297 u20 20) u56 56) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1410 u83 83) u92 92),Z5058,(R (R Z1410 u83 83) u92 92),(R (R Z1410 u83 83) u92 92)⟩,⟨(R u109 Z2421 109),Z5597,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3297,(R Z6254 u98 98),Z3297,Z3297⟩⟩,⟨⟨(R u76 Z543 76),(R Z4521 u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1582 93),Z5229,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2602 113),(R Z5726 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3501,(R Z6524 u92 92),Z3501,Z3501⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4711 u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1948,(R Z5354 u20 20),Z1948,Z1948⟩,⟨(R (R Z2838 u103 103) u120 120),Z5842,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z3765,Z6696,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,Z7029,(R u65 Z20 65)⟩,⟨Z962,(R Z4761 u8 8),Z962,Z962⟩,⟨Z2001,(R Z5387 u20 20),Z2001,Z2001⟩,⟨Z2975,Z5935,Z2975,Z2975⟩⟩,⟨⟨Z183,Z4156,Z7543,Z183⟩,⟨(R u93 Z1281 93),(R Z4848 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2317 109),(R Z5522 u36 36),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3079,(R Z6126 u92 92),Z3079,Z3079⟩⟩,⟨⟨(R u80 Z390 80),Z4374,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1490 93),(R (R Z5134 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),Z5644,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3328,(R Z6362 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4573 u36 36) u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1730,(R (R Z5264 u56 56) u120 120),Z1730,Z1730⟩,⟨(R Z2676 u120 120),Z5751,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3593,(R (R Z6567 u64 64) u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R Z7204 u92 92),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),(R (R Z4785 u8 8) u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2115 109),(R (R (R Z5412 u20 20) u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2994,Z5994,Z2994,Z2994⟩⟩,⟨⟨Z255,(R Z4216 u36 36),(R (R Z7704 u64 64) u92 92),Z255⟩,⟨Z1329,(R (R Z4868 u8 8) u103 103),Z1329,Z1329⟩,⟨(R u45 Z2335 45),(R (R Z5543 u36 36) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,(R Z6168 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z476,Z4410,Z476,Z476⟩,⟨(R u29 Z1506 29),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2522,(R Z5671 u36 36),Z2522,Z2522⟩,⟨Z3385,(R (R Z6410 u83 83) u98 98),Z3385,Z3385⟩⟩,⟨⟨Z750,(R Z4624 u103 103),Z750,Z750⟩,⟨Z1815,Z5306,Z1815,Z1815⟩,⟨Z2751,(R (R (R Z5775 u36 36) u56 56) u120 120),Z2751,Z2751⟩,⟨Z3644,Z6606,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4004 u8 8),Z7318,(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),(R Z4806 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2186 u98 98) u108 108),Z5452,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3026,Z6032,Z3026,Z3026⟩⟩,⟨⟨Z291,(R Z4258 u20 20),(R Z7817 u64 64),Z291⟩,⟨Z1363,(R Z4888 u8 8),Z1363,Z1363⟩,⟨(R u45 Z2384 45),(R (R Z5573 u56 56) u120 120),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3244,Z6214,Z3244,Z3244⟩⟩,⟨⟨Z505,(R Z4474 u36 36),Z505,Z505⟩,⟨(R u29 Z1554 29),Z5208,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2557 113),(R (R (R Z5713 u36 36) u56 56) u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,(R (R Z6446 u64 64) u83 83),Z3463,Z3463⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4680 u56 56) u120 120),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u109 Z1905 109),(R (R Z5332 u20 20) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u120 120),(R (R Z5813 u56 56) u120 120),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3732,(R Z6672 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z141,(R Z4038 u8 8),(R Z7519 u92 92),Z141⟩,⟨Z1194,(R (R Z4828 u8 8) u36 36),Z1194,Z1194⟩,⟨(R Z2239 u108 108),Z5479,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3046,Z6078,Z3046,Z3046⟩⟩,⟨⟨Z332,(R Z4306 u20 20),Z332,Z332⟩,⟨Z1417,(R Z5073 u20 20),Z1417,Z1417⟩,⟨(R (R Z2459 u16 16) u64 64),Z5602,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3309,Z6260,Z3309,Z3309⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4538 u56 56) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1592 93),Z5235,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2613 113),Z5732,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3519,(R Z6534 u98 98),Z3519,Z3519⟩⟩,⟨⟨Z921,(R (R Z4715 u56 56) u120 120),Z921,Z921⟩,⟨(R Z1971 u98 98),(R Z5360 u20 20),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2921 113),(R (R Z5848 u56 56) u120 120),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3774,(R Z6706 u64 64),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3856,(R Z7084 u92 92),(R u65 Z24 65)⟩,⟨(R (R Z1038 u83 83) u88 88),(R Z4771 u8 8),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R Z5395 u20 20) u103 103),(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨Z2982,Z5960,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z4174 u56 56) u120 120),Z7554,(R u76 Z187 76)⟩,⟨(R u93 Z1293 93),(R Z4852 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2321 109),(R (R Z5528 u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3099 u108 108),Z6134,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4382 u36 36),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1494 93),Z5141,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2509 113),(R (R Z5649 u56 56) u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3341,Z6378,Z3341,Z3341⟩⟩,⟨⟨(R Z693 u16 16),(R Z4584 u36 36),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1736 u36 36),Z5282,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2682 49),(R (R (R Z5757 u36 36) u56 56) u120 120),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3614,Z6578,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,Z7209,(R u1 Z42 1)⟩,⟨(R u24 Z1098 24),(R (R Z4792 u8 8) u20 20),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u109 Z2128 109),(R Z5417 u20 20),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2998,Z6008,Z2998,Z2998⟩⟩,⟨⟨(R Z270 u8 8),Z4232,(R (R Z7731 u64 64) u92 92),(R Z270 u8 8)⟩,⟨Z1342,(R Z4874 u8 8),Z1342,Z1342⟩,⟨(R u45 Z2339 45),(R Z5549 u36 36),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3196,Z6180,Z3196,Z3196⟩⟩,⟨⟨(R u76 Z486 76),Z4423,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1510 29),(R (R Z5183 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2526 49),(R (R Z5689 u56 56) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3422,(R Z6418 u83 83),Z3422,Z3422⟩⟩,⟨⟨Z776,(R Z4641 u103 103),Z776,Z776⟩,⟨Z1854,Z5310,Z1854,Z1854⟩,⟨Z2768,(R (R (R Z5783 u36 36) u56 56) u120 120),Z2768,Z2768⟩,⟨Z3651,Z6614,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4013 u8 8),Z7390,(R u1 Z100 1)⟩,⟨(R Z1147 u88 88),(R Z4812 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2193 44),Z5457,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3031,Z6046,Z3031,Z3031⟩⟩,⟨⟨Z295,(R Z4270 u20 20),(R Z7848 u64 64),Z295⟩,⟨Z1376,(R Z4895 u8 8),Z1376,Z1376⟩,⟨(R u45 Z2394 45),(R (R Z5582 u56 56) u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3259,Z6222,Z3259,Z3259⟩⟩,⟨⟨Z528,Z4492,Z528,Z528⟩,⟨(R u29 Z1564 29),Z5216,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2578 49),(R Z5717 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3488,(R Z6498 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4691,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1924,(R Z5339 u20 20),Z1924,Z1924⟩,⟨(R Z2810 u56 56),(R (R (R Z5828 u56 56) u103 103) u120 120),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3739,Z6680,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4046 u8 8),(R Z7523 u98 98),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1198 u88 88),(R Z4835 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 Z2245 44),Z5493,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3050,Z6086,Z3050,Z3050⟩⟩,⟨⟨Z347,Z4314,Z347,Z347⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z5086 u20 20),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u80 Z2477 80),Z5606,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3314 u120 120),Z6272,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z557,Z4548,Z557,Z557⟩,⟨Z1606,Z5241,Z1606,Z1606⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z5737,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩,⟨Z3547,(R Z6546 u98 98),Z3547,Z3547⟩⟩,⟨⟨Z925,(R (R Z4720 u56 56) u120 120),Z925,Z925⟩,⟨(R Z1975 u98 98),(R Z5368 u20 20),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2934 113),(R (R Z5853 u56 56) u120 120),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3797,Z6798,Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3816,Z6876,(R u1 Z7 1)⟩,⟨Z932,Z4730,Z932,Z932⟩,⟨Z1984,(R (R (R (R Z5378 u20 20) u36 36) u56 56) u120 120),Z1984,Z1984⟩,⟨Z2953,Z5861,Z2953,Z2953⟩⟩,⟨⟨(R u76 Z175 76),(R Z4126 u20 20),Z7535,(R u76 Z175 76)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R Z4840 u8 8),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R u45 Z2297 45),(R (R Z5503 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u44 Z3060 44),(R Z6098 u64 64),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z352 u103 103),Z4336,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1483 29),Z5099,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2492 49),(R (R Z5621 u56 56) u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3319,Z6284,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4561 u36 36),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5246,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2663,(R (R Z5743 u56 56) u120 120),Z2663,Z2663⟩,⟨Z3575,(R Z6556 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,Z7093,(R u65 Z29 65)⟩,⟨(R u29 Z1050 29),(R (R Z4776 u8 8) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z2078 u103 103),(R Z5402 u20 20),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2987,(R Z5978 u83 83),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z213 1),Z4186,(R (R (R Z7587 u64 64) u83 83) u92 92),(R u1 Z213 1)⟩,⟨Z1311,(R (R Z4859 u8 8) u36 36),Z1311,Z1311⟩,⟨(R u109 Z2326 109),(R Z5534 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3104 u92 92) u108 108),Z6150,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4390 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1499 93),Z5147,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2514 113),Z5658,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3357,Z6388,Z3357,Z3357⟩⟩,⟨⟨Z714,Z4596,Z714,Z714⟩,⟨Z1799,Z5295,Z1799,Z1799⟩,⟨(R u113 Z2713 113),(R (R (R (R Z5764 u36 36) u56 56) u103 103) u120 120),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3632,Z6588,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3988 u8 8) u20 20),Z7285,(R u65 Z64 65)⟩,⟨(R u24 Z1111 24),(R (R Z4798 u8 8) u20 20),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u44 Z2150 44),Z5434,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3012,Z6018,Z3012,Z3012⟩⟩,⟨⟨Z282,Z4246,(R Z7761 u98 98),Z282⟩,⟨(R Z1354 u92 92),(R (R Z4880 u8 8) u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2362 109),(R Z5560 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3209,(R Z6196 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z497 76),Z4447,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1532 93),Z5190,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2531 49),Z5701,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3452,(R Z6432 u83 83),Z3452,Z3452⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4659 u56 56) u120 120),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5318 u20 20),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2779,(R (R (R Z5792 u56 56) u103 103) u120 120),Z2779,Z2779⟩,⟨Z3684,Z6656,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4026 u8 8),(R Z7495 u83 83),(R u65 Z115 65)⟩,⟨(R u24 Z1154 24),(R Z4819 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2209,Z5463,Z2209,Z2209⟩,⟨Z3037,(R Z6060 u92 92),Z3037,Z3037⟩⟩,⟨⟨Z300,(R Z4288 u20 20),Z300,Z300⟩,⟨(R (R Z1407 u83 83) u92 92),(R Z4902 u8 8),(R (R Z1407 u83 83) u92 92),(R (R Z1407 u83 83) u92 92)⟩,⟨(R u109 Z2409 109),Z5593,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3293,(R Z6244 u83 83),Z3293,Z3293⟩⟩,⟨⟨(R u76 Z539 76),Z4505,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1569 29),(R Z5225 u36 36),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2589 49),Z5723,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3496,(R Z6514 u92 92),Z3496,Z3496⟩⟩,⟨⟨Z883,Z4702,Z883,Z883⟩,⟨Z1940,(R Z5350 u20 20),Z1940,Z1940⟩,⟨(R Z2835 u120 120),(R (R (R Z5834 u56 56) u103 103) u120 120),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3762,Z6690,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,Z6951,(R u1 Z16 1)⟩,⟨(R Z958 u20 20),(R (R Z4758 u8 8) u36 36),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1995,(R Z5383 u20 20),Z1995,Z1995⟩,⟨Z2965,(R (R Z5869 u56 56) u120 120),Z2965,Z2965⟩⟩,⟨⟨Z180,Z4140,Z7540,Z180⟩,⟨(R u29 Z1260 29),(R (R (R Z4845 u8 8) u56 56) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2314 109),Z5516,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3067,Z6114,Z3067,Z3067⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4354 u56 56) u120 120),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1487 93),(R (R Z5111 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2498 49),Z5638,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3324,(R Z6350 u83 83),Z3324,Z3324⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4567 u36 36),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5256,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2670,(R (R Z5748 u56 56) u120 120),Z2670,Z2670⟩,⟨Z3586,(R Z6563 u98 98),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R Z7169 u64 64),Z35⟩,⟨(R u93 Z1076 93),(R Z4782 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2083,(R (R (R Z5408 u20 20) u56 56) u120 120),Z2083,Z2083⟩,⟨Z2991,(R Z5990 u98 98),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z233 65),Z4206,(R (R Z7629 u64 64) u83 83),(R u65 Z233 65)⟩,⟨Z1323,(R (R Z4865 u8 8) u36 36),Z1323,Z1323⟩,⟨(R u45 Z2332 45),Z5540,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6162,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z459,(R (R Z4405 u56 56) u120 120),Z459,Z459⟩,⟨(R u29 Z1503 29),Z5158,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2518 113),(R Z5666 u36 36),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3375,(R Z6400 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4608 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1812 u103 103),Z5300,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2731,(R (R (R Z5770 u36 36) u56 56) u120 120),Z2731,Z2731⟩,⟨Z3639,Z6596,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z3998 u8 8),Z7311,(R Z87 u98 98)⟩,⟨Z1139,(R (R Z4803 u8 8) u36 36),Z1139,Z1139⟩,⟨(R (R Z2183 u98 98) u108 108),Z5443,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3022,(R Z6026 u64 64),Z3022,Z3022⟩⟩,⟨⟨Z287,(R Z4254 u20 20),Z7789,Z287⟩,⟨Z1358,(R (R (R Z4885 u8 8) u56 56) u120 120),Z1358,Z1358⟩,⟨Z2381,(R (R Z5568 u56 56) u120 120),Z2381,Z2381⟩,⟨(R Z3235 u64 64),Z6204,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z501 76),Z4461,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1536 93),(R Z5202 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2552 113),(R (R Z5709 u36 36) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3458,(R Z6440 u83 83),Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4668,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u45 Z1873 45),(R Z5325 u20 20),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2783 u120 120),(R (R Z5807 u56 56) u120 120),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3726,Z6666,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4034 u8 8) u56 56) u120 120),(R Z7514 u92 92),(R u65 Z127 65)⟩,⟨Z1164,(R Z4825 u8 8),Z1164,Z1164⟩,⟨(R Z2236 u108 108),(R Z5473 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3043,Z6068,Z3043,Z3043⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R Z4298 u20 20) u56 56) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1411 u83 83) u92 92),Z5059,(R (R Z1411 u83 83) u92 92),(R (R Z1411 u83 83) u92 92)⟩,⟨(R u109 Z2424 109),(R Z5598 u36 36),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3300,(R Z6255 u98 98),Z3300,Z3300⟩⟩,⟨⟨(R u76 Z544 76),(R Z4523 u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1583 93),Z5230,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2603 113),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3503,(R Z6526 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4712 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1960,(R Z5357 u20 20),Z1960,Z1960⟩,⟨(R Z2839 u103 103),(R (R Z5843 u56 56) u120 120),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3767,(R Z6698 u64 64),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3850,Z7039,(R u65 Z21 65)⟩,⟨Z1031,(R (R (R Z4764 u8 8) u56 56) u120 120),Z1031,Z1031⟩,⟨Z2003,(R (R Z5391 u20 20) u103 103),Z2003,Z2003⟩,⟨Z2976,Z5954,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z184 76),Z4164,Z7544,(R u76 Z184 76)⟩,⟨(R u93 Z1286 93),(R (R Z4849 u8 8) u36 36),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2318 109),(R Z5524 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3080,(R Z6128 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z392,Z4376,Z392,Z392⟩,⟨(R u93 Z1491 93),Z5135,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),Z5646,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3335,Z6366,Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4576 u36 36) u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1733 u36 36),Z5267,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2677 u120 120),Z5752,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3595,(R (R Z6568 u64 64) u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R Z7205 u98 98),(R u1 Z39 1)⟩,⟨Z1091,(R (R Z4787 u8 8) u20 20),Z1091,Z1091⟩,⟨(R u109 Z2116 109),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2995,Z5996,Z2995,Z2995⟩⟩,⟨⟨Z256,Z4220,(R (R Z7711 u64 64) u92 92),Z256⟩,⟨Z1330,(R Z4869 u8 8),Z1330,Z1330⟩,⟨(R u45 Z2336 45),(R Z5544 u36 36),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3181 u64 64),Z6170,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z477,Z4413,Z477,Z477⟩,⟨(R u29 Z1507 29),(R (R Z5174 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2523 49),(R (R Z5676 u56 56) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3390,(R (R Z6412 u83 83) u98 98),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z755 80),(R Z4628 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1817 u103 103),(R (R Z5307 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2754,(R Z5776 u36 36),Z2754,Z2754⟩,⟨Z3645,Z6608,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4009 u8 8) u36 36),(R Z7319 u64 64),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z4809 u8 8) u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2187 u98 98),(R Z5454 u36 36),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3028,Z6034,Z3028,Z3028⟩⟩,⟨⟨Z292,(R Z4262 u20 20),Z7835,Z292⟩,⟨Z1368,(R (R (R Z4890 u8 8) u56 56) u120 120),Z1368,Z1368⟩,⟨(R u45 Z2385 45),(R (R Z5577 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3254,Z6216,Z3254,Z3254⟩⟩,⟨⟨Z510,(R Z4476 u36 36),Z510,Z510⟩,⟨(R u29 Z1555 29),Z5210,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,(R Z5714 u36 36),Z2575,Z2575⟩,⟨Z3464,(R (R Z6448 u64 64) u83 83),Z3464,Z3464⟩⟩,⟨⟨(R u80 Z827 80),Z4683,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u109 Z1906 109),(R Z5333 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,(R (R (R Z5819 u56 56) u103 103) u120 120),Z2787,Z2787⟩,⟨Z3733,Z6674,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4039 u8 8),(R Z7520 u92 92),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R (R Z1195 u83 83) u88 88),(R Z4829 u8 8),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R Z2240 u108 108),(R (R (R Z5484 u56 56) u103 103) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3047,Z6080,Z3047,Z3047⟩⟩,⟨⟨Z334,(R Z4308 u20 20),Z334,Z334⟩,⟨Z1420,(R Z5076 u20 20),Z1420,Z1420⟩,⟨(R u80 Z2470 80),Z5603,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3311 u120 120),Z6262,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4539 u56 56) u120 120),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1593 93),Z5238,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2615 113),(R (R Z5734 u56 56) u120 120),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3521,(R Z6536 u98 98),Z3521,Z3521⟩⟩,⟨⟨Z922,(R (R Z4716 u56 56) u120 120),Z922,Z922⟩,⟨(R Z1972 u98 98),(R Z5361 u20 20),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2927 113),(R (R Z5849 u56 56) u120 120),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3793,(R Z6708 u64 64),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3857,(R Z7085 u98 98),(R u65 Z25 65)⟩,⟨(R (R Z1039 u83 83) u92 92),(R Z4772 u8 8),(R (R Z1039 u83 83) u92 92),(R (R Z1039 u83 83) u92 92)⟩,⟨Z2067,(R (R Z5396 u20 20) u103 103),Z2067,Z2067⟩,⟨Z2983,Z5962,Z2983,Z2983⟩⟩,⟨⟨Z190,(R (R Z4175 u56 56) u120 120),Z7555,Z190⟩,⟨(R u93 Z1299 93),(R (R (R Z4855 u8 8) u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2322 109),Z5529,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3100 u92 92),Z6136,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z406,(R Z4383 u36 36),Z406,Z406⟩,⟨(R u93 Z1495 93),Z5142,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),Z5652,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3351,Z6380,Z3351,Z3351⟩⟩,⟨⟨(R Z694 u16 16),(R Z4587 u36 36),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1765,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2687 49),(R Z5760 u36 36),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3615,Z6580,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3984 u8 8),Z7213,(R u1 Z44 1)⟩,⟨(R u24 Z1099 24),(R (R Z4793 u8 8) u20 20),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2133,Z5422,Z2133,Z2133⟩,⟨Z2999,Z6010,Z2999,Z2999⟩⟩,⟨⟨Z275,(R (R Z4238 u56 56) u120 120),(R (R Z7740 u64 64) u98 98),Z275⟩,⟨Z1343,(R Z4875 u8 8),Z1343,Z1343⟩,⟨(R u109 Z2356 109),(R Z5550 u36 36),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3205,(R Z6182 u83 83),Z3205,Z3205⟩⟩,⟨⟨(R u76 Z488 76),Z4427,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1527 93),Z5186,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2527 49),Z5690,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3424,(R Z6420 u83 83),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4648 u103 103),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1863,Z5312,Z1863,Z1863⟩,⟨Z2769,(R (R (R Z5784 u36 36) u56 56) u120 120),Z2769,Z2769⟩,⟨Z3661,Z6616,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4016 u8 8),(R (R Z7490 u83 83) u92 92),(R u1 Z101 1)⟩,⟨Z1148,(R Z4815 u8 8),Z1148,Z1148⟩,⟨(R u44 Z2197 44),Z5458,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3032,Z6048,Z3032,Z3032⟩⟩,⟨⟨Z296,(R (R Z4274 u20 20) u36 36),Z296,Z296⟩,⟨Z1380,(R (R (R Z4898 u8 8) u56 56) u120 120),Z1380,Z1380⟩,⟨(R u45 Z2395 45),(R (R Z5583 u56 56) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3260,Z6224,Z3260,Z3260⟩⟩,⟨⟨Z529,(R (R Z4498 u56 56) u120 120),Z529,Z529⟩,⟨(R u29 Z1565 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2579 49),Z5718,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3489,(R Z6500 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4693 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1927,(R (R Z5342 u20 20) u36 36),Z1927,Z1927⟩,⟨(R Z2812 u56 56),(R Z5829 u103 103),(R Z2812 u56 56),(R Z2812 u56 56)⟩,⟨Z3741,Z6681,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R Z4047 u8 8),(R Z7525 u98 98),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨(R (R Z1199 u83 83) u88 88),(R Z4836 u8 8),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u44 Z2248 44),(R (R Z5495 u56 56) u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3051,Z6088,Z3051,Z3051⟩⟩,⟨⟨(R Z348 u103 103),Z4316,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z5087 u20 20),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u80 Z2481 80),Z5607,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3315 u120 120),Z6274,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z558,Z4551,Z558,Z558⟩,⟨(R (R Z1629 u16 16) u64 64),Z5242,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2652 u20 20) u36 36),(R (R Z5739 u56 56) u120 120),(R (R Z2652 u20 20) u36 36),(R (R Z2652 u20 20) u36 36)⟩,⟨Z3550,(R Z6548 u98 98),Z3550,Z3550⟩⟩,⟨⟨Z926,Z4724,Z926,Z926⟩,⟨(R Z1976 u98 98),(R (R Z5373 u20 20) u36 36),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2939 113),Z5856,(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3799,(R (R Z6838 u64 64) u92 92),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3818,Z6887,(R u1 Z9 1)⟩,⟨Z933,(R Z4753 u8 8),Z933,Z933⟩,⟨Z1987,(R (R Z5379 u20 20) u36 36),Z1987,Z1987⟩,⟨Z2958,(R (R Z5863 u56 56) u120 120),Z2958,Z2958⟩⟩,⟨⟨(R u76 Z176 76),(R Z4128 u20 20),Z7536,(R u76 Z176 76)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R Z4841 u8 8) u103 103),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R u45 Z2303 45),(R (R Z5504 u56 56) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3061,Z6102,Z3061,Z3061⟩⟩,⟨⟨Z380,(R Z4338 u103 103),Z380,Z380⟩,⟨(R u93 Z1484 93),Z5100,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2494 49),(R Z5627 u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3320,Z6286,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4563 u36 36),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5251,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2664,Z5744,Z2664,Z2664⟩,⟨Z3581,(R Z6558 u98 98),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R (R Z7106 u64 64) u83 83),(R u65 Z30 65)⟩,⟨(R u29 Z1051 29),(R Z4777 u8 8),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R (R Z5404 u20 20) u56 56) u120 120),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2988,(R Z5980 u83 83),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z221 65),Z4188,(R Z7599 u83 83),(R u65 Z221 65)⟩,⟨Z1317,(R (R (R Z4860 u8 8) u36 36) u103 103),Z1317,Z1317⟩,⟨(R u109 Z2328 109),Z5535,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6154,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4392 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,(R Z5148 u36 36),Z1500,Z1500⟩,⟨(R u113 Z2515 113),(R (R Z5659 u56 56) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3359,Z6390,Z3359,Z3359⟩⟩,⟨⟨Z715,Z4600,Z715,Z715⟩,⟨Z1800,Z5296,Z1800,Z1800⟩,⟨(R u113 Z2714 113),(R (R Z5765 u36 36) u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3633,Z6590,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3991 u8 8),(R Z7307 u83 83),(R u65 Z66 65)⟩,⟨Z1114,(R Z4799 u8 8),Z1114,Z1114⟩,⟨(R u44 Z2151 44),Z5436,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3017,Z6020,Z3017,Z3017⟩⟩,⟨⟨Z283,Z4248,(R (R Z7765 u64 64) u98 98),Z283⟩,⟨(R Z1355 u92 92),(R (R Z4881 u8 8) u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2363 109),(R Z5561 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3211,Z6198,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4454 u56 56) u120 120),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1533 93),Z5192,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2532 49),(R (R Z5702 u56 56) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3454,(R Z6434 u83 83),Z3454,Z3454⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4660 u56 56) u120 120),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1869 u108 108),(R Z5320 u20 20),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2780,(R (R Z5798 u56 56) u120 120),Z2780,Z2780⟩,⟨Z3689,Z6658,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4027 u8 8),(R Z7499 u83 83),(R u65 Z116 65)⟩,⟨(R u24 Z1155 24),(R (R (R Z4822 u8 8) u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2229,(R Z5464 u36 36),Z2229,Z2229⟩,⟨Z3038,(R Z6062 u98 98),Z3038,Z3038⟩⟩,⟨⟨Z315,(R Z4292 u20 20),Z315,Z315⟩,⟨(R (R Z1408 u83 83) u92 92),(R Z4903 u8 8),(R (R Z1408 u83 83) u92 92),(R (R Z1408 u83 83) u92 92)⟩,⟨(R u109 Z2411 109),(R (R Z5594 u56 56) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3294,(R Z6250 u92 92),Z3294,Z3294⟩⟩,⟨⟨(R u76 Z541 76),Z4508,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1580 93),(R Z5227 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),Z5724,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3498,(R Z6516 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z900,Z4706,Z900,Z900⟩,⟨Z1943,(R Z5351 u20 20),Z1943,Z1943⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z5839 u56 56) u120 120),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z3763,Z6692,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R (R Z6991 u64 64) u92 92),(R u1 Z18 1)⟩,⟨(R Z959 u20 20),(R Z4759 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1996,(R Z5384 u20 20),Z1996,Z1996⟩,⟨Z2970,(R (R Z5870 u56 56) u120 120),Z2970,Z2970⟩⟩,⟨⟨(R u76 Z181 76),Z4144,Z7541,(R u76 Z181 76)⟩,⟨(R u29 Z1261 29),(R Z4846 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2315 109),(R (R Z5517 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3068 44),(R Z6118 u83 83),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z386,(R (R Z4356 u56 56) u120 120),Z386,Z386⟩,⟨(R u93 Z1488 93),(R (R Z5123 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2499 49),(R (R Z5639 u56 56) u120 120),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3325,(R Z6358 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4568 u36 36),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5257,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2674,(R (R Z5749 u56 56) u120 120),Z2674,Z2674⟩,⟨Z3589,(R Z6564 u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,Z7174,(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),(R Z4783 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2084 45),(R Z5409 u20 20),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2992,(R Z5991 u98 98),Z2992,Z2992⟩⟩,⟨⟨Z244,Z4208,(R (R Z7632 u64 64) u83 83),Z244⟩,⟨Z1327,(R (R Z4866 u8 8) u36 36),Z1327,Z1327⟩,⟨(R u45 Z2333 45),Z5541,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6164,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z465,(R (R Z4406 u56 56) u120 120),Z465,Z465⟩,⟨(R u29 Z1504 29),(R (R Z5161 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2519 113),(R (R (R Z5668 u36 36) u56 56) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3382,(R (R Z6406 u83 83) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R Z747 u16 16),Z4612,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1813 u103 103),Z5302,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2734,(R Z5771 u36 36),Z2734,Z2734⟩,⟨Z3641,(R Z6598 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,(R Z4002 u8 8),Z7312,Z88⟩,⟨Z1140,(R Z4804 u8 8),Z1140,Z1140⟩,⟨(R (R Z2184 u98 98) u108 108),Z5447,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3023,(R Z6028 u64 64),Z3023,Z3023⟩⟩,⟨⟨Z289,(R Z4255 u20 20),Z7810,Z289⟩,⟨(R Z1359 u92 92),(R Z4886 u8 8),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2382,Z5570,Z2382,Z2382⟩,⟨Z3237,Z6210,Z3237,Z3237⟩⟩,⟨⟨Z502,Z4463,Z502,Z502⟩,⟨Z1552,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1552,Z1552⟩,⟨(R u113 Z2553 113),(R Z5710 u36 36),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3460,(R Z6442 u83 83),Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4671,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u45 Z1886 45),(R Z5328 u20 20),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2784 u120 120),(R (R Z5811 u56 56) u120 120),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3729,Z6668,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4035 u8 8) u56 56) u120 120),(R Z7516 u92 92),(R u65 Z129 65)⟩,⟨Z1167,(R Z4826 u8 8),Z1167,Z1167⟩,⟨(R Z2237 u108 108),Z5474,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3044,Z6070,Z3044,Z3044⟩⟩,⟨⟨Z326,(R (R (R Z4300 u20 20) u56 56) u120 120),Z326,Z326⟩,⟨(R Z1412 u83 83),(R (R Z5069 u56 56) u120 120),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R Z2433 u103 103),Z5599,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3302,(R Z6256 u98 98),Z3302,Z3302⟩⟩,⟨⟨(R u76 Z545 76),Z4527,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1590 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2604 113),(R Z5730 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3505,(R Z6528 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4713 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1964,(R Z5358 u20 20),Z1964,Z1964⟩,⟨Z2893,Z5846,Z2893,Z2893⟩,⟨Z3769,Z6702,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,Z7054,(R u65 Z22 65)⟩,⟨(R (R (R Z1036 u83 83) u88 88) u92 92),(R Z4765 u8 8),(R (R (R Z1036 u83 83) u88 88) u92 92),(R (R (R Z1036 u83 83) u88 88) u92 92)⟩,⟨Z2030,(R (R Z5392 u20 20) u103 103),Z2030,Z2030⟩,⟨Z2978,Z5956,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z185 76),Z4168,(R Z7545 u64 64),(R u76 Z185 76)⟩,⟨(R u93 Z1287 93),(R Z4850 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2319 109),Z5526,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3083,(R Z6130 u98 98),Z3083,Z3083⟩⟩,⟨⟨(R u80 Z394 80),Z4377,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1492 93),(R Z5138 u36 36),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),(R (R Z5647 u56 56) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3337,Z6368,Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4579 u36 36),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1734 u36 36),(R (R (R Z5273 u36 36) u56 56) u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2679 u120 120),(R (R Z5753 u36 36) u103 103),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3596,Z6570,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,Z7206,(R u1 Z40 1)⟩,⟨Z1095,(R (R (R Z4789 u8 8) u20 20) u36 36),Z1095,Z1095⟩,⟨(R u109 Z2121 109),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2996,Z5998,Z2996,Z2996⟩⟩,⟨⟨Z265,(R Z4224 u103 103),(R Z7725 u92 92),Z265⟩,⟨Z1332,(R (R (R Z4872 u8 8) u56 56) u120 120),Z1332,Z1332⟩,⟨(R u45 Z2337 45),(R Z5545 u36 36),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3182 u64 64),Z6172,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z478,Z4414,Z478,Z478⟩,⟨(R u29 Z1508 29),Z5176,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2524 49),(R Z5682 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3413,(R Z6414 u83 83),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1850,(R (R Z5308 u56 56) u120 120),Z1850,Z1850⟩,⟨(R Z2756 u56 56),(R Z5777 u36 36),(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3647,Z6610,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4010 u8 8) u36 36),(R (R Z7352 u64 64) u92 92),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),(R Z4810 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2188 u98 98) u108 108),Z5455,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3029,Z6036,Z3029,Z3029⟩⟩,⟨⟨Z293,(R Z4264 u20 20),Z7844,Z293⟩,⟨Z1369,(R Z4891 u8 8),Z1369,Z1369⟩,⟨(R u45 Z2386 45),Z5578,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3255,Z6218,Z3255,Z3255⟩⟩,⟨⟨Z512,Z4487,Z512,Z512⟩,⟨(R u29 Z1556 29),Z5213,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2576 49),(R Z5715 u36 36),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3465,(R (R Z6494 u92 92) u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4684,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1917 109),(R Z5335 u20 20),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2803,(R Z5823 u103 103),Z2803,Z2803⟩,⟨Z3735,Z6676,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R Z4040 u8 8),(R (R Z7521 u64 64) u92 92),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R (R Z1196 u83 83) u88 88),(R Z4831 u8 8),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2241,(R (R Z5490 u56 56) u120 120),Z2241,Z2241⟩,⟨Z3048,Z6082,Z3048,Z3048⟩⟩,⟨⟨Z340,(R Z4310 u20 20),Z340,Z340⟩,⟨Z1426,(R Z5082 u20 20),Z1426,Z1426⟩,⟨(R u80 Z2471 80),(R (R Z5604 u56 56) u120 120),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3312 u120 120),Z6264,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z551,(R (R Z4540 u56 56) u120 120),Z551,Z551⟩,⟨(R u93 Z1594 93),(R Z5239 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2628,Z5735,Z2628,Z2628⟩,⟨Z3545,(R Z6538 u98 98),Z3545,Z3545⟩⟩,⟨⟨Z923,(R (R Z4717 u56 56) u120 120),Z923,Z923⟩,⟨(R Z1973 u98 98),(R Z5362 u20 20),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2928 113),Z5851,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3794,(R Z6710 u64 64),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,Z7086,(R u65 Z26 65)⟩,⟨(R (R (R Z1040 u83 83) u88 88) u92 92),(R Z4773 u8 8),(R (R (R Z1040 u83 83) u88 88) u92 92),(R (R (R Z1040 u83 83) u88 88) u92 92)⟩,⟨Z2069,(R Z5397 u20 20),Z2069,Z2069⟩,⟨Z2984,Z5964,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4176 u56 56) u120 120),(R Z7556 u64 64),(R u1 Z195 1)⟩,⟨Z1304,(R Z4856 u8 8),Z1304,Z1304⟩,⟨(R u109 Z2323 109),Z5531,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3101 u92 92) u108 108),Z6138,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4384 u36 36),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1496 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),(R Z5653 u36 36),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,Z6382,Z3352,Z3352⟩⟩,⟨⟨(R Z695 u16 16),(R Z4588 u36 36),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1787 u36 36),(R Z5291 u103 103),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2688 49),(R (R Z5761 u36 36) u103 103),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3618,Z6582,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3985 u8 8) u20 20),(R (R Z7247 u64 64) u92 92),(R u1 Z45 1)⟩,⟨Z1105,(R (R (R (R Z4795 u8 8) u20 20) u56 56) u120 120),Z1105,Z1105⟩,⟨Z2136,(R Z5423 u103 103),Z2136,Z2136⟩,⟨Z3005,Z6012,Z3005,Z3005⟩⟩,⟨⟨Z276,(R (R Z4239 u56 56) u120 120),(R Z7745 u98 98),Z276⟩,⟨Z1350,(R (R Z4876 u8 8) u103 103),Z1350,Z1350⟩,⟨(R u109 Z2358 109),(R Z5551 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3206,(R Z6184 u83 83),Z3206,Z3206⟩⟩,⟨⟨(R u76 Z489 76),(R Z4430 u36 36),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1528 93),(R (R Z5187 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2528 49),(R (R Z5694 u56 56) u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3427,(R Z6426 u83 83),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4651,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5313 u20 20),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2770,(R (R (R Z5785 u36 36) u56 56) u120 120),Z2770,Z2770⟩,⟨Z3675,Z6620,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4020 u8 8) u103 103),(R (R Z7491 u83 83) u98 98),(R u1 Z102 1)⟩,⟨(R u24 Z1149 24),(R (R Z4816 u8 8) u36 36),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u44 Z2198 44),(R (R Z5460 u56 56) u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3033,(R Z6050 u83 83),Z3033,Z3033⟩⟩,⟨⟨Z297,(R (R Z4276 u20 20) u36 36),Z297,Z297⟩,⟨Z1381,(R (R (R Z4899 u8 8) u56 56) u120 120),Z1381,Z1381⟩,⟨(R u45 Z2396 45),Z5587,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3261,Z6228,Z3261,Z3261⟩⟩,⟨⟨Z531,(R (R Z4500 u56 56) u120 120),Z531,Z531⟩,⟨(R u29 Z1566 29),Z5219,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2586 49),Z5719,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3491,(R Z6502 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4694 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1931,(R Z5345 u20 20),Z1931,Z1931⟩,⟨Z2828,(R Z5831 u103 103),Z2828,Z2828⟩,⟨Z3756,Z6682,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R Z4048 u8 8),(R Z7529 u98 98),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨(R Z1200 u83 83),(R Z4837 u8 8),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u44 Z2254 44),Z5497,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3052,Z6090,Z3052,Z3052⟩⟩,⟨⟨(R Z349 u103 103),(R Z4331 u36 36),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1468 29),Z5093,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2482 u108 108),(R Z5608 u36 36),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3316 u120 120),Z6276,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z564,(R Z4553 u36 36),Z564,Z564⟩,⟨(R u80 Z1642 80),(R (R Z5243 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R (R Z2653 u20 20) u36 36) u56 56),Z5740,(R (R (R Z2653 u20 20) u36 36) u56 56),(R (R (R Z2653 u20 20) u36 36) u56 56)⟩,⟨Z3555,(R Z6550 u98 98),Z3555,Z3555⟩⟩,⟨⟨Z927,Z4727,Z927,Z927⟩,⟨Z1980,(R (R (R Z5374 u20 20) u36 36) u103 103),Z1980,Z1980⟩,⟨Z2942,(R (R Z5857 u56 56) u120 120),Z2942,Z2942⟩,⟨Z3800,(R (R Z6847 u64 64) u98 98),Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34486 ok34486)
