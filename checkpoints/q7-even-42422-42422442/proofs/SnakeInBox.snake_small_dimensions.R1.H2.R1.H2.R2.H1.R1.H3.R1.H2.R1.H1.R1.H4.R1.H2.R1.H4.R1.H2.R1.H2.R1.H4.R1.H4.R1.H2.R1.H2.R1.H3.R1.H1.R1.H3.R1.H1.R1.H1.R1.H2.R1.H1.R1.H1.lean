import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s16526 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 1130537656284774412) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 93696104730989123407855638) (lf 114360350015526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827037) (lf 1148555360443547838)) (node (node (lf 14161191059) (lf 138001058201656) (lf 14161191059) (lf 14161191059)) (lf 9224227824150015983770) (lf 16443580645) (lf 3195253)) (node (node (lf 125356406513796) (lf 1107976775717404680) (lf 125356406513796) (lf 125356406513796)) (lf 127008023044231) (lf 132507192058031) (lf 138550679928886)) (node (node (lf 131403519221927) (lf 1044916484659019796) (lf 131403519221927) (lf 131403519221927)) (lf 1712209) (lf 9298262528114529304756) (lf 9298059833138968330294))) (node (node (node (lf 13221601413) (lf 1130511268542185492) (lf 13221601413) (lf 13221601413)) (node (lf 135802505322663) (lf 8781587024572645507120) (lf 135802505322663) (lf 135802505322663)) (lf 6510321741) (lf 3440925)) (node (node (lf 954862087049461892) (lf 1130538759688732742) (lf 954862087049461892) (lf 954862087049461892)) (lf 12684992669) (lf 15638257831) (lf 3539327)) (node (node (lf 3288653833) (lf 936856480001851400) (lf 3288653833) (lf 3288653833)) (lf 57729259986953) (lf 62129856716849) (lf 138552156323916)) (node (node (lf 62125695688749) (lf 8781478923887937257494) (lf 62125695688749) (lf 62125695688749)) (lf 16309199059) (lf 140204310421719) (lf 9372026963314640552008))) (node (node (node (lf 598025) (lf 828753601303609382) (lf 598025) (lf 598025)) (node (lf 4362543157) (lf 114361557975096) (lf 4362543157) (lf 4362543157)) (lf 16980353181) (lf 3227973)) (node (node (lf 188425) (lf 1130537662861443182) (lf 188425) (lf 188425)) (lf 11806208975238779568176) (lf 132506789388489) (lf 1736788)) (node (node (lf 11745468587) (lf 16375513096) (lf 11745468587) (lf 11745468587)) (lf 1044949476249747652) (lf 132506722107568) (lf 105565196386356)) (node (node (lf 3691421747) (lf 6789194542823244169252) (lf 3691421747) (lf 3691421747)) (lf 990909030104334484) (lf 8121032761) (lf 85222083428360))) (node (node (node (lf 112711552966797) (lf 1130511270421233712) (lf 112711552966797) (lf 112711552966797)) (node (lf 516147) (lf 127556637229126) (lf 516147) (lf 516147)) (lf 1892581) (lf 3408225)) (node (node (lf 12684861581) (lf 1107967979624251400) (lf 12684861581) (lf 12684861581)) (lf 125907840344261) (lf 68727060930605) (lf 100067235512366)) (node (node (lf 103915728511117) (lf 91268994875406) (lf 103915728511117) (lf 103915728511117)) (lf 100344827939109294114947084) (lf 112434676557187077582389332) (lf 7822338316140471222316)) (node (node (lf 134702322573477) (lf 130852890460196) (lf 134702322573477) (lf 134702322573477)) (lf 999917328870719638) (lf 2056427) (lf 138002668584968)))) (node (node (node (node (lf 1138823) (lf 1130500273023090702) (lf 1138823) (lf 1138823)) (node (lf 101717107957911) (lf 11140956198) (lf 101717107957911) (lf 101717107957911)) (lf 1810587) (lf 3195139)) (node (node (lf 3557007381) (lf 16845832248) (lf 3557007381) (lf 3557007381)) (lf 8389140541) (lf 16443547813) (lf 3449251)) (node (node (lf 127005875364007) (lf 936845484885409800) (lf 127005875364007) (lf 127005875364007)) (lf 1035945575462789254) (lf 1144046262788374758) (lf 136352327729216)) (node (node (lf 131403384971431) (lf 9076536757075279380502) (lf 131403384971431) (lf 131403384971431)) (lf 6510223433) (lf 69827109511255) (lf 7896107289032050409536))) (node (node (node (lf 2617319431) (lf 1130537656821645332) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651925158) (lf 127555160834096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389369933) (lf 3309861)) (node (node (lf 5838921751) (lf 1130534362313244752) (lf 5838921751) (lf 5838921751)) (lf 4362592303) (lf 16577781959) (lf 105563585773596)) (node (node (lf 7046750217) (lf 936857579513495560) (lf 7046750217) (lf 7046750217)) (lf 7047028805) (lf 62129454063665) (lf 139652204838996)) (node (node (lf 4362477613) (lf 108861718052886) (lf 4362477613) (lf 4362477613)) (lf 1744981) (lf 9372063017957968363734) (lf 9150548947436481200212))) (node (node (node (lf 11476787339) (lf 1130512369261789222) (lf 11476787339) (lf 11476787339)) (node (lf 991289) (lf 12348915768) (lf 991289) (lf 991289)) (lf 8523604055) (lf 3211591)) (node (node (lf 466953) (lf 16846323828) (lf 466953) (lf 466953)) (lf 1441187618913452080) (lf 1117024664621465828) (lf 2031736)) (node (node (lf 15772016811) (lf 738667311950757900) (lf 15772016811) (lf 15772016811)) (lf 630859) (lf 16443662515) (lf 136353669906516)) (node (node (lf 12282388627) (lf 7231952429390097743908) (lf 12282388627) (lf 12282388627)) (lf 1098999269653250196) (lf 136905641238713) (lf 137999715434504))) (node (node (node (lf 918828892453707914) (lf 1130531061630828592) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1548443) (lf 8781695128555888640080) (lf 1548443) (lf 1548443)) (lf 1990887) (lf 3228003)) (node (node (lf 1573020) (lf 828752495148040200) (lf 1573020) (lf 1573020)) (lf 125908377247941) (lf 110016382146554406048989228) (lf 116559910174766)) (node (node (lf 846773498580123788) (lf 7674674275065304383502) (lf 846773498580123788) (lf 846773498580123788)) (lf 990906280989769924) (lf 136905641320661) (lf 8855355985369596788782)) (node (node (lf 134702591025317) (lf 8560081975002093977638) (lf 134702591025317) (lf 134702591025317)) (lf 9076798001593970114710) (lf 114852565098911132447113276) (lf 130852286480392)))) (node (node (node (node (lf 1089541) (lf 1130531059349127182) (lf 1089541) (lf 1089541)) (node (lf 135802505339063) (lf 8560118009296671146032) (lf 135802505339063) (lf 135802505339063)) (lf 1826971) (lf 3514795)) (node (node (lf 99516339626131) (lf 1130534361507938372) (lf 99516339626131) (lf 99516339626131)) (lf 8389107757) (lf 7986815079) (lf 3391869)) (node (node (lf 126455515504774) (lf 11811553288) (lf 126455515504774) (lf 126455515504774)) (lf 4899528773) (lf 1144046262788341934) (lf 117661166649416)) (node (node (lf 8781505959783715651750) (lf 91269531746326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 132505178579145) (lf 140204444672243) (lf 9150666030031676768320))) (node (node (node (lf 4765048839) (lf 10403102742) (lf 4765048839) (lf 4765048839)) (node (lf 9076653868811560468630) (lf 107764488110136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305037) (lf 3424565)) (node (node (lf 117657878806662) (lf 138004279427176) (lf 117657878806662) (lf 117657878806662)) (lf 12953575607) (lf 1908841) (lf 139648446742556)) (node (node (lf 3825508361) (lf 114356457701384) (lf 3825508361) (lf 3825508361)) (lf 5436416009) (lf 132507192074449) (lf 139654620758136)) (node (node (lf 106114751783085) (lf 10067214358) (lf 106114751783085) (lf 106114751783085)) (lf 64327135043605) (lf 9372063017957162926262) (lf 9372062998708729348180))) (node (node (node (lf 42334217805837) (lf 137999850242086) (lf 42334217805837) (lf 42334217805837)) (node (lf 136902151184565) (lf 8560181070686570725444) (lf 136902151184565) (lf 136902151184565)) (lf 17114587351) (lf 3391821)) (node (node (lf 1269907) (lf 792714901499052040) (lf 1269907) (lf 1269907)) (lf 12953526449) (lf 1117024664621449416) (lf 98967589650476)) (node (node (lf 59926672416781) (lf 7674737324360576057356) (lf 59926672416781) (lf 59926672416781)) (lf 128656552321162) (lf 9224480056519836713138) (lf 7527055302971760164908)) (node (node (lf 31339638464533) (lf 101166076067876) (lf 31339638464533) (lf 31339638464533)) (lf 7986667543) (lf 1121531563521933496) (lf 138000520839176))) (node (node (node (lf 95667109314694) (lf 11812429872) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564827) (lf 134154378182736) (lf 1564827) (lf 1564827)) (lf 7315726437) (lf 3211625)) (node (node (lf 1351717) (lf 1107975676205760520) (lf 1351717) (lf 1351717)) (lf 1026937276696404100) (lf 8523751535) (lf 100067638165556)) (node (node (lf 26941189316623) (lf 130851414065166) (lf 26941189316623) (lf 26941189316623)) (lf 990904631520952460) (lf 139104933028021) (lf 7379562419573154644020)) (node (node (lf 6936804533563976614036) (lf 7674674288259443916838) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 991319) (lf 1139548161054572732) (lf 138005219033096)))) (node (node (node (node (lf 4630683653) (lf 1130537656418992142) (lf 4630683653) (lf 4630683653)) (node (lf 100617327796375) (lf 8560181059691454447664) (lf 100617327796375) (lf 100617327796375)) (lf 2056395) (lf 3244303)) (node (node (lf 117110136348821) (lf 1130517868967493702) (lf 117110136348821) (lf 117110136348821)) (lf 16980123837) (lf 6912794663) (lf 3539325)) (node (node (lf 3825524773) (lf 101162317971464) (lf 3825524773) (lf 3825524773)) (lf 57729796874311) (lf 62129856946257) (lf 139651399532616)) (node (node (lf 8781505959233624260750) (lf 7231952421693516349462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 131956429430988) (lf 140204444672183) (lf 9150539933640156676168))) (node (node (node (lf 11208417415) (lf 1044925283906158628) (lf 11208417415) (lf 11208417415)) (node (lf 4362543159) (lf 9076689898154307928120) (lf 4362543159) (lf 4362543159)) (lf 16980353237) (lf 3408193)) (node (node (lf 963870385950048390) (lf 138004682096748) (lf 963870385950048390) (lf 963870385950048390)) (lf 17114325175) (lf 136905372803303) (lf 1490998)) (node (node (lf 7046897713) (lf 1108013059601661960) (lf 7046897713) (lf 7046897713)) (lf 128106595147973) (lf 132507124957392) (lf 8855392004271011168284)) (node (node (lf 105564995961004) (lf 6789149506826970382372) (lf 105564995961004) (lf 105564995961004)) (lf 134705007206597) (lf 8121147509) (lf 85221546491912))) (node (node (node (lf 112711552835723) (lf 1130537658029604902) (lf 112711552835723) (lf 112711552835723)) (node (lf 136351858475188) (lf 127556503011396) (lf 136351858475188) (lf 136351858475188)) (lf 123709958095056) (lf 3244369)) (node (node (lf 10478164998020038606860) (lf 828744798566531080) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 11953940565911115726917) (lf 1126030764498567338) (lf 123156845821996)) (node (node (lf 97318390292621) (lf 7305649321597894688782) (lf 97318390292621) (lf 97318390292621)) (lf 59928820162573) (lf 68727597867093) (lf 7379562415175108132908)) (node (node (lf 93091568025198314593337364) (lf 1044925280752042020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 118211661586583) (lf 1040507) (lf 138001863180296))) (node (node (node (lf 95667109314694) (lf 1130512370469748792) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056371) (lf 16375513196) (lf 2056371) (lf 2056371)) (lf 7315693637) (lf 3375473)) (node (node (lf 125906229502117) (lf 936839987327189000) (lf 125906229502117) (lf 125906229502117)) (lf 12027736550504451858438) (lf 8523735087) (lf 139650057355316)) (node (node (lf 97318524510375) (lf 7231952420594004721684) (lf 97318524510375) (lf 97318524510375)) (lf 7449747471) (lf 134705544077493) (lf 9298059832039456702516)) (node (node (lf 9002857884217955877012) (lf 101166210285606) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 794697) (lf 14093884496544365527102) (lf 1130504670935449612))))) (node (node (node (node (node (lf 1106053) (lf 10403020812) (lf 1106053) (lf 1106053)) (node (lf 93696104703966975552176150) (lf 1044926380263669798) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1810643) (lf 1148555359906676926)) (node (node (lf 12013723795) (lf 1130534360702631992) (lf 12013723795) (lf 12013723795)) (lf 4362575925) (lf 15638241477) (lf 3277173)) (node (node (lf 3691372583) (lf 11140382728) (lf 3691372583) (lf 3691372583)) (lf 126458200129735) (lf 140203907735727) (lf 139650191573046)) (node (node (lf 105015240155279) (lf 134150351650836) (lf 105015240155279) (lf 105015240155279)) (lf 5436448841) (lf 9298276040562678857908) (lf 8855392018564662329398))) (node (node (node (lf 11074183301) (lf 1130512368053829652) (lf 11074183301) (lf 11074183301)) (node (lf 135802505322647) (lf 114361021104176) (lf 135802505322647) (lf 135802505322647)) (lf 8389402717) (lf 3473693)) (node (node (lf 7822230220957683957892) (lf 16845946950) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16980091053) (lf 16577847527) (lf 1277980)) (node (node (lf 7046832167) (lf 1044942872669356040) (lf 7046832167) (lf 7046832167)) (lf 5436416069) (lf 62129722695761) (lf 131955623329876)) (node (node (lf 4362477615) (lf 9076626829067826954262) (lf 4362477615) (lf 4362477615)) (lf 14295916691) (lf 140204310323415) (lf 9372081006510169096264))) (node (node (node (lf 1138699) (lf 1130504672680280102) (lf 1138699) (lf 1138699)) (node (lf 466997) (lf 1044936275868319800) (lf 466997) (lf 466997)) (lf 1826911) (lf 3260741)) (node (node (lf 466967) (lf 1130538762373087342) (lf 466967) (lf 466967)) (lf 1441187619047702584) (lf 136904835899593) (lf 1753174)) (node (node (lf 11611234443) (lf 16509747208) (lf 11611234443) (lf 11611234443)) (lf 127556839325892) (lf 1990771) (lf 117661166649416)) (node (node (lf 12282405043) (lf 8560081973902582349860) (lf 12282405043) (lf 12282405043)) (lf 1098999269653364884) (lf 136905775554793) (lf 137998641561608))) (node (node (node (lf 774704907278172292) (lf 1130512369932877872) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1564861) (lf 13288439878) (lf 1564861) (lf 1564861)) (lf 1925349) (lf 3514795)) (node (node (lf 103914386137229) (lf 10066509832) (lf 103914386137229) (lf 103914386137229)) (lf 112713432342661) (lf 62129722466349) (lf 105564793733166)) (node (node (lf 6936768500368374268044) (lf 6789194530728616263694) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 114912724082885) (lf 112434676557187077582258228) (lf 9371864818334892130348)) (node (node (lf 103916265447589) (lf 6789194543922755797030) (lf 103916265447589) (lf 103916265447589)) (lf 1108007568553951382) (lf 2072701) (lf 127553751547912)))) (node (node (node (node (lf 1204359) (lf 828747553117241358) (lf 1204359) (lf 1204359)) (node (lf 135802102669491) (lf 130853024677926) (lf 135802102669491) (lf 135802102669491)) (lf 1827027) (lf 3219847)) (node (node (lf 5704491029) (lf 1130512371275055172) (lf 5704491029) (lf 5704491029)) (lf 4094074909) (lf 15369543845) (lf 3187075)) (node (node (lf 127005338427527) (lf 1044931877552914440) (lf 127005338427527) (lf 127005338427527)) (lf 126458200121478) (lf 9372026984762366017710) (lf 139650862661696)) (node (node (lf 131403384938639) (lf 90170020102166) (lf 131403384938639) (lf 131403384938639)) (lf 7584096337) (lf 69827109511223) (lf 9298059838636526469184))) (node (node (node (lf 4764803079) (lf 10403086356) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651925142) (lf 1071953475720282160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241755165) (lf 3211559)) (node (node (lf 118209782145171) (lf 1130537660848177232) (lf 118209782145171) (lf 118209782145171)) (lf 8523358271) (lf 16577781927) (lf 116558702215196)) (node (node (lf 3825606693) (lf 1044943972181000200) (lf 3825606693) (lf 3825606693)) (lf 4899512329) (lf 13577312605488510992464) (lf 131956428636256)) (node (node (lf 7583703085) (lf 114359276273686) (lf 7583703085) (lf 7583703085)) (lf 7852433477) (lf 9372063017957968363702) (lf 9150666041026793046100))) (node (node (node (lf 7453250302387237781643) (lf 1130517866820010022) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106115288719541) (lf 130854232637496) (lf 106115288719541) (lf 106115288719541)) (lf 1040479) (lf 3227975)) (node (node (lf 1261038683465875464) (lf 16846340214) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 12953575609) (lf 1080992019110461640) (lf 2064508)) (node (node (lf 1417261) (lf 6789194529629104635916) (lf 1417261) (lf 1417261)) (lf 15772262603) (lf 16577880275) (lf 138553498501216)) (node (node (lf 16308953267) (lf 8560118002699601379364) (lf 16308953267) (lf 16308953267)) (lf 1761367) (lf 136905708437736) (lf 91269867290632))) (node (node (node (lf 7527046286980775231620) (lf 138000521330736) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2056381) (lf 127557308317776) (lf 2056381) (lf 2056381)) (lf 1990891) (lf 3260771)) (node (node (lf 1835164) (lf 1044925280483049480) (lf 1835164) (lf 1835164)) (lf 1026937276964864197) (lf 110016824868412175078228012) (lf 131953073193006)) (node (node (lf 846771849111306380) (lf 8781478919489890746382) (lf 846771849111306380) (lf 846771849111306380)) (lf 8117504253868195217548) (lf 136905641320629) (lf 8855392014166615818286)) (node (node (lf 134702591025301) (lf 8781442903887011250214) (lf 134702591025301) (lf 134702591025301)) (lf 712789) (lf 139105000128732) (lf 138004682096648)))) (node (node (node (node (lf 872488965) (lf 137998239629326) (lf 872488965) (lf 872488965)) (node (lf 101717107859607) (lf 828759095707631664) (lf 101717107859607) (lf 101717107859607)) (lf 1728715) (lf 3547567)) (node (node (lf 117108525670547) (lf 1130537660042870852) (lf 117108525670547) (lf 117108525670547)) (lf 8389107741) (lf 7047274567) (lf 3416479)) (node (node (lf 126456052375686) (lf 891813885987192840) (lf 126456052375686) (lf 126456052375686)) (lf 57729259987013) (lf 1144045712696983726) (lf 123158724870216)) (node (node (lf 8781442908838841073806) (lf 6789194535126662774806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 132506252353741) (lf 136905775538391) (lf 7822338331533634011208))) (node (node (node (lf 10134610055) (lf 16845553686) (lf 10134610055) (lf 10134610055)) (node (lf 1515577) (lf 7674737348549831868472) (lf 1515577) (lf 1515577)) (lf 16980386013) (lf 3359031)) (node (node (lf 117659959222418) (lf 1071984265065775208) (lf 117659959222418) (lf 117659959222418)) (lf 12953575599) (lf 8121098345) (lf 1409068)) (node (node (lf 7046897701) (lf 13959299080) (lf 7046897701) (lf 7046897701)) (lf 57729796874249) (lf 132507192074417) (lf 139654889193596)) (node (node (lf 132503030849709) (lf 130851950936086) (lf 132503030849709) (lf 132503030849709)) (lf 134704470319301) (lf 9372058511608756486326) (lf 9372081013107238862932))) (node (node (node (lf 9887797121270128132100) (lf 1071947981182058534) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105565532897460) (lf 108864805060676) (lf 105565532897460) (lf 105565532897460)) (lf 1843297) (lf 3457357)) (node (node (lf 1269899) (lf 9932275720) (lf 1269899) (lf 1269899)) (lf 869299194305118384) (lf 7449976939) (lf 105564659515436)) (node (node (lf 59926403915789) (lf 8560226075896518934540) (lf 59926403915789) (lf 59926403915789)) (lf 1679437) (lf 2007157) (lf 7379508371979579588652)) (node (node (lf 64325255864357) (lf 107763145932836) (lf 64325255864357) (lf 64325255864357)) (lf 65426781003847) (lf 136905708339384) (lf 101165472088072))) (node (node (node (lf 9597698182) (lf 16845766704) (lf 9597698182) (lf 9597698182)) (node (lf 2056383) (lf 1071984262045859944) (lf 2056383) (lf 2056383)) (lf 7852597349) (lf 3244397)) (node (node (lf 3557138469) (lf 11006148616) (lf 3557138469) (lf 3557138469)) (lf 1026937276964839556) (lf 69826572574767) (lf 116560312827956)) (node (node (lf 61026184060967) (lf 82473304375316) (lf 61026184060967) (lf 61026184060967)) (lf 990906280989720716) (lf 136905641205973) (lf 9150449850652492824628)) (node (node (lf 9002857885867424759972) (lf 8560118003799113007142) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 794709) (lf 2089087) (lf 1269768)))) (node (node (node (node (lf 4630814725) (lf 16845488142) (lf 4630814725) (lf 4630814725)) (node (lf 135801968418983) (lf 108863462883376) (lf 135801968418983) (lf 135801968418983)) (lf 1663131) (lf 3408153)) (node (node (lf 810733704834072708) (lf 1044943975603830854) (lf 810733704834072708) (lf 810733704834072708)) (lf 12685058221) (lf 16040927463) (lf 3359103)) (node (node (lf 2617548809) (lf 1071957873766367240) (lf 2617548809) (lf 2617548809)) (lf 44535120453641) (lf 62129856946225) (lf 116561923440716)) (node (node (lf 1450033) (lf 7305739397988488773654) (lf 1450033) (lf 1450033)) (lf 131956429430984) (lf 136905775440087) (lf 9298113886230101524552))) (node (node (node (lf 13355901063) (lf 16845668388) (lf 13355901063) (lf 13355901063)) (node (lf 4362543159) (lf 108863999754296) (lf 4362543159) (lf 4362543159)) (lf 14832803997) (lf 3522881)) (node (node (lf 1543675913) (lf 138005084799084) (lf 1543675913) (lf 1543675913)) (lf 17114325167) (lf 132506789404873) (lf 1572928)) (node (node (lf 7046832137) (lf 15570108424) (lf 7046832137) (lf 7046832137)) (lf 128107132035271) (lf 1085498367650955440) (lf 136350985551916)) (node (node (lf 131953275027628) (lf 8560036937906308562980) (lf 131953275027628) (lf 131953275027628)) (lf 121510330671253) (lf 8121147497) (lf 137998104625160))) (node (node (node (lf 95118293049477) (lf 16845684774) (lf 95118293049477) (lf 95118293049477)) (node (lf 136352328261814) (lf 13154222148) (lf 136352328261814) (lf 136352328261814)) (lf 942181) (lf 3359067)) (node (node (lf 85837127663780156267462668) (lf 936831191234035720) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 11953940561512800755716) (lf 68727060930667) (lf 131952938975276)) (node (node (lf 95119232770189) (lf 8781388847497343172622) (lf 95119232770189) (lf 95119232770189)) (lf 59928551661581) (lf 68727597867061) (lf 7527172396562072010796)) (node (node (lf 101716973740197) (lf 9076843009546522525732) (lf 101716973740197) (lf 101716973740197)) (lf 135804653068487) (lf 2072827) (lf 108862053597192))) (node (node (node (lf 1543675923) (lf 1130517868027969592) (lf 1543675923) (lf 1543675923)) (node (lf 1400987) (lf 16509747308) (lf 1400987) (lf 1400987)) (lf 7315693605) (lf 3408241)) (node (node (lf 98967590576260) (lf 1044926379994693640) (lf 98967590576260) (lf 98967590576260)) (lf 127008023060679) (lf 140203907735787) (lf 105565330604086)) (node (node (lf 97318524510351) (lf 828743702544842772) (lf 97318524510351) (lf 97318524510351)) (lf 7449665551) (lf 9298276040563618513108) (lf 8855355988668131672116)) (node (node (lf 9002857885867424645268) (lf 108862791794726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 991329) (lf 140204310388927) (lf 1130512367516958732))))) (node (node (node (node (node (lf 1138821) (lf 747682759824424974) (lf 1138821) (lf 1138821)) (node (lf 93696104730989123407757334) (lf 9076843010646034153510) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1810635) (lf 9408965512754617893054)) (node (node (lf 7748434236364146507923) (lf 1130537659237564472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362575917) (lf 15638241445) (lf 3309941)) (node (node (lf 10847144912193109417990) (lf 828759092217905160) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 117661167575174) (lf 140203773485231) (lf 112163071557696)) (node (node (lf 131404458762415) (lf 6125057705276382412822) (lf 131404458762415) (lf 131404458762415)) (lf 6510223437) (lf 2023543) (lf 7527172407557188288576))) (node (node (node (lf 13221666949) (lf 1130517865612050452) (lf 13221666949) (lf 13221666949)) (node (lf 135801968320663) (lf 1044931877821808688) (lf 135801968320663) (lf 135801968320663)) (lf 8389369941) (lf 3490077)) (node (node (lf 954862087519248516) (lf 1044949473161969744) (lf 954862087519248516) (lf 954862087519248516)) (lf 16980091037) (lf 16040911047) (lf 95667980976156)) (node (node (lf 3825524745) (lf 107759387836424) (lf 3825524745) (lf 3825524745)) (lf 57729796874309) (lf 62129722695729) (lf 136353669906516)) (node (node (lf 7583703087) (lf 101165136543766) (lf 7583703087) (lf 7583703087)) (lf 16309215443) (lf 140204310192311) (lf 9371900864724097204300))) (node (node (node (lf 1006739467) (lf 882796796832153638) (lf 1006739467) (lf 1006739467)) (node (lf 532537) (lf 8781695115361749106744) (lf 532537) (lf 532537)) (lf 794719) (lf 3293509)) (node (node (lf 172041) (lf 16846274670) (lf 172041) (lf 172041)) (lf 1441187619047702576) (lf 136905372803273) (lf 1835104)) (node (node (lf 15772000427) (lf 6789077436038792790028) (lf 15772000427) (lf 15772000427)) (lf 127557309112518) (lf 7986913395) (lf 131954818023496)) (node (node (lf 12148170899) (lf 792723701618835492) (lf 12148170899) (lf 12148170899)) (lf 1098995421161226388) (lf 136905775554745) (lf 137998775795720))) (node (node (node (lf 918820095354028164) (lf 1130517867491098672) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1548467) (lf 135253218738246) (lf 1548467) (lf 1548467)) (lf 1990885) (lf 3162467)) (node (node (lf 8117414155484147122316) (lf 747687700647411720) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 125908377215173) (lf 68726792233005) (lf 109962840309806)) (node (node (lf 846773498580123812) (lf 96766553096206) (lf 846773498580123812) (lf 846773498580123812)) (lf 112713566560397) (lf 112434528969722038816768052) (lf 8855337970971087274030)) (node (node (lf 103916265447573) (lf 7305703377987562766374) (lf 103916265447573) (lf 103916265447573)) (lf 1108003719927611542) (lf 14020088513050675216444) (lf 138004279394312)))) (node (node (node (node (lf 1204363) (lf 882790748645785614) (lf 1204363) (lf 1204363)) (node (lf 105015777091751) (lf 7305739412282139934768) (lf 105015777091751) (lf 105015777091751)) (lf 1827019) (lf 3318163)) (node (node (lf 5704687637) (lf 1044942876092203076) (lf 5704687637) (lf 5704687637)) (lf 8389107765) (lf 1892455) (lf 3219847)) (node (node (lf 100067236438150) (lf 96764271394824) (lf 100067236438150) (lf 100067236438150)) (lf 1646665) (lf 1080995317913796782) (lf 112163608428616)) (node (node (lf 131404458745999) (lf 6789149499130388987926) (lf 131404458745999) (lf 131404458745999)) (lf 12396716473473078755400) (lf 66528440148023) (lf 9371846814931498893376))) (node (node (node (lf 4764852231) (lf 738675561106538518) (lf 4764852231) (lf 4764852231)) (node (lf 9076626847213796245654) (lf 130853695766576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8389369885) (lf 3457325)) (node (node (lf 118209782145159) (lf 1130538760359821392) (lf 118209782145159) (lf 118209782145159)) (lf 8523341879) (lf 15503777959) (lf 136349911810076)) (node (node (lf 3288637449) (lf 13288128520) (lf 3288637449) (lf 3288637449)) (lf 57729259970569) (lf 13577312605488510795824) (lf 138554572243056)) (node (node (lf 62126769446957) (lf 1044917584170647574) (lf 62126769446957) (lf 62126769446957)) (lf 5704818709) (lf 9372063017957968232630) (lf 9298239993616737894484))) (node (node (node (lf 1155085) (lf 1044926383417786406) (lf 1155085) (lf 1155085)) (node (lf 136901614297269) (lf 134152767569976) (lf 136901614297269) (lf 136901614297269)) (lf 15101321431) (lf 3293511)) (node (node (lf 237595) (lf 828739301008310280) (lf 237595) (lf 237595)) (lf 12953575601) (lf 1117020816129425608) (lf 2080894)) (node (node (lf 26941055082509) (lf 828739304498331660) (lf 26941055082509) (lf 26941055082509)) (lf 13758980235) (lf 16577880243) (lf 139654083887216)) (node (node (lf 1089971177462849682) (lf 828752498637864996) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 7986667591) (lf 1121531563521933496) (lf 137999849668616))) (node (node (node (lf 918828892453707908) (lf 1130534360165761072) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1564851) (lf 1071971067906326608) (lf 1564851) (lf 1564851)) (lf 133056612319460) (lf 3309923)) (node (node (lf 1835200) (lf 90167201529864) (lf 1835200) (lf 1835200)) (lf 954875284611965060) (lf 1957999) (lf 136351119769646)) (node (node (lf 846773498580074636) (lf 101164599672846) (lf 846773498580074636) (lf 846773498580074636)) (lf 936861435992506508) (lf 139104933028069) (lf 7084369478396991160372)) (node (node (lf 103915996881045) (lf 96768163708966) (lf 103915996881045) (lf 103915996881045)) (lf 794711) (lf 139105000128700) (lf 134150821412872)))) (node (node (node (node (lf 4630585349) (lf 1071941932995690510) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669479) (lf 8781478938181588418608) (lf 135802102669479) (lf 135802102669479)) (lf 2056403) (lf 3244301)) (node (node (lf 99516339626117) (lf 1130538759554515012) (lf 99516339626117) (lf 99516339626117)) (lf 12953559221) (lf 7047274535) (lf 3473789)) (node (node (lf 1035927981531652230) (lf 936849882931986440) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 40136939708425) (lf 1974385) (lf 131954818023496)) (node (node (lf 8781505959783715651726) (lf 9076590800270807924758) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 132506252353737) (lf 136905775538359) (lf 8855355999663247949896))) (node (node (node (lf 11208351879) (lf 747687708499165220) (lf 11208351879) (lf 11208351879)) (node (lf 3825655861) (lf 891813888537444408) (lf 3825655861) (lf 3825655861)) (lf 15101304989) (lf 3350935)) (node (node (lf 963870385950048390) (lf 15570526312) (lf 963870385950048390) (lf 963870385950048390)) (lf 17114341567) (lf 8121032777) (lf 1425454)) (node (node (lf 7046733833) (lf 127550597431304) (lf 7046733833) (lf 7046733833)) (lf 7047028745) (lf 132507191877809) (lf 7527046286976412385308)) (node (node (lf 132504104607919) (lf 135249997512726) (lf 132504104607919) (lf 132504104607919)) (lf 117112149942421) (lf 2039929) (lf 9150666042126304673878))) (node (node (node (lf 95118293049483) (lf 1130534359494672422) (lf 95118293049483) (lf 95118293049483)) (node (lf 1116998273120780468) (lf 8560226106682844512324) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1585320401457348688) (lf 3490125)) (node (node (lf 1286173) (lf 738672804676943880) (lf 1286173) (lf 1286173)) (lf 1613893) (lf 16040943819) (lf 109962706092076)) (node (node (lf 90673421238059478307651596) (lf 1044912086612508684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 59928820162629) (lf 68727597867123) (lf 8855247897879028072492)) (node (node (lf 64324987297813) (lf 8781541981979301953572) (lf 64324987297813) (lf 64324987297813)) (lf 65426780905495) (lf 136905574121656) (lf 138001057775624))) (node (node (node (lf 11678113930) (lf 882806692436803640) (lf 11678113930) (lf 11678113930)) (node (lf 1466539) (lf 130857453863016) (lf 1466539) (lf 1466539)) (lf 7047258181) (lf 3309933)) (node (node (lf 3557072901) (lf 792724797103849480) (lf 3557072901) (lf 3557072901)) (lf 1630279) (lf 7584210991) (lf 136351522422836)) (node (node (lf 61026184060943) (lf 738671709997269012) (lf 61026184060943) (lf 61026184060943)) (lf 7449747527) (lf 136905641205941) (lf 7527172400960118521908)) (node (node (lf 9002857885867424759956) (lf 828753598149492774) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 696393) (lf 14093884496544902529118) (lf 2056200)))) (node (node (node (node (lf 10000375941) (lf 747682760227078164) (lf 10000375941) (lf 10000375941)) (node (lf 135801968418967) (lf 8560226095687728234544) (lf 135801968418967) (lf 135801968418967)) (lf 9224371956932425629850) (lf 3375389)) (node (node (lf 954848892909928580) (lf 1130531063107223622) (lf 954848892909928580) (lf 954848892909928580)) (lf 12685058205) (lf 16577798375) (lf 3383707)) (node (node (lf 7046750245) (lf 12348489736) (lf 7046750245) (lf 7046750245)) (lf 7047028807) (lf 62129856913489) (lf 123158993305676)) (node (node (lf 3288719405) (lf 7674674279463350894614) (lf 3288719405) (lf 3288719405)) (lf 1728595) (lf 136905775440055) (lf 9371900862525073948744))) (node (node (node (lf 13356032135) (lf 792724804284579878) (lf 13356032135) (lf 13356032135)) (node (lf 466999) (lf 8560226100085774745656) (lf 466999) (lf 466999)) (lf 16980353229) (lf 3178821)) (node (node (lf 188437) (lf 1269868) (lf 188437) (lf 188437)) (lf 1581121) (lf 136904835915977) (lf 1638472)) (node (node (lf 7046897673) (lf 884744) (lf 7046897673) (lf 7046897673)) (lf 128107132035269) (lf 132507124760752) (lf 131953073193006)) (node (node (lf 131954281685166) (lf 747687705345048612) (lf 131954281685166) (lf 131954281685166)) (lf 134704470204565) (lf 8121147449) (lf 85221680726024))) (node (node (node (lf 112710479093893) (lf 828759098861748272) (lf 112710479093893) (lf 112710479093893)) (node (lf 136352328261812) (lf 8560226107782356140102) (lf 136352328261812) (lf 136352328261812)) (lf 942187) (lf 3318163)) (node (node (lf 10537312397) (lf 1044917583901540360) (lf 10537312397) (lf 10537312397)) (lf 11953940565910847266820) (lf 68726792478797) (lf 138550008840236)) (node (node (lf 103915728511141) (lf 7674593210272011567118) (lf 103915728511141) (lf 103915728511141)) (lf 100344827939109294114947140) (lf 66528305913909) (lf 7822320301741961707564)) (node (node (lf 101716973740181) (lf 127554355527716) (lf 101716973740181) (lf 101716973740181)) (lf 135804116066455) (lf 2089211) (lf 138001997414408))) (node (node (node (lf 10134659219) (lf 1044936279022436408) (lf 10134659219) (lf 10134659219)) (node (lf 2056363) (lf 134156391448686) (lf 2056363) (lf 2056363)) (lf 7852564549) (lf 3457393)) (node (node (lf 125356406571173) (lf 91266713174024) (lf 125356406571173) (lf 125356406571173)) (lf 118210990497927) (lf 132507192090799) (lf 112162400469046)) (node (node (lf 105015240155303) (lf 101165002326036) (lf 105015240155303) (lf 105015240155303)) (lf 12322920488879407054918) (lf 9298276040563618513076) (lf 7379562420672666271798)) (node (node (lf 1499191) (lf 8560226090190170095654) (lf 1499191) (lf 1499191)) (lf 991305) (lf 1148555360443678942) (lf 1044920335097200652))))) (node (node (node (node (node (lf 1204357) (lf 1130494775464869902) (lf 1204357) (lf 1204357)) (node (lf 101717107957927) (lf 127554489745446) (lf 101717107957927) (lf 101717107957927)) (lf 2056413) (lf 3187075)) (node (node (lf 1220629) (lf 12349300792) (lf 1220629) (lf 1220629)) (lf 4362575901) (lf 16443547845) (lf 3252619)) (node (node (lf 100617059360903) (lf 891809487940616200) (lf 100617059360903) (lf 100617059360903)) (lf 126457260597382) (lf 140203773452463) (lf 131954281152576)) (node (node (lf 131403519221903) (lf 8560027923010472411158) (lf 131403519221903) (lf 131403519221903)) (lf 7583965261) (lf 69827109511283) (lf 7822320312737077985344))) (node (node (node (lf 13221798021) (lf 1130534358286712852) (lf 13221798021) (lf 13221798021)) (node (lf 7010591510958326464662) (lf 8781695110963702595632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6241820701) (lf 3227941)) (node (node (lf 1237015) (lf 1130531063778312272) (lf 1237015) (lf 1237015)) (lf 4362592311) (lf 16040911015) (lf 98966515908636)) (node (node (lf 7046897703) (lf 13153894408) (lf 7046897703) (lf 7046897703)) (lf 44535120437257) (lf 62129722499121) (lf 138552693194836)) (node (node (lf 62126769446959) (lf 107762206408726) (lf 62126769446959) (lf 62126769446959)) (lf 14430134419) (lf 135805189939383) (lf 9298239989218691383372))) (node (node (node (lf 9597722763) (lf 1130511269750145062) (lf 9597722763) (lf 9597722763)) (node (lf 8120705081) (lf 127555697705016) (lf 8120705081) (lf 8120705081)) (lf 8523620447) (lf 3162439)) (node (node (lf 466965) (lf 1130538762775740532) (lf 466965) (lf 466965)) (lf 1441187619047669808) (lf 9150666052579048063176) (lf 1966192)) (node (node (lf 11745452171) (lf 6789140486433576091660) (lf 11745452171) (lf 11745452171)) (lf 127557309112516) (lf 16577896691) (lf 139651399532616)) (node (node (lf 16308936883) (lf 96768029491236) (lf 16308936883) (lf 16308936883)) (lf 9003002017000365523092) (lf 136905775456441) (lf 90170355646472))) (node (node (node (lf 918828891447050372) (lf 1044931880975925296) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548459) (lf 1044949470007853136) (lf 1548459) (lf 1548459)) (lf 1925351) (lf 3195235)) (node (node (lf 15101075613) (lf 792723697592205320) (lf 15101075613) (lf 15101075613)) (lf 117111478853765) (lf 110016824881924623630630988) (lf 112161863598126)) (node (node (lf 792728653582860428) (lf 7305739393590442262542) (lf 792728653582860428) (lf 792728653582860428)) (lf 114912724033677) (lf 112434676557187076642734132) (lf 9371846805035894243374)) (node (node (lf 101716973625493) (lf 7674638259462424887334) (lf 101716973625493) (lf 101716973625493)) (lf 1108007568553853078) (lf 14020088513050138345532) (lf 16845209608)))) (node (node (node (node (lf 80273610948740) (lf 1044920335231418382) (lf 80273610948740) (lf 80273610948740)) (node (lf 105015777091735) (lf 7674674293757002055728) (lf 105015777091735) (lf 105015777091735)) (lf 2056415) (lf 3482023)) (node (node (lf 46732801187861) (lf 138001863508036) (lf 46732801187861) (lf 46732801187861)) (lf 4094009373) (lf 7449944167) (lf 3375485)) (node (node (lf 126456052433063) (lf 1071953475719790600) (lf 126456052433063) (lf 126456052433063)) (lf 44535120453701) (lf 1144046262788374702) (lf 116561655005256)) (node (node (lf 7010555477762724118670) (lf 8560036930209727168534) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 123709085556937) (lf 69826975031351) (lf 8855392024062220468288))) (node (node (node (lf 4764917767) (lf 1130511268676403222) (lf 4764917767) (lf 4764917767)) (node (lf 9076653869361651826838) (lf 135251742343216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305045) (lf 3506477)) (node (node (lf 100065692762246) (lf 16846028880) (lf 100065692762246) (lf 100065692762246)) (lf 8523341871) (lf 9076870068535266164902) (lf 138548935098396)) (node (node (lf 7046832165) (lf 1044949469739221000) (lf 7046832165) (lf 7046832165)) (lf 7047094345) (lf 13577312605488242360368) (lf 138555109113976)) (node (node (lf 7583834161) (lf 127553416003606) (lf 7583834161) (lf 7583834161)) (lf 7852433429) (lf 9150697582724241866934) (lf 9298276022413756923988))) (node (node (node (lf 42333143932939) (lf 1130531060959739942) (lf 42333143932939) (lf 42333143932939)) (node (lf 136902151184567) (lf 7674737355146901635140) (lf 136902151184567) (lf 136902151184567)) (lf 17114603743) (lf 3342663)) (node (node (lf 1286299) (lf 9529573384) (lf 1286299) (lf 1286299)) (lf 12953559217) (lf 1117024664621465800) (lf 95669054717996)) (node (node (lf 59926672416805) (lf 101164465455116) (lf 59926672416805) (lf 59926672416805)) (lf 15772246155) (lf 16309182643) (lf 138555109113976)) (node (node (lf 1482805) (lf 8781478931584518651940) (lf 1482805) (lf 1482805)) (lf 5839052823) (lf 136905708437688) (lf 96767425511432))) (node (node (node (lf 1215997189164187654) (lf 1130537658700693552) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1564843) (lf 130855843250256) (lf 1564843) (lf 1564843)) (lf 1876069) (lf 3178857)) (node (node (lf 15033958556) (lf 1071946878649925640) (lf 15033958556) (lf 15033958556)) (lf 1026932878649892996) (lf 69826572574823) (lf 139649654702126)) (node (node (lf 1433647) (lf 1044913186124136462) (lf 1433647) (lf 1433647)) (lf 990906280989769868) (lf 139104933028053) (lf 7379517383576880857140)) (node (node (lf 134702322458773) (lf 7305739406784581795878) (lf 134702322458773) (lf 134702322458773)) (lf 712777) (lf 139104999932092) (lf 138005084798984)))) (node (node (node (node (lf 4630618117) (lf 1130534357884059662) (lf 4630618117) (lf 4630618117)) (node (lf 135802102669463) (lf 101166881374256) (lf 135802102669463) (lf 135802102669463)) (lf 1728667) (lf 3326221)) (node (node (lf 117108525670533) (lf 16845930564) (lf 117108525670533) (lf 117108525670533)) (lf 12953559213) (lf 7986798663) (lf 3506557)) (node (node (lf 3288653861) (lf 1044936275599491080) (lf 3288653861) (lf 3288653861)) (lf 5436416071) (lf 62129856946281) (lf 138551887888456)) (node (node (lf 8781505959783715618958) (lf 96767089967126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 131955422757064) (lf 140204444672215) (lf 7896161336625625464904))) (node (node (node (lf 13355835527) (lf 828752501791981604) (lf 13355835527) (lf 13355835527)) (node (lf 3825655861) (lf 8781541992974418231352) (lf 3825655861) (lf 3825655861)) (lf 14832804045) (lf 3375425)) (node (node (lf 117659959222406) (lf 16846225512) (lf 117659959222406) (lf 117659959222406)) (lf 12819292335) (lf 108807751488355205487820872) (lf 1474612)) (node (node (lf 3825606665) (lf 1071984262045827080) (lf 3825606665) (lf 3825606665)) (lf 114912455614661) (lf 132506789224625) (lf 7379562406379015110684)) (node (node (lf 132504104607917) (lf 6494001601647080685604) (lf 132504104607917) (lf 132504104607917)) (lf 134704470319253) (lf 66528440393833) (lf 9372026971011221946454))) (node (node (node (lf 112710479093899) (lf 1098969578946330662) (lf 112710479093899) (lf 112710479093899)) (node (lf 1116998273120780468) (lf 114362363281476) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 15101321425) (lf 3359055)) (node (node (lf 10478164998020038606868) (lf 747680004065902600) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 46734412161093) (lf 16040943787) (lf 112161729380396)) (node (node (lf 97318390292645) (lf 82472901722126) (lf 97318390292645) (lf 97318390292645)) (lf 44535388872717) (lf 68727329415221) (lf 9297969755648862617644)) (node (node (lf 93089501971846011145191444) (lf 114360215797796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 135804116164807) (lf 1024123) (lf 107762541953032))) (node (node (node (lf 11678113926) (lf 1130511270958104632) (lf 11678113926) (lf 11678113926)) (node (lf 1466523) (lf 15972810860) (lf 1466523) (lf 1466523)) (lf 7852630117) (lf 3285391)) (node (node (lf 10773348927599370608644) (lf 828753594659684360) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 5839069255) (lf 8523735143) (lf 138550545711156)) (node (node (lf 61026049777679) (lf 6789194534027151147028) (lf 61026049777679) (lf 61026049777679)) (lf 5436399631) (lf 136905641074869) (lf 7822320306140008218676)) (node (node (lf 9002839869819446395028) (lf 8781478932684030279718) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 991317) (lf 14093884496544902398014) (lf 747682759690207244)))) (node (node (node (node (lf 11074117765) (lf 1130504671472320532) (lf 11074117765) (lf 11074117765)) (node (lf 105015642742935) (lf 936845486764720176) (lf 105015642742935) (lf 105015642742935)) (lf 6510321749) (lf 3391773)) (node (node (lf 954862087519248530) (lf 1130537660177088582) (lf 954862087519248530) (lf 954862087519248530)) (lf 16980091061) (lf 15638257863) (lf 3408255)) (node (node (lf 3825606695) (lf 891820483057057800) (lf 3825606695) (lf 3825606695)) (lf 4899528713) (lf 62129856913457) (lf 131955086458956)) (node (node (lf 35737416622125) (lf 828744802056470550) (lf 35737416622125) (lf 35737416622125)) (lf 14430150867) (lf 136905775308983) (lf 9298122893429356281928))) (node (node (node (lf 4899020805) (lf 1130500274633703462) (lf 4899020805) (lf 4899020805)) (node (lf 4362543157) (lf 8781587028970692018232) (lf 4362543157) (lf 4362543157)) (lf 14832738461) (lf 3195205)) (node (node (lf 3825393673) (lf 2056300) (lf 3825393673) (lf 3825393673)) (lf 11806208975238779568176) (lf 136905372803301) (lf 1671244)) (node (node (lf 3154485291) (lf 15972810760) (lf 3154485291) (lf 3154485291)) (lf 114362699792580) (lf 1085498367650955440) (lf 139649654702126)) (node (node (lf 131954281685164) (lf 91270471270436) (lf 131954281685164) (lf 131954281685164)) (lf 1098999269653364932) (lf 8121131113) (lf 137998238859272))) (node (node (node (lf 112711552835717) (lf 1130504673351368752) (lf 112711552835717) (lf 112711552835717)) (node (lf 516157) (lf 114362497499206) (lf 516157) (lf 516157)) (lf 1594336947366314084) (lf 3375457)) (node (node (lf 12684861589) (lf 82470620020744) (lf 12684861589) (lf 12684861589)) (lf 117111747322053) (lf 68727060930637) (lf 139649520484396)) (node (node (lf 97318390243469) (lf 8781397854696597929998) (lf 97318390243469) (lf 97318390243469)) (lf 100344237589254090412032012) (lf 68727329169461) (lf 9298059827641410191404)) (node (node (lf 99517816152213) (lf 11006738468) (lf 99517816152213) (lf 99517816152213)) (lf 1108007568553951430) (lf 2056435) (lf 114359611817992))) (node (node (node (lf 12013707411) (lf 1130531062167699512) (lf 12013707411) (lf 12013707411)) (lf 2056347) (lf 6778560549) (lf 3482023)) (node (node (lf 125355869642884) (lf 1071947978161569800) (lf 125355869642884) (lf 125355869642884)) (lf 127007083520135) (lf 140203907735783) (lf 136351656640566)) (node (node (lf 97318524477583) (lf 114359142055956) (lf 97318524477583) (lf 97318524477583)) (lf 12322920488879407054862) (lf 9298276040563618382004) (lf 9150449851752004452406)) (node (node (lf 65424633159703) (lf 8781587019075087368230) (lf 65424633159703) (lf 65424633159703)) (lf 104576584825608356753915930) (lf 1148555360443678910) (lf 137998105411596))))))
set_option maxRecDepth 524288 in
private def p16526 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17aa5b2c45301d92d8e2388523096d2d86252830a967f10bc1e04af7885e1072574c43106d11a2600b868895c7098c1184a7f89060bba4eac01907cd256e24e85c3167125660e4808486d70f04209836a8cb31964320469d877a143a349c34d00951a261ab8ae88d0f1a1c4ac837913a91a1e1bb837512b519fe0c0867b894e0442184c4ad061119e62558af68cdb175c33d466b8bc229fa331c51b167d19762eb8ae281af033406b45e98bae17a206cc0cd01b1036e06680da8bef17642fb45f58bb217d232ac5d70cf117962eb85e48bcf175c2f345f98bb217e21ddc329077518d633186548c2f18d430b464d8cba1932329c67f0ca518c634486308ca31a4c32843ff8d3a0ffa319c69d0c651966343865888bf19b422f46698cd6117a32dc66908bd0ffe32d83fe96bf1294181402b863e00aa57ac5df15e92b662ed8ad8877300e41dc4b5d89422b4a042c0d1010915462ef85508bfb17742fe46018bba1802301c5dd0c05039606780e489b3178426c45ed8bb617b22f5c5db0bd517c62ed85f08a230a4c2884225807208921eec4a907b92c7e01c8b1e87af00d41eb4ae585722b9208ac03d02292a4e21e8a9296b70d9c177426784ea09bc114416d873e0f7a0b3c16704ce05b25acc517096d0eee00c83ba96af12941834b55844602ba5a9c1bd150a06fa543c2b7150d2aee1038280844b089455d4b51822604441038178877711d411743b587760ed25a7c42f08b12d361e782f8969708542634b498426131a5a3c03706152c9e2558b26956700f4559422187b608821eec03b07ba0c225a2c4370785197e223865e96872cdc2654b41857a03a259fc15108f20d6c2744b3d85a206fa59dc06101392ce62a385a8879311ac28643c5878a100c1e4464b8b3e0f9230cc6190c952cde231850c966b12742644b33882610341ef4b31899211b40a484fd03292cbe133818e965b07940ee828089d3134c2744b2b81ba03a21ebc17f15a108861eb841c805700ac58d421b84360884140468d8672132a333c209041e0a02322c68d0cce117a306c60d0c892ca624f833909061332035c00d00d52c9e10a8112964b005416e4b2382920a02051c0e301452c8600a83e6963f12841dc4b1d81ba00740364b1b892e0f3417c4b1982c205641404b178b5a16bc2518ae0962b10341b44b13894616cc235851287cf11f41d582dc87cb0f9420583e6957b00f455e4b11873e0f8a587c547090e11b2117c3ad05b908b6116826d045d2c3624085c909992c2e2bd81c70afd186634386189613001c00180ae960f000c0584b0588d205fc01a8110955700dc18341fb8b2e166405941f783f609940fb44c7807a2aaa05bc33d0906131a059c0b7001602ca581c01f01f51dce12482450ee5160e03e809a8aff160c232857e8c5b19fc31643b5876a1072580c04700c52bfe2a384870af92bf6108820b05012bee15b822695f301f40584a2180fa0282038c04700e116c602380668b5b16b423485b0943f287c510851714392b7e1598ade95ef16ac2d4822507c12bd61d0855095e71924340c68d0d012bc6023807295df050c007468380620be233bc6770d052bb60e182808abb129c236455b8ab61bdc2ac86f28ab7156c2ae872695d705040c7454b88da177c2a5841c8d17126c26446298c5203da323c68b0c8d2ba623a832505b501260a0804900e101b603e809c80d301a4002806c95cf10dc16f836a95cb177422885a50c012b8e14884e50bcd17be2ee8299086617ba570c44f15b52b7e0a081b103292b762ed84390ade17c233dc42909be19ea56dc5dd056a180a56cc43d0bdd02961c584f114dd027e04f80070149182e01282ec8c130034005807280030004305860895af00ec56b465f88aa17e4312865e95af0f7455a4ad589060baa569c48509950ee6109811287670ecc1dc841c95a312840884acf81da10d40744acd83960a02565c43706dd2b260e182288c0b17743024817804e003a342c39f083918363068684902b205c40a841c958f122c01382ee958b19743224ac3801a01c2560c53703792afe19d817d893e0c1a025c0d3009505e60be817905012af62568306957712ac0894ab980fa02ba55bc43707812ad6254830a95532aa422a4ab3895a0c2a08ac4ad02292ac632086158d0e185232bc69d0cad19ce3438672955f10cc14f8aad8bb617ba31fc68d0c7d2aae2568112955318dc33046298c8a19743144aa7852e2a52552c6310d1218822ffc5dd0bfd2a8e31f868d0ce12a8606980728cf3156c14685e48a5b19e429644d182820642267c4cf08c2134254fc46908d6142254ec46108c6142234dc2c70d2d19f60268a948a5f14bc33cc69b0d3a19e2307c60f0cf92a6e312868e9533176422584f10be92a461458a90952f09d40cc4a95828205a2549c5db054617c2288c5d70a212a462eb842d0ab61792547c66505852a3631c861f8d26187a3afc289050a1d7a545c0870aa60f0a544c4a500760c1a543c1c3150b050414d82809507033421680d68ccb18dc31c4511885a1792287c48705e101de28784670a2101d603a800900ed18ee35082c10c27184c31d46078c0e199422f4691873e0f0a33dc52d0bce19ec31bc6930d21189634e869a8c230a6c0b242c98d361a7431b42c78c22189212fc2c904be0b1a540c34b06d129fe26c827b0839) (q (ReplayFast.packedGroup 6 0x46c41c47c1825204d441a47bd90fa04a442047b98f9604743e34763827a049442647618b8e2cd23adc4a30a191d5e2448b9e8eab12145be475184f609a406780d300ca01a400f81648e6b0344069803d001d1bae0c380748cb3059420d80cf0812034c034806300420da2313cb9f0202079c1e146158cb20b6a23dc42d0526179a1e3c03d17110ec606780e8862b0c5441e813b10990c56090812910cd07461f1830a8343074418a86d303421c1a18ac19f034e1b6a173c0cf01d5074637586cf035a1b8a07bc0250b0503c606880cf00460272008c01110e102de31482da8023004445e40798a620e5a008c26904f605a460d807903a2200c0a880f705ce00441ad87630fae009418a83530812105c56a80b7078500460e88079183609a413d816910060b9c5ab87db02a200441d887630fae00943e080f10c4e18541e38aa10f790f1e02280528763106c20482d506220dc43ad42e79836074440180f7083610241d882d506b60dc417343b18ec61f5c19e8315825e1f8a173c30d18360744134827b02d2200c0a88aa10f7a1fdc17340f782a209a413d81690836102407b42e7819e1cd43eb80250f820b9c045876081ef0dbc3ef83590dad03c623d80f102a203dc0958c1d025e07543e984a70fc62c343f641d1900601e460d826904f605a41d881d1078e0c5409d8aa1101d0c5609d8315111a009c0968838862b0c543fb43c7878e04ec44d446b86b60cb416d43c7883610242528307061a0cdc1b883c7154205443a8880c878f1fdc40a41d1876207441ac813b11490ec609683b083a30544134827b02d2106c204836f0dad02de1a98ad5093609a429880b70b9215dc56e83c7110e074441543c78eaa137c3ab43b188d630740a88c1b04d209ec0b4841b01a2102420b80d3102e008c2428371026e1ee460b83c70242211440e885706b60ec43b047b982422102235c0c900f2126c60d826904f605a4068827101a6062c08881130fd2205c2428bb90f7211ac27e8b3116ba0934186880b10ea1fde1ad8ab08fd320dc58f80c110591ee60c5849b01a209a413b80d3102e008c2428bb90aba1ee4405887503ea0d6c2b58ab1061a13323dcc277082e2c9c3dc46758cea2b1416d47b9982e15423b1c7d7004e1f1a3a8c35b0dad01e613d827100f22a840ca407980f21d443e38c1d0276044425088388ea301e460e812d025e044425087e280f301e43f481210276214c56888b280f3102420d80d301a2205c1b8826904f605a403c87b902421fdc08884a102761ff203cc0d302a2307c1ad87510ec601e440247638ea2104413881110956181427c8762983f1f5c09088450222128440ac13b11192016402817502e2214a402c41b0822102420b880502e6205260ecc1d022e04b43e54c1d906a04843e34c1b81a2034c0074c19895a00f45c14c1783d203f260ac05101b1304e2f084d5083930460a3819480bb01740724a5d882610341f14a5594aa24bc18a8a5c981f0c9c192893a981b295c493833314b1302e21d856f17eb0a942f849d988822fd24dec8ed13b204a44de4c09857630162cb819788a218020c9c19704de064a281c5031809099e13381908a5b0e1c2964c07889e301615d860285830b042fbc2c90bed043e255810e98070e9c0424c0185322ab25ffc03502192ff6028815497f710a42f34bf78a9a2b0a06dcbf70d36036a5fcc62f058e036a5fbc4e5085217a25fac2a515591976214865c97e70d241b04bf18ae217c2296c2ab09e2112c2964bef820e2bea5ecc44917b12fb615585f68bf3112c2fc4beb85462f8a5f4c1c303e92f9e206836e97cb19942f3435d86920d725f1c43315592f8624382ee97bf129c0874bdd8c8a19225edc11b13d117e627885f897b316242fb4bd7873e0f821bfc34906fd2f5601a800e8a5b14b42fc4bd389520c0a5e8c4f90bf12f3e04480d6979b0e7c1df4bcb84de05925e4c4250ab217922c5c44b0b150f2658b84a307912f1e2c785f68b170ab42c585f6978b2a7430dc49b0995032e30d80ca9787194c3114bc1891203f25dfc35108392ef6272865d00a22eee34a865306c1186e30f861a9773121407e4bb780760c12346c4830d192b0e03f81cc817300cc56180b8976b00cc0584bb3889e18025d8c03716ad2ebe0f3809e831700d40c54bad88d20f225d5c01f01fd2e762458b9c9733008c5cc40a3803a028a5c1c48b004e2e0a5d4c111150e044a5d3c023091207bc0804ba580420bb25d1c48b004e0bca5d0c1cd08ca04025cfc1e902012e7601382f080e305fc0384b9b85a203ba5adc483067a2d6a34ec0250d392d6e0108b5a960303745804b99890a2e5e0f38100972b00ec0be447f88fe0b6a555c49f15552e4e29b833d09952e461a584d8971f127c2654b8d838608aa5c5c537037d2aae19d8aaa96a32e2c5a88461020203fc0ed815702f20a04106810c971705740f180fa971312b40884b87891204025c2c48501fd2e0e089811102022a1c07f4b81891604025bfc26f02d12df629b84ca969b122c07f437382be03fa1b6c36d080a0dca0c5c18b0cf500be0178b4c96f70ac41694b79838607c25bbc4ab02212dd60a4846c96e70ef41794aa3954612da5b8c577077d2ac623c8045002e05440298ab105b52dbe299868a96db120424e85c309912dae15c828096d3114c0754b678866) (ReplayFast.packedGroup 6 0xf7a4fec135023627f2615c26d04c607ca60bc00d000e019a4f9c42703b621a43e8883f825220fa42fc9f310bd2dde01a8b76822b0a7408a49f3982e04dc09d887e91eb27cc47a4bff851230aa5bbcbff16ee2e3238dc421083e1c6a640cc810d65322656382eb0c16121c0fb49e7921204944f34c87890212140f94c1d89060bc25fdc3f30d8127ce4f98bfb024604e447b4bfb93e623ec08f891697eb1acc351880b0d7d07be56381ee83531acc0d486ba96d7108c210872083df0f040f783be83b7078c0ed49e98bba070c5b549b797f62fd44f4811d026a26da4f4c8e9025226e24f1c4870af523d660e89e313d204f447a4c1d983a242c0938904983b04a40928a10833f00cc01a8c1c833b067c0ce4b3196620a02642c66504bd06760ce86e28e930fec1f9874899071ad40d186ba951f038c1448a8e833f1acc0cf86b4990319743654977920a03144bb470f87e61c3a0cec19d0da515ce2b485728adf10e42b74c7f81e606ac4e34c7d8502081c0c74c7b891215f2622c00d000e3112041c21d010531e6002800300e531de080800b08ca07322ffc4850bfd31d60e682808adb15b42f64083810615340e6462d854218b2639c12913d9025e21d82a100b6025a638c11d125d17ae15885ea95bb0a6456e4c6f82ee27b2636c4a90a95076611b81d898d7016c0724c6985462b62633c5971621080611b8200954b2a9441541d7851602240eb882a98cb007404d40d981b218e22a7c54f074e0732631c1cb0451318615b84d092ff24cc4bf80bb1355317e006806498bb2b442e945eb849e0b4a1dbc3b7013d0e861d085b2887b10f42f545f1853217c22f5c56d0bd5316e24f846c8adf15bc2f54c59820e063a62bc219031d31560a08a9502ca007c629c48502012bd60e5856915e931462e784810ba5313e09a8a10970313cc525467d89021324234857c8c630a9c16140d98c3e19f406c4621804e2e020ebc6210c62075a5e7c1b5179d313634b82c7105515ce2b9846c8acf007c5c34563803e00740f8445b8ace116c2b14507855617e2282c5050a0d312e004800300cd2aa62518aa9001d31260938902988f0bec1a24057828e015c3494c4580ce0392621c485090207da620c37714352ade1cf894b85be2ada302c4510c09054e50989c102a6252a3e9c1950fa6064261fc1f1185e03fa61ec1c30aea15ac41b4b238bc22c8a61dc39f187310dc16f83be986f0acc14a82d2911b177c4464c35832a063c25381128d0b10dc342443f8aaa181a02ec43f053a0172619c3a7083930c62bb8c2d887630b2617c1f1091207d2616c0990d21188e311815498570aac1624c29898a17525edc4d70501270e15a82d2936f23dc472813311f5239e20a84070781109e21389c317b6242a213c8e7025204d44db40d7884e0a1c04580d697972f2c1694911922227b408d89c691cf239c08e88f4984f0acc0d882d28a17129c2854c2593b203aa611c4a1099127ce09b813b024227ca541c2931505071e1d285930ad6071a610c3131251307e4818911024624ea60ec1c3044d2f460268bd0817b02f44694c1790be1f5409c87e490bf1f4442f813d10d12f1e5e38902982b222445b813d0fe917fe264868b093a17fa5fdca4717eb2f5409381251275032e14980cb15052f9e0ef828097ab27e44818131137d2f4616380d8809300cc0244bcf85660b4a5e4c2bd01d9219e1d58a30822b10ec433410d821e0454086803907c92f1e479811d12752e260e180f9150e177c5c44b9f854e08ec1614b93851217925c4c1c3150e0adc2f0883696fb09bc0b54b7388962f42429c8530d412b162008be6950b17840a2828081f30a6c07c857503e518b60308ac4838b03440e28a84812b10b4149862d01ad017604a805c8c5b1a6c28846238c5a188a5aec039022102460488095001d21d621b8874966f118459b4b3b803a2cea5acc2e1068d071e0e38550969b07cc0fa802301fd2cd61a38ab105e52cc60e2800e958b10fc0724ab180060c2c1a24aa9828e0662551c021068d2a865ba8280951b007c5c248b3806a044a44dca8d04bd22360e3828090fb119423085ae90e30a6c438487585be0da2438c16503b7076c140486781320392283c50708d9215e0a28b9090a7184c161484d8542211603081689083051426c4373803e0dca41ec4df17f520e6122825e906f11b431a8109045120d60b3816b028206f231ac5950b3a11b2317c6350c5d20b614d81b301f205040b244fd89fa1404236465f8bb2197a3fec3350ff915c621d85708fdb123c3f6482b85162f3a117c4831725006600c822e90170a3c4054805855a2012102c29f0409036614980d880e300d4038447f803611fa346c49f0d1920761958b208fef121c3fb4815804e2d32407c29917c520362208bf4861300f4184480b8856305204bc09701c920162248bc68573113c15c8600900710c41c984588ae30264130c577078508162b885ec840706440ca804717a9038e1448bc881b310b406c40a3840a0984101406b803a038c03580a28ffb11d459085bf15451fde0128b728fdb11c45ac47e981a2034c3e347db80060c1a3ebc2df068d1f4e01a8af0811b023404586a68f8f007c00747c19552179a3dec24d01651ec63d884f10f551d8e3b187e30f96049c3e947b98f821ee43f147638ec61ef23e0c7c1109a))) (q (q (ReplayFast.packedGroup 6 0xd4c0a544e98ace122c2a1884f024221a222ec419080e01cc1b74353866a15ba0a5c5670fca052c23887e6829716c43ec848b089212943f5840f080e178420c827f18da1fc4246830d004e052c3f3867309a6196c2a287ef174e1d5c23787d48297112425287eb158e0d4c40a814b0ace1f943f3845d09d116c6194856f916e159e242847e8aaf14d428445438bc2177c64644dd89ba1912275c5df0bb613aa279c475065a2c92277c89f0b6e2282275c1e918f512663048bb488ff17842ef8c5a88fb007c0af85b088df031c3e1446b8ece13c43b24013802611c423542db86b60b6a22ec5170fcd116e22d87d9063e222a22dc31106561f72018c84b00622262224c5e10bbe122c236443d88ee0eac1aa82d8880b2e741c78ba2871b0d5423c861507190f76243869087b709445e743cb87961cb4272871e8797138c270872083bf077c561435983ce2c0a13ac27518ad0c26279865e85bb0a4427087c085830a7c2198bf085470ad43004235802a11e416e422f83d2159a0f6c3db17a5074e0e9831f0662297a0e9c933062e24b207ac0c9018e234a079cbd5024a0464479408f8186238a035c34b06dd014e08c89ec8087171c021891d061a0c7c51d83dd01e9010e2e3891d0b8e03d403585c7008628ec19c83dc8087171c11289f900d6171c24e80430c9e014c5208121045e285a029c08f07960ddc4b68033018a2be44be40438c2e010c4b68121142e08bc5208053129e046c05c89d080e7057c40a40538026011408d89d1102a052c524835900a5010e01986170242046c50b89d1045e2054520814b02be29244a783590026014c021807280d7171c0358a17123a0484079406b8b8e247403580f58182269205cc15f151901ae2e3806b1482006c05c8ad7067d02e624e83dd1476132c2998375149501ae00d849d0a6e132c2e38a310b86293448e881d0c7a191c0358867003616d419d8a3b0172023c079c9f9018208944d240b9923a2074321867708fa221c444849d07960f3c4d2822513f2046c4e880b70046040407f81cf03da077c0ab85650502150c11185b3057617ec52580b906f625b205bc91d018a25f2047c4990d0502061ad80170cea198a035c5c71411006e00d8483090a130c2e3849d00d6274c19583110e8a23cc2cf811917aa24b401e811280d72e0400dc7190c52121426185c30102006c3c589d9040a15bc15185ed087a1cdc3b887870eb21e1404780f300a2138c4ba806b1291006e2e185c70986121424187190102006c11f88670b86171c261848509061c64040801b047e27442e185c70986121424187190102006c11f81af01ea03cc040862909061214261846f0b8e170c2da8a4d1462292450b82dd0c82190c33986770ac21174275835514e22e2c1518716803711bc2da81d3003606bc11c8235016d006e5268a3113a2219c00d845b0c1a0b7211ac2050b0a167c2cc81c30f3e1e8c07c8449048a0aac3af82c083a71de42b782a3087a1ddc3a9877509c61c3a05bc781040a1dba040c7190c52120c25f8485098611bc2e385c3093a0c2404081d3046a02dc11c876e846b074c38c849d0b86171c2618485097e120c3148309010206bc11f8a1713a208d40ea89f8846b22cc263810f12da28ec0c0837b1495075608d891c83a7130c2cc859f093a170c2e38485097e120c3148719061202042c287470e8606bc2fb40818ee202042cc846308de07543c68a9d09e227840e98a7c83ab1e345188a4d149227442ab84df09b611fc31e860709de142452540818ee21df411a8a4d1492274443384df09c207543c387850eb225f42028437077e0dc4040806118c90c262378bed06121df40e7823d016d0c262cf81c30f1203e40f987590612138453189df079e08944d84bed839e11bc12280b7946229244e884df09c2006c05b45f7855611242fb8bfe90cf219c5264b818b8e120c504485390a62fb2504ca3106562472184c26304ca0f7418482268c53171c26184830b8618a46578a0894f3046447c4a0985321c5a314c6290e33120c25f84c30b8e1c624e9c9d3124d1d163a288f3023224723a2cbd5124e0c24188892c8e3332bc3a24405882610141df4713889a2f5a388c40b08b11c3e6568a788dcb0a5461582d28dab04dc09889c48c5312142e38cb3093a171c23184bf1412170c23784c3090a120c3148caf09c21b52314c4e1179632d431487130e1e32a43884629979606c41a98cb10a1a18a406486e517021c6265ac1b1196a0cac4e9c9d3026228c2504c4830986171c5048caf09be1c32314c92711e624744a0801b07560b641218628996b249c479891d0622046449683c7120529c64eb8a7103a62902504c4850b8e32ca4efca4913be04645044cb3927a277c0988a4897970a5c5e54cb1852e0ad457082d303621432657ccaf01920cac5184caf924e247418880c3125a0f744714cad8756296a5e6c42f179932ae2188b1508b132a621b8bcc85330a642f64ca7886a0392348c42f0d21329614c8ad89947127c181456d806a2b42151c2a30ad92dce1578b72994309ec13481688f83108c3e04c9f8b3e0f7a39dc3fb0e7532760f9869d03e1326e09c8137025623aa64cc2630455325e24382f2992b111c3664c938d361972648c03915f1323e004800300c53236256846c8e230fe41f687108e1f0fe43874c8b844a) (ReplayFast.packedGroup 6 0x101c20a8626805711dc45b401984fa09fc139885f027627ca00bc8c506ea228a009c0190026159c00b8381068e2af2009c0190ace22dc23b80130056159c451402b80321f9c0158017029617842ef87e50fd61f64252846d09121fbc2df802f16c619c431f843c805f1f9424a84910f9a1fc401e867f164e217a015c0170296134c28c87e50fb211c4247835500561f4401787bb0d1218f4320863f0ce619c42738b6306f21efc04087cd02fe0f1a040c1270c0e1f542aa83710fdd00be00b87d902960dcc244816f0fdd00ae00b87d906aa1f9424784710a3213b41c085b1029609f413985db04f210540cd802b010214ec3b487bb0f4e00bc0c8801f10be00dc5a48b2704060dc404287f10fde079c16c855f0ef500be0cd84ed04fa09cc0ca83c70ed205d4017416f85b610f200bc0190ade1fd400c8017115e05bc462818703a204ec41f416f802e22bc0b781870192220a0c3c5e10bba12942ab4017830e005c1ab88bf0fea08d431f8359019221dc44283bb174e207a1acc8bf030e0d5c00b87f5046a052c1d64235891e145c238814b0ce212dc094813d1086150c24485bf1109005e1ab848f117e145c238814b06b619c431f887306e2074411a87d90fde005c4ea87bb0f86057c1ac423586e2052c1d6823486e3177c2ed8370875b18fc2a9861486b722fc238814b096e16d4275835b0b7e1fbc463812908ea21621adc5b509d610fa1abc48f117e145c23880130296222c43187dd06ae0d6c31f8671025212dc42485b508ea13ac277435b8296005c3fd815f045e2c0c44f81e713aa208a1abc13d10f10b6e31f85bf0ce21fb20c3c18702761f620e8c40f082a12b4263803d169208540e84187803222fc28b8471029602040c3813b0f7608bc3f7848f02960eac16c87f102462d2c3e64187833605be258885e805705bc0b983c70f9900664518013803217842ee802b0026126c284853306ee206c0c580718c1a1fd2009c897030e0d544588013112e061c1aa80708027225c0c3835506ae004c2d887ff08fa0ddc40941878056004c2d882f502960b6c1ad88b1030e21a429383ac830f17741f3818700ed0f9e1bb881086b70b6c00985b105ea052c1ad83ad86821e521adc523117d0b6e0098541116e17742f0802b08f206042538512805f20444048123100d00ae1ba88c48033004c4574017802e0b6a009c019116e0bd42ef840f0bba105400985b50b7e16ec01587ef118e04a433c8858805712241f340138926052c00987d9025204ec423886109ba224444787ed0cde191c015802f112a08944174013875a124c00c82f50686177c2ed835b00260dc62448ba703d2239c2c0401380261fd409d887280e31f9c09d886a8027105420383bf0926006417a83430296177400988bb0fce0eac09487fd0f3a214426e84f11171004e20a8407077e006417a83430926004c03882350fdd01c60a58419080e176c1d5879b00e2138426f875d0a161e4a038c7fd0fe9004e26e87f502960dc446087ed0ce218fc009837b100201c440c437189261ff428a8517099a23121adc85f0faa04a422d884306b622143fe85150a2e1334441435b829610642038489174e0dcc473881f06e20d6c3fc43ad80320bd41a1814b0832101c119813d024e170442f87d90f9a1f9c2798489174e0dcc47387c306e21eec1adc3ad06b61e4a279c7d904660bd41a18407082a0efc3f783ab01861e643e282250ba1137629a84cc88eb177c2ee84ab042a16aa16cc4750a8a16dc25b86710c7e1a0427982d90ac213743f34587909e049443f450b82be0dc2266c5e10bba060428544798fea11de094885a88bf008c5cb445b910204f43f3443f8b6e232211ac12910b100662fd8019087e1fd430b848507ce116c01586490c7e04dc11a881d018a21dc5cc8820846b1fd421f85fb0b0a006430b848507ce116c09b802b0c9218fc0a58893110a08d45cc83ad105108d611a864288b7105420383bf081e0bd42c283df10c21334437443f890a17842ef88cb093a11b200cc7f5090a101c2ed84150a6e18a434584c9091a127400c83e7077e190c269845b08ee117c44a88c7075620743d587ad087e18f223bc47908ee224a22fc4d3081e0bd420a849d07be12342ee83cd00561ed43db864d0b0e117a321c415080e0efc20782f507be22ec44784cd14f5116e20a8407090a0f9c1df87f50a6e1a2c264849d0032123422d84d30c86224c44a8477005615145ee46439192176c2ee83ab09e21e9426f87b287cf177c2ed8ba711ce15ea00cc14b112222e4461801508f200ac324863f07ce00644608ba7104d18a62fd8617890a17842ef84bd08d9185644b8b21119117ee3fa85fb0a6e116c1cb45fb8bf61284306c85b024221ca2fdc4850bef17842ef846c8bdb13d427c87a0899b0eac2dc83cd0f51052e186814b158e17ea22dc419080e02e41b8414b82960c342668b9d08b516c620c840706d113360a5845b099a16c45cc8ba702960c34224849d0bee0d9c2f685cf099d17de30687dd06622262266c5b1090a0c342fb84cf099a126c2f68a8d02be17ec5ad853c8c1b0c7c18b87e08bf7052c22d45ed8832101c2f6881506e117de0a585f70c42116a2fbc407082a09822f6c27d083209ac203836f0a6e05a22d8c5b102961f9418f889c8b63052c19a831d0fb90d4e22e8ac68297)) (q (ReplayFast.packedGroup 6 0x15dc0fa44e18b0e17442be82bb094a1432148c4e1052119c627f85428cdf06c41f345598ab2036a336c34b08d919962268b10860b0c0c182846100060bba331c2ef1799069e0d38289070e13d433642a5854a2f8a32fca8108d902562a980948b6310c42d8465b89be11ea327c29515d914460e18bab03f110de523893b024a281a1b5c14104ca07240b287c70169025621b80950a22021c34b8bd106d519362628391068d192600e8c5f0139191e1e883cd1335191606388d08c87008c62946418282066231fc26d152d06560ca86948c7b266c1e689a28c77009c3ab4631825a240a314c12111e5189e08f812b11c9185e1e68a1a8c2b11341854479937a11e4501811b126911e609a811d11f90cb64e7891b023627da0eacc0d08f229ac196893281e703cc4fc81d513a1125624a8bc7137e04a44ee460d889a200a2d7c42f0b5d0b1626f842905560b12303c2a102d517f640a85f980460f122f4c4c71915179e5ef810f0bf9087e15585f9035e18ea10cc21f04320a02115c1c91805084e245845e840f16540e5822a816b06cc54a4007800e000c05a40858426081c0424291852206b464285e6864b09342f440db8856036a0a5c4810295080e192820284eb09b413a42d9885e0b62302c297184d0c26158830884fb09ac13e460180261f222fdc2b718f917c62558aa88bdb0adc41b45e9856e30f22f2c24d171111262248b828bb7004c5a841db8026076a2e8c4510b0e18022a8c1cb0aa1170615a8c0487470e8c1e04173828221320b8c19b02e625c40b88a0a8b7f0aec140448f891e045c09688f684af07ac12b45bd856e08c22ddc44f1005140e22785028b7304743e6444187261502219c29d194d05d6220843280a7271c0298a1682e713b4269817502e625820a6c9cd142605344a645b7885a31342f442018b1e08022d8c38f08b116be1ca84588b57114463345a384c6089a100c1c104010dfe1c3837e87130e241c5871487970f2c36b86db09be1b722d0c065186916661c286be845f08bc48f40658012000c03245878b46168423642c585122f9416242a3889e0a8a07bc3c301ee0efa2bec4510bf915be30f863715062a2c2f24567893a15342364563870e19b2233c467049a070c2348461106d0ae62cc82b88ac300dc1824557898a172a1edc66507b505b6226816c8aab16bc4f485a88a8f0c1c23383508a8711442cb85fc8a2b0074580446b8bda11aa203c5df0bba12742d443ab88c216a21b4c01310760da444481310fe90da6009883b0bc2177c2078407082a145443987f5026a046c45b885b163e1284419846d161a120c464889706d214dc1df84f307560cac46583e307a21e5a1b4c897117e106420388af06d20c9c1aa870c8a2b004c41d812d0fe9067e15b814103862a1c0e280d31942158c007819f18b1142e15a860481b70a4c02880da89e7133c24e84ef8036132a275c7e9002113a60038b0689cf151c63144dd889e17f2266c2b109990c261258ac8855f0abc18444d392ca31bc51644cd84962e3225bc4411801129e25389c5139a04dc47644a7894e24640968a12894f1b54095890c892b2f1c08d8135140d11f609589d684fb09f423e431986320ccc48f4493825a045c09788fa891f26e44e0812111d10f9e14a83e6891321c4169447d8026059223ccc0f181911de009827d04d606c40b2435383620d4a23ac2891079090614182410c61116e14a845a88e3070c61f446f8642248222ec38508a9116e12882d2887f0e1c1a48bba887b0e1c5f94433854a03921f3c24b16f507d614a81c3049607d21edc289173d0eee2628540875f2a1c12e43ad875a0dec1ba895c875b27fc1bb895e86e3203c074435b889e11621acc1b1154d038e54d80e286af11341f0435385662baa16dc311063a296216cc44d08b109fe18f83350656294211ac451083908be188831d12450836194892a84070cb4610416f82de2a0a0f3cc931015074614a83da832b183c295416f8d3611ea0a5c5c90af903661068aba81030f045f083c2806310cc2f84019804e004c39a8c18802705bc00c801310f603243f04013832a00640b780130c42073c224848b102a052c203841503d2117c45583c3104a2e8c1d7845d0c5a21940e888a708e600c4454851f0a762194119826b0bb6079c128824d0f5a1ce43c7878303460a4c31880d90ed500c625284a70946226401880811159079e3d5851f024622a4253884a83a300640b780130c4207a4455848b08be20941d78407082a0f0c5ce81950892177424d84bb097a1ec44544195803205bc00984490c42074443d81e9115616fc2dc819483a316f42e08195915a1274453416f832a05bc5d380c908dd0656009862102de07a45d3881f018a1f520b7c013102a05bc245845f080e10541e18405174618b41b3827d04d62e6c0b4416f911203243fa40818a8a2c6c5798564805f0dd43f540198fea0e040098449003200bc274816f068a02020b7c49b094205bc0ca812106ea218a0cac375109105be436812110a900be009838108ba2e8c017835300321124245816f0ace126c00b416f868a150c2c34019870212c400c80818026122c20c8407082a2b1c5ce835306de217c117845f1689006625883810026188424583450a86020403980188103004c2038419070212c41b78ba3182a00be009848b004e) (ReplayFast.packedGroup 6 0x12c03a86730ea501d601a804b16ca114c17381b1052e0acc169814100ea20b40ed888d02c501d603a8035015a2d9203ac03500962d9422982e703a201d43048c79056606c40a0829708ee05945d0828080eb00d40258b6503a20a5c22982e703620acc169814115be0d4c61a850100060294207828100ea0592025cb65006a114c17381b1052e0acc169814100960e641c288af01b21222025cb65006a114c17381b10566050413e804b015b06c414b82b304b20b4a025c1b1052e0acc16985c104a20734304804a814b0acc128854f0772131c1f0409782820daa03acc771869012e15981b102820a5c1ac84770cee1f4a024c751194100d65fd8453006a1d4c61880ea806b1d4c22980eb16ca2fec024803507f206dc03a84c50776012c0f0403596ca00d421c803518d20e14052871b021a2b94157403580ea2d940528035021a0f1c0248ae5015a01dc22987711876215c075809708461a4a056c453099e0e241cd846b00bb297c499832114d501261e3810d0c96167c127803918b900d63a480a508a60b9c5b282970222055c15885eb0b3e017401a856d0092043a02ec1570b3e2d9415881110b82029414b845301d61dd43b480ad00ba19a20abc10d014904465b280a5049e0432024c3d716ee30540248218821f2c1408887150b99029622982e716ca0294087815718d21dc415a819682af043c5b2829702e2055c052810f09a60e7c1f9894b187607ac5d3867d0929065e2288ae5032e180a0b8c2d3056a01dc03a81710d69043e22982e7014a2d94166815705a22d9408781d282af1d24052cb650b82055c0528add0ebd02965b285c100ee134c25783f30ae602921f9c45307320e1424440a580ee107c3a380a507021bca052c3f3014a1c8a269c45307120e6c24441e18e8612520abcb650b82055c634876882af2d942e082d1059a114c173815703a72d9414b845301e610dc269848503a62adc1cc838512661d9c52041d388a60e241cd84cb093e074a0abcb6505a20b3422982e716ca0a5c079843709a6004c0ab8485050207842e780f500851d7e22980eb0ebe0e1438d82ae8ebf18b4030875e895f0bec25e84ae8eeb107c1c482ae8ee30e143b847698ed20e141574771855e108435f47698e362b745b542af8d8e1ad415786cc895f166c25746f387e61bca3adc13b0242281a0b1c4fd0fa6058a39bc84501d517fe27d85d0821f2b9408784370bfe03ca269c4370e6e03ca05dc0bb134905c60b884d289131da4511427d84fa0a5c2444197852e01dc2ee82b505a6065c12c814510e1174615a85d0832f01dc3ad819686d7041c1b584eb05011a4e1f284ab16da1a4a11ac5dd04691dbe2008b148ebf2a4c5d381668d170d1419f84830d1519a61e3810d08460f92115c139027a24220b4c1690a1902ae28580dd015608aa032cb0900ca19a2103c75f13ce04dc103466998be02ba2a4c66913ad07862a481e10b0119a63348915023627c2334c13114f113be2cd84ee886f10dc334891d025227e22b9cc3b10ae15ca39bc64302ae1cda3b5c0f5016d19165ca83de83a7074c235456992ee0324322455d88ca11a426544e7971e0f9221dca1f069e299c28f8a6c869f146c2928a688097025c21d839f05fa0bec19b83bf078215cc049804a840f047c47c41cd85660a5c56f8353039a2a7c54e8b230ab902b6067859f040e173c2e980970ad21cd454281c9009602b417e864a80970514007834f009507361598141186a2b7c00581cc840f167c2e785d30902160423484e716ba081a3b4ca01024224ca3b3c1251401153e20a854f0501012e007850b009507660e0808903b115f62b9857c8ecb0e7c5b84423815a02ac21146e18aea12fc2ea42a7854e0aa4370471f961201b237ac4a9093a0d122d5c39f07be00ec588457d8b2e172c262839f08a2165c2d5857d15120f7a2adc55b0dea1c92143c289050e1aba379c7290e460abc37446f181a230ca211c42300b2003a046c08d0d560224379438587160e1438f45bf868a0cfc24182f282d305140b4423f8bba05042df4239847e08e4378475f922a27c40908a0e8ebb1d6c3014759815a02ac007475387f61b221fcc3f90d791d1e1f987288a270a840678281150a050428946f58e5e157c37a4727838608c2349cb0f0685108e349800e883f108c20f87268e8b314c3a1c621068519a6334843688d701dc2358a6e8e73172c0f585d28e6f004c5f3446f94aa080c2378a4e8e6b12f4261846c8e5b2694060891c874b0e941f147198c422e1c1df47178a8e107238ac4610b011a4e57786928e1f0a8454a470d957a2ec42684591801a0e9c5df450b80aa16420b1c1410366058a087cbdf021e142a318c631137d02ee05d897c8db713f429e45bd821216f206bc89b01ad1b5e1c782df067d164602d800e8a0b164428241cd953e073236ac5cf09e6175234dc06515e119de54f8c748cd304f4624415d82ae057414045658aca19dc33446898bbe2b320efc0e9019e0a84030862d0502077c0b5468385922dca340c39506b519ce14b86728cf306dc4e14675872a0eea326c431071e0d6a2fac4c50a7115560308ac489ef0b7c3264173836605ca24bc4f70bea125c1be435f878a013416a835e899b22342aa4309899a3244184422d84ba08b22fec0fb178217f2339c1b70bd510e621c8c008b0f)))) (q (q (q (ReplayFast.packedGroup 6 0x291451e852114210d1e064859883ab07541a386bc8a3f147c2d18a0e8a3f14a428f8a3e8b47147450a45998186236a2c8c013158e2e741b1868485ef0bdc35e457f86761d52117c38d05e5050e117824d08061b840b281428afb058c361456f83b60c2a020c0410d7901761a2805d0d790d0601d8b6084070d0410186bc841b083435e42d785ae1af21edc3db08e9039614e80e48adb0e4c65542a597920a945a0455b87e21b0a2acc3b1150d154660580e88807100c38842af855e1afa2a1c90107a2235a11cc5e3101e08e2229c243047a1db214cc29918490dc62298346853327641b840ef93b20a645b380ee8a1f165c2a1804b0a62094c2e943dd973a32721cdc2ef07ba0bb2076c39b01d9121e2878487161e0ecc1a582ee88cb00dc5b04327885a0c9a1ebc3d70db508e66128238832f2a940cb43ab88ca0eaa282c5f7154111ee5128519144d054e2b68bb9022f11ec48881170c5105360a6815289d7251406088cc82ab198c5e680250d21031e215813f00a2031c0aa44e38afe027c046855b1305020e0b6808317ad13861508c6a88f718c44f64195832a11ea269c24504921e42268c99d01822452237c46f00ed12be4998377119d11de4eb89fd18e223e202ec05d06620cbc18b892a88df2cdc5b784478206186a21fcc1309c108b6393822c8633191c51c430f84c62df2101c30f08de080c18c43f9848a092411e877e864f137c21f865a861f11bc1fc8327061e24aa1fcc923063629421e5c44f04de05040a2875d17650f261818bd3094a1372155c2ab10a50c561cf83a701410afe2bb8690854f022c2ac428d95c20f24151427b85660a540e1856f03e505561478bf902a9031e063894c81b7022c06d42698796203c153828d09c60afa008c01109d609ec134865882470c543f187cb02461f3a1f6c279002607c21c6c4830a810b7626f816e833f067c21d85210a5229ca160c9bb024223aa01ac327006a0e3215fc0350e550a9e01a871c853f00d4362428d806a1b6211cc0350e9507ee149828d0d4d078601d8340834f26344c9812111b10696122823d0df5040e0f084c30c9a131414f81a505721afc36586c70d72040c0d381fb0d75069614f86b4834706940d1870683f70ae457082a30b8213b42e381fb0d85078615c84c3053e193426282c117d617bc4ec819d0afa078411c82a7057e18e430f8bf483f707ec054823d08ed0a7e14f82bb85762eca14fc505180d054624284c8829f098c5bf414d833605340a78151128d08661b38ba482cb16542a84163895e134a01ac03502c62fec3a984f707f1058e0b2844707da058c10c86b30d8e0a7c16e421996ca2fec3a98add0d95059610c86cc812f050415b868909fa06cc0a082b709a2025c0b2458d8e0211d437e421996ca1d4c2e082188b130e441b7458387a223544c381291309134e26987308afb1b4c354870507321c1a268c1b309a115ce1328c9885cb0b941a341c7838e074c39e4389974a0e22133c2b704cd0576009815c81a303442c844978896125a0e9c1c703a51366097812d125d0b262548b4684832014164824085072dd426c40d381a60a0a266c5f1028e1332115c22b143a04dc497414389fa070c12681430bda2dd45c842db856e041c393427f941a241c09e8a18845f050c2ba856b064a2dd427e8b90841b08bc13f82db0419153e5d1854e8adf2c8c192456d983e1d6c6398a288a9f00940fc453f944631044b244f58c2e28ba25fc15f03ed0e2e4cb82d11349071e27c84f50e99012e0e385970ce2150c27d804b08da12fc2e5429f87161b1a07ac29f15b102ee07a80ba87ab265c50d83d5145d14062608b5889df2b5c2e944d38b1a1c0a25bc6f50b6512be2c4858f0dfd12262ca8af488ef26845ef898c88d70db456582e90cd9119e1328ae2824f119c2358127027a23f2235ca03024a24d2233ca43123204a44fa445d804a0bba22ac4290521114e5588c96888b00ec058443d975a2cdc2c04007800e160a21cc0030135108e13285a284b30a3c12c4235873e08d2210c39f01ed107e1c3835c81c70aac0718bd887f706dc0248141052e2a5434d84770bf50fce21783c287af12fc2a043b9852615ba1cdcacf06b50e161c28302873310ac271805110162f0c21e4389974605aa166c25d059a096a1c2c561070908be13f822e870b129455e819286d712140fc434f8b2e1372190c2970cf1039604880e485cf08a40e480b0850b02a435c4283828e0b3201ac03504330fb436142018cde1ada01ac0350d7d078614282830da100d601a8453043203b20e6c5c101d900d621080350b32078201ac1cd16d200d433086371902302c5fd41cd839a114c0768b690cc218dc25b803504010b3615b8aec855f1a8c02886b2839b32540e641db8a02076a04bc013012d0806100865d0e750ab6121877285171bc400742599016014431142198b821d4a100c3fb0e9d07862228454817702ec48e40f385a203ca0edc4bb0a7d07663128b7283a713c439f41cd884211720d8c4ef099d067e293834e832f0a2c0ec41718562193a088c2ad0221058e01a86c282af06c461b4143856e119a088c0a90401043e14d819e821b150c33884fb0af903ae0d78838815b050c0a28350814b2b1c2fc4075834620e2025c1c70aea11b201ac45316ca00d402581b1052e050439b404b96ca) (ReplayFast.packedGroup 6 0x1e36080d50d7e00c4102808b000e0194363806985ba1b2a003c25103fa01a411e8007014e0abc275400784a20ea435f800719120b5c065400784a20a7c0518269133e001c4bd40cb92f21c7c4cc40a3803e19d2018c0a3053e1afc21580310aa6065c35b40a38d6e1afc21581970abe1b2a03cc6bf085601e414f85ef0d96012c361829f0546161435b882b0382022411b80a90c3a075c06586330236028a03cc29f00f2012c19ac6c302070fac360407984a22b842278577169e17540818078846b26a41e88a6481a30fec302409b885e0a8c570844f0bba0e7c2e880d1046a0cd41a883a5000a15e404d43f582821c340c743ef87d60fc439242f38a9e0bca1f6c50709e214ba1f0c24508a5068e0d183dd835e1b1a1e4c49b099e132c5e2801b07910f5e19886c8836f06dc18f832b14a50c461888921063e293a188c32b062108861108bd28793137415d8b3686230c4449443b588ba0ed41e0c46107730e0c00483068523109414843b789e605721d2c39f089a05545e684610706002418383e107be169455c422995ae2acc11442e589860b921cac98711ba046c4c74391889a131c2f483568707118c174835086db0db452b832f124d0db60e9832b12650956025825486d710ac5de4361827e0c7c496832514c10d1e27a86c284c7098c597432986ea0ddc4b54321932e0f3c50d431d872a0a7a00ac52700290c662268c9e85ef20b404b40dd81ba02ea159c1190d810a9e555853103250a3e03080e884e30cb436141ef80d205042d041b7924e0c4449641b592760ca4493413f92760c7449640db8a9a16a2063c021040501462268684808318f41e78318806b0e3454e401f853e06dc0da80c7003e00d406d86cf0dde2b8429a805100821b9a028c29f003e06d401a80db0b761bba01ac0c7053e06dc0da813f01ce17bc57082710a6a16ec36e86af053e01a4390833300a2254c159872f009600d436182f712a104fe00f829f101e1cca06dc01f01b61b32020c33309ca010206dc0c7053e06dc0cd85bb027d01060208930803f007c06d413f853e1afc3598333069204fc0f780e70d4507be2728429051e18bc1a3401f818e0a7c0db81b501ce0b4435a8041003e13e449f40c7853e031c20680db03de09b614f86c1089a09661f586c283df0e5443a40db836e1acc11c81b503360a7c35a86cb0d7e04fc27280e701b5031e14f880f018d036e12c86a2818f0a7c16880e7029e16bc0db80db0d961acc0da81b703de01a40cd86bf0d46139406341ef8dd21a9437686e7054e1b3a06dcc290aa61b0435986cb0d7e036c35141d181761fdc0ea414f90060a7a00fc39304e2053c40a801f06d9053e218814f158a11620a7cc8f0cf626da07cc0b309d22be42384063902a2ba200fc073003e2ba41a6806280cb0a7c0e8867304a206dc22d826d01f20c8414b80e70cea2f2c0a78065085e15dc2ea85cf09720d840aa83a103dd0d861c9860d162614f2032c3dd0ada019432480ba869f1a7c2c5428f851e2ff21a3c05109ca0d8219acb3f07e60c362518b0e810310bc040410d889a04345eb41a383461b8a17cc30d05f10cae19586bc86530ca435e403f807e1af2199c3830d790cc61fe86bc865f0cc435e432d87de1af218fc31f0d790c7618e86bc86370c6c35e4317862e1af2189c3130d790c4618886bc864b0cd435e432386661af2184c32f0d790ace25a86bc84f7147c2cc427783660f5a138c53308dd09be1c8850081071134041403580960f2200ac015006907e624f857e82a312840a841f384d60fb20f8c42d077103ce079811683d3328c0ea41cd801610e2086c42f089a19941cf869109520f041838003090d012e2cb85c10096073415c834f181207a40f885bb021a2eb459b89d90b02094c2e741f183d207cc4ec81f083e7073422881e9086a116415c85c10a1d07c60e68c09069e012c2cb81f10d7a040c2e5810d087907c60e6845103d210d422c830d072d07a62e080e8821b0734602827118120d3c2288597021a10bc0b6839f166e10fa0e9c3230d79012e025829e83430d1c268415d96220e7c322404b8b2e057439c8103069e126c0258c09168505762cb85c11812012c602826d04c606f4137834f03a607a42e9815d0c2206820f4c1030936132c2ba836a83a73014131826d18120ae422881d303f207c42e485e7084d074e602826304da012c1a7859702ba30bc22385d282bb07a42e5810309362b4a08cc3f50d7902be2c983a480db13bc08c85d4800f001c03680af02330d0c02e838f0fed02be03e8ad70076174c12780ae80db175412782510231001e03684c3098a1d842e1810301ce001c2cf821d0c6a13a4158807d01360a541f381f3169a18140ae807708362102003c0e7000e02cc38f842f05b20cf43b2406d80da093c12885c90233039c003c09f000e10bc210406d81ce074c184806d02320acc07381d30612027c22d85cf089a2e9c0018c79161209dc192827b0cfe105c204841b0cd50c2616c833b02d909de25e84c30bee318c56482290e6a027c1db82770c7e135457b41d389d20c2208cc4bd16ba173c5d38103098a01dc36381d3065a032447f811911dd0c2603e80b301ce0c2404d419f8a761b1c0cf843b08f610ec28e852314551736256803d0c29168e4eb8915025a283a209c417082608841ec82308b33)) (q (ReplayFast.packedGroup 6 0x7b60f6822109522f4c1768307000608da110c08506c6088217cc309126212c445e8abd05f204442c8847885f31b0c5db83d111bd0bb61da860a85b30974393825a85af01bc53f805c858f262c4c8811b11c50b16162832f063e297a162c92d062e24ca15fc36f0696142215dc4e901790ae649e831f14c50a7e14f85170a4a28b214fca750a3628a2141cad506c102960888081959e032a037c06f014a05f2037c283060a0da41cf8111021601bc20e83c105de1174001808085072b5417582ed08c21f6c02e4279865a1b0c03c805d00aa2b5203cc079062105de501896f02ee29ca0d8c46d09fa0a0a082c4cf03620a7c2734001800218ac08240818216020403780050e2d06761cf827881530674054429f8902006c2e740a381460a7a157c3c9053d0a8e557829e852f1c4c14f406380c60a7a146c56d053d0206040829e84f32cfc14f405180a20a7a13bc319053d050e0a1829e84d3173414f410d821a0a7a130c60d053d01b6036829e84830fcc14f423f8b620a7a11ec403053d08de1cd829e8107020c14f415582aa0a7a10dcb4f053d08561e5829e841b110414f4201851a0a7a0fec681053d07c6326829e83b30d6c14f41d78b5e0a7a0e9c433053d0736281829e839316ec14f41c185720a7a0dac2a3053d05b60b6829e83572f3414f41978d220a7a0c9ccab053d063e202829e82df329c14f41638bde0a7a089cae1053d0446226829e821710bc14f40e7889e0a7a06ec393053d03661c7829e8197116414f40ab88ae0a7a050c435053d0216218829e80fb2d1c559819280ab0b6414f4039853e033c0a082a1015a015403e80390142329c28580ab056e1a2408481c90a0a0a0420a8959010a08944448c51055902ae12980b301b9028601c807d00aa02b415080cf15f202ac12e80cb098e0f8405040cb854205040658039019e015410d80ad0156097403e8af90d862acc068c2ad0081032e05680ab0542033c13c8273022502ae02a80ad0222094c1508141019e039c06c40a18d8602dc0b18040807302840568055020e0f84129810b007200f403e86c30542033c0b7810100821c3c2d98bf70bbe05e2050c055007202b40838253017501f614f8055015a0a8403e8ca70142041c01c82530201028614f850b01560e9c1c8407d853e015403e8003007a00e418a835680fb01f40a0850b01a2032c05040d1854201f4285814101a1044e12e814105020ab4444407d80aa002c1d3807d031e044c0cb8215011d065e14f844d07c5063e14f844d095612b41f44101965602ea02ac1010ed601540cb8b091442063c05681411656032a0cbc101011f1cb4064808e831f015405980ad0d86040415080cf017605bc35c86cd0d76090435b416f853e0aec0b1cbf7047d040602a80ad04a502f608080bd11c5040606280c112e502de36180b30b5a010202dc163050a268a02ac29f00aa0a8421a8aac80ab016c056805504ba0ab405b4055853e016c31682a1194e015421a84e1056e050415c8101089a02ac3ac859f07ca16ac17e83f5006e0e240d98199072e2f140ea4101853e0ae4150805b0c5a02b40808c55033606cc35f86c70d761b2c16286cc82bf1afc1c386c682031b0c15080cf02820adc344810104ee0c741964101853e0ae402d843509c20a8465382b70202125207bc343041902d60c88465031d016e0a082a100b602d407b8111822202b459581410c0d04463218ba70ba904060a0815f02022a740c840f782820a8406780f7016a2bf40568b2b0c0e1d5c32185ca81ef02b4073c2a10282004c595816a81ab18042dc87e480b7016c068c02302d5033636b829e816b02b41508b2b016a02b412e82a1106a190c21b40cb853e0a8421a83150e3205aa056c0e7053d014e029848f026e189a054c1d5102a109a053c37506ee28540c58962814b000c53f409b863a0eea046c01f01d1022e35981ab0d8d02260da83250656296203cc32f062e074c48f406f80de229419287de80df0cbc18487e280cb019404586c080cb013c36382dd0d7d013e016804f00ca01a61fb86c080cb0a7c217801f000e035435f86cd0bba113c57082b5054613fc27d85af06660d241b586b3052e012404d887d162e152c2a680ad050100b6016829f000e013c03286b907ee1b04217839f03e20d3a032c6b90d8617cc2d6857d015202cc4da404f800e1b22016c02d0d8e007c1f380070d921adc5488697058e019402786b480cb007c1f386b70d922a440ec868e809f035435f804f09ca0344359404f81aa05bc5fa8089040100b635f8293107a1a5430786530d1e195c31284df0bae10ac0668349070e13c422583271532125c5b9837f06ba0ffc295837d009e0c4c1e9802d00de186417c400780ca00c436386bf000e2b7403480870112161c35b4007800e1ae2032c29f0d7e00c4363806501aa0234407806880cb00c436386bf040a1b04045806880630a7c00f86750532001c35f86cb0d720d24199867306d61aca003c29f0d7e10ac03c8031003e001c3668349014e09442bb806501461b942ea80a51709029e14f844b0bb210bc06a80cd0d6e20ac0cb861d0aa618cc1ff8111073a1b0c1f980f7089a07345888bd70b5e166c1834031853e001c56e86c700f207f435f803104a215dc2ea85cf093a029c0438068814f10bc15f83a104c100c635b808900d1) (ReplayFast.packedGroup 6 0x81a082c91b027604b40908a45139e05444fb40ff87f2036407f86c701aa09ec082820702a2168a082c521149503fe06c8001141a283c06a80f386ea285206ac0d900021a2a054c3f10d9102660fb82ac80e702341f74013802618840e2881480e30214093405f93ca0dd44f54059824e1b0c25b83d480af06bc35d400f80ba03641b040018002003c0384019810a11b41a58588801f0004007807300be016406c80190372075417084fd0a710066007807300be016400080d903aa0b8429d84fd078e02a2007c00101b2017c007805900e607541b282e11546021404c8ab3007a0f1c00c8af100ae03a204cc1bf0352109a039c00f000208fc13480f280bf000419c817680b3000406c8059032500ae01580d480b3003c0008339010a036402f805905c20d9400c8ab3092900660888c4705fa17dc145400f80020214009810505c6205408e836500b2003c08882fd0515003e0828815023a056c039800101fe026431d862103c6084c17182e10032004c0918027168e003c10681f504a20d4c10080768247016431682ff18362cc416580e880d70214035846c823b0004038c0d900e1041600080d903aa03fe06c8085093e0ce4242865e8133000406c81d500320b8447a837300e32b1411f402788da215c07f400f8c5a03a2000c0010112000455e8ca3093e04440138485001e00c4267811700620412013c14f0995003e0c980018002328c08881328003000401384a500e2003c2458b9d06e611aa038cb5700062d7c0888abd00e2063c2c887630eae084c0cb407186ce061c1b1803116ae00ec0018b5f157a1ee44db822100a22cf416882f1106a2a7414d846704a9009e0008abd00e2009c0918bd3176e1b0c04c83250a8604742c188f082472af43dc89b706ce0d8c018808502222cf418782d1106a0994135841d082626dc12989b7053620d412883d6804f01c41b18013031e122c01380ff10ae11b42548271022201442d58c1a80e30004042800f09160dcc56280ca801f2af424a4001801e067c16a800100620a7c363400f957a003c174848b084e01c4097838d0d8d01c6018821902ce022a007cb570006002c5af8111157a01c4178800f02461a12099c14f0d1904be23b8427092614a4160410d821a326c4e381310266242a086c10d11d2271c09d89ca821b043448b812f120904360968c4e80f30cfc03c40dd952a05a204cc39507a224e4502811b13b501d61cb803180ea00c405680dd01270734041c239007d01d603a8031063a020c044831d157a14dc1534083863a06da03ac075004a020a03ac0dd063a01d41828a7f06c1020e15d807581ba0c7403a82370042037418e8075046e03a4067816f03a605d4135815505060e7c0cb810d02da2c2413b8afe80eb02ac07480a1019e0c7406e803101be1a74305845d185a0e7c0498075083a0c741b4407588c210641c183b9166600240a38bd701062d541404031806208ec35a80990d9a2dcc350861300e9026635a82a901ba1afc1a48031063a0e040ac86c9048e0664365842905122a3c16186c10c72194431b865517261adc2a9811501320d7a0ccc9d90061056602582708063037418e80e90d4600c41eb406f83aa01bc02e4143994606da082c10501120abc36a81b7167a0b445608abd155607e40a08199051e0c3a082c0890b9204145ca81b680ff2c6403f8b3a822727bc50681211225040e1bc896681db0dd41bd89688147039c05184c101da1b0c0eb810281db0c740938acf0bfe044a051c31d0a82007c076408d811a0ae40fe409b852616da046c0a3011a0c7411e814304360b94207841101d2026c61485570482084410586350462037c5ed409b863a086c07484f7011a122417284c5046213f412682a103aa026c18685c5028a0744208840f04460874140409b81d20a84262831d03aa1fdc0b78411081e02342e9809b02b2199c05e424d8372026a118c31d0be9050e04681430aae167c19a4143846211840a184c5063a2b3c09383708463050c04684c505320c7456780cb046211a42ce85570ba609342c0423182222cd20a1c08d098a0a6418e8261029e09bc20680e90aaa050c17685570b0211a40e582ab056e0174134830b007608c2176c5950b3a06c415541438142032c2aa8143055706e42a0423b815a1aea046c6cd011a02b418e80a101961aec14c81270d861b2c14484430d72163c11d82aa811b023404d42eb863a0292164c2c900b90ae6262831d014202342a042278b5a128c2d4854d044d09ce26c8909026a2872007c34b069a11b4180800e849304441db41ff800e1a8a016c02d0e6105de06c8192824f044406540af837e19040de407b84920914384402d8d5a00b4397404584e6101c16c403f8d9a1b2c01686a280530ae4000832b1279000617c82ef157a296c0578a030052048401f8479024e28945ce863b042601cc0cb898112aa0c0c5db856116be2f4c24689ad12de05dc53d81ff00f6011400040af94b60bac17c8311117a328c0be8003183a01441b1805480370444057834b14ba006c23642eb85f20c4445e8a5b02ab0c1408882ed046e001400183070a8e118417583b302a90c46458888f090611fa177c2f9124a24d4241849f06221f6c1774311810a120c3f388bd194605f4088800305e201441b180ca85f30c94492830912621f9c45e82f914f6))) (q (q (ReplayFast.packedGroup 6 0xb40b180ad15ca1b2c02786a2805b00b411c80ad04c200fa016c299015a1b0c1f8832d011a0fbc016805185be0a32023c285001d00ce36086cb0d9a1aec07186c8805f045412e85fd055a0042013c16f03a609742114019802602340af81d500ba25fc134821308ed004e009802706c1004e00c8bb70025006601380290056044404280cb06d2004c04483d906c6006420e402b872e01ba014c0310035009e00d8075003600c42ae8000804b0ab4011c023146603b451f40238652040c51b401d895e24b2009c01300370b141b6802f003629ac197893a80370c94184893280331fcc19288b48027004c044803106d2003c05e869d004a0cb408c833101821b0c49d813f0fe6250408881ed08e6250c2e583e3162200a407784910a8a1eac3d7831509b6073c2b2401380260bd40db80bd004a307414b82708027003c00c801300062afa009c0310026133c0a18111011e04642e38b110d81004e01884cf001e004c00cc0c11259004e53f8c1d06c60da4651811102ba014402180bf0fe5003e4198831003a26ac018800f01b2004c4d780191352127c55f84cf1946000c471811100361a141958c1d134d006600e89ab001e036418f88e2802700744d5800f01b2008a007c8e3017a003c4d78013001e26bc00e89ab003203dc24580c908be2692011c32511c5003e471801d135600c44188833072e0cec011819b011e03241c581bf037a009c0a085c7001d009e4d489b507ca0f34361402391c6265c04780bd173204b44c5401d804e269c00e8023067226a41ba8377017a023c4d989571732062c1634023870201744d78027134e238c05e80250045007600e8027134e20c441981550065007600e802b006726a418d88e2805700ac00e8027134e0e04017c17d1946000c02a8c1c805700744d7832311c50076471823f005626bc2068085070201741b7801d018a25ca015c027134e0ce44d4802b06ea26ca015c027134e08fc073802f0d860b7c0398a9f0001009e01382d50702064a013c6bf06aa26c200cc8e300320c9200ec8e3003a008e4188135027a04a409d898b134a26444cb803d0bb5006619d89af017a238c4188019026a04f4094813b131626944c889970046176a00cc9af007a04a44c84013826a262a008c14d0d65003e07482a10599002e030806a800300ac00080d900f201742418019001e1b1c01384f100261a2c611800b0022096c51681a318c2022a009c0190d8e003c02b807f000200ac06c805d097a0064363802709e2027403c8483010a035405b8a15141a283c42e8077057e0ddc053896300a6011c0c688150c42004c40b85e50066016205bc00f048a1aea03fc0010056036402e87350bc212f400c80790906033400781bd037e215c0358185017205841d8807f016e08cc0d2824504862de43a040b780560364000805d097a01e42418019001e06fc03580610d8e31a401386bb050e087a013c0190d8e0274000802b01b20174066800f010a1c2c39481af048a02dc25e8027057e03cc0df806101ae1ac2079c02b01b2000402e809d004e02dc25e8019010a0afc007870b048a1b1c0d780790906033406a8905141a283c2b480c1014e2c740d340d581b202143b08127068d009e000802b01b2017405b84bd0e6a0274007870b048a006436380cd0e5201e4171848310ae009c0df86df18fe1be410282910e6502de04e80010056033439483f70e6102760f8802a8033000400c807180620b1200cc031010a049c000808d0392003c00c805f87f2096c05b4019811a0004018805d097601e42418019019a003c02f80f513c6053c01880e916560a742aa851080bf053c000803100f20b8c3a2800f011a0ab412e81c900ba12ec2d4848300320d940d886c301d201042aa8b5d0372014a007c08500560364007808d024e02a4361400f80be00ac00080d900f20b8c0078483019a08fc056841100e21cd4652809d0166035404f80bc81ab0944047409d8562035422d82950386027206ac24f056202b43a2809f0b0202ec2e78225043a014c167809d96462a140dd407180560004066805f07de1b0a02fc02b005f0364038402b84e20444007814f04920aca007c001001d005613989d68023002c12d825d01b202141d881bd056e070c5a9840f0195002e07f800b037a06fc008801505c200bc3b1802a805f06f415b81bf09921274564803901d100ae4db802b150e188200ac00101b201e2008c0d900020604084885708da0b8403c400b805e03fc06c80010016035402f8109020e004404e8c2302a20b842538015138e04c40794015825a04dc4eb80151391027610184490219017e15b88f500a6099c0c88485093a2dd2005c0d90016081c06a802f00020274079812500bd027609b8113023a0412005c0d501fe000406680d9023e308c568800b0006027415681a301e728340798a0e813b070c6218c87053a027208fc0d5005e000406c81a304fe1b1c13d813d04560dd4513402f81fe000406c891d0d16134c156811f037a06fc0908559005e1f72090c7e10fbe2a1a08fc11f0242081c115890902a211f2090c3750a42241a08fc90f025604e408f88ef126e054447f40ff81b2000434583f901b2000407f8a33146e1b1c28c8a3481ff0fe406c8121147e0ca41fc888301fe06fc0de81410306077a090c3f901b20dd4520411d86ea) (ReplayFast.packedGroup 6 0x10742f088bf0a12005c462400f8006002412385b5057a1afc36384190026003c0e38017075e1acc0d6852d08aa1cca00bc0030012057c35f86c709be146c28b83ed0e65003e0018009048e1b1c35f8a7709be1ccc28386a10c26003c12f40138006004a00ac0010006002435f86c71112292420e84df0e6613c4525801389aa1422008c2a50006002436386bf07b61b2a007c00307b900260048012801b1b1c28386a10017184c0754009800208fa003c001002608fc05681fe800304443618001081602ac05680a90d460cb400383eb0d822b7461c82df012a1b2a000c0010222156a000c6c902221004205800104d209b4004800b0026023400680b3093200ec22283410f7a2be410783a3129602bc310833702be0052006c26d0012002c05580130fae0062005c00904da000427785d501760ef405581d4801309b40008111081a1004205849f19460ce4185808d06760efc01d85c902020684573815e800302ac02e800102221b0c004800f079e08d2004c001001e030c021400181d200340098111016613a400880090b7e017417084bd0002172400b862d001615ac5104017811a04442748b85037e1b1c35d81af00a632442b4400188160594000400981b2002464b85cb042e1752008c0ab00f10036055801b022202cc2448c0b081615c4200800d078602ac1a2814b0ed5003604680cd02be102c2b88111016613a4648800d015601b46298548801b0234244840b0ae21044207820f041202ac06f834505021cd40a48145037a054a004c33d15a9001605980470d85000e0048261000600340168005015a005c04f8295179e2ebc0084017801a02cc05e4011806e00b40e685ad0006007c05986c30afa0a144ca88e1025a2622006c0370006007c1f380050006002465280ad09c5002601f8002800b00b400180ad00520144049400381d2007400280a10012000c01882d700f2049c0f44009800a0074018806f02fa09e2002c011000a0234006825d005a096c00481b3003a073401d82ff05fa312c16d86c3022a2ce4406802e80230234006825b04ba070c14e802d001206cc002801d01420bac1858ab50b7a00cc222400d800a0234018800d014a00b415b8ab3002212641a0863f04510046559802d056e07341168afb0952036a006c08d07f200b40e682eb00ae1b0a004c005014200b4004800d000a023401681cd00760bfc01e82fd00fa016415b822704590036002808d003a00b412d825d056e003401e82fd016a1b0c0a08c4b05460454017400d800a00b405080098062049c2b74005811a0074067802d05d600940048059001a004412e829d000a2bc4010802305ed001614e803103b602840728115000a034c02d80170bed0086046801104ba0a74006802d05d6009402c800900620074578802300ce008403c40238062076c0e68c1101a617dc01a80178982080a008c02d006200340ed808d05d601640128009003a004400b802300720ab4020857309d202c407d8026808300b40128059002e008c01c86c3003a028402080d08047033c14e8b8d15f203e40f98ba8802300b4018800d03b602341758059039a0eac59c80db0bee004414e810f16990046046802d039a0bac018800d03b6036c2d483ab00b20094004801d019e00e415680fd0a7a008c57d81890d1203840084027982e0042011c0a1005a12640588af9044a098c622400d811a0bac01280090062009c006825d055a008c299805c802f0b9c116400d805a06cc02c8025003a02840e68031053a003400b8041816200ce57c8c44802f070c14e80cf005a00c41168181002e05e2006c29d019e0eac0068091009e1444033895b018d0036002800d0999009e04682eb00b20094004801d019e00b40e6803102f605fc24c8af1045a009c1d5803304ba077459681e5022a07ac1798045040500ce046802d039a00c457d86f501b5009601682b700b10026175808d003a00b40e68031001206cc625802500660454020825d055a041c1168bef044e008c06d84bb059100ce00e8003006216fa017c02d039a00ca012c01d005a00240d98c4b00060bac24c808d003a00c402e85bf0a66045412e802480130bac046801d005a073401881db00aa0164040840f00be126413a80090a26312c017405f80620204207802d00b2041c36181cd045a036c28981a90641002600e800300b600b404682eb00b2041c00480cf006212640f082630982025c5c2811680b700c411740598d8600b40e6825b07f2015e05985ad00b50156018853c808300b40e6805e803b098400e820d0d8600b40b9801d00620204020805503520c8424c853e80ab0ce43b74041805a0e14038401d803a00de0468012803b00b40b9803100aa1034031801d006e09a424a4037803a00c402e401d80aa00b40b98031081a018c20780370142033c299801b06de1dbc13784bb01c22ca40d8801d00b201040e581790236015a02cc03104b60fe40114057875a27ea020c68713ad00de018808100622b14578803702221264361802d02e61034031876f081e1bac0bd8b9102fe060c4ec80cf00ba120c28a80e10502159c038808d05be0b6458580990081005e00b88ae809f0284072402d805a013c01486cd011a01ec01686bb005a320c35a868304bd01560188080809f00b4567803103b100b601680e7029e00fe01680a304e2)) (q (ReplayFast.packedGroup 4 0x79c19385630d6601340cd80dc800b0004001800d000e2b6c27680ad02c6002435f86c7000a003c2a980110d961a8c26f809a8023000c00486bf02be1b1c37b86a709be12cc0ca4005800a1b22007c0ad02c6003c04386cb0006002435f86c705ba1a8a007c00300121afc36386cb09be10a40fd883d0d2a194c20f82d50789003600380ad02c60014271800f0002000c0038adb052a0ad400682d3015a058c2ee80050012055c10a8bad166e15ec008816b002605c40788be8802702b40b180090d96019435140118c9212fa006c007015a0ad400482d10496003400783590d3607ba007c003000e02b400480050d7e1b1c359801107320fdc355400d8002000c0038adb036a128c05680090d7e1b1c28684d7001a1acc1cc86a2801b0ad4024827c800f002c35d40058016001c38581c10009002e15e800b001e154400686c0801f003c364400d80261b34001800c8027003c364804b04b1004600180090d7e1b1c35683990d650016025800480171b2c00186c700121afc23a800b0d31003e034855b00020044004839f001e004c1ef85a70d71004e00182fb093e00aa007c2bd07620a94007800300221b1c00482470e02163434a86530d7e10a426f85b5057a107c16a819d0356095c524400f8002000c152839f0216091c5728015001e) (ReplayFast.packedGroup 1 0xb0d76002405680010be6020a000c6cd0002000c0038005052a2b6c27681b5094602b40b180090d7e1b1c36586a30526)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16526 : (runProg 6 (evenMask 217) (s16526,get4 s16526 0) p16526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h44 h64 h68 h72 h76 h79 h80 h84 h103 h108 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3981 u8 8) u15 15) u72 72) u79 79)
  have u81 := (R (R (R (R Z3982 u8 8) u15 15) u72 72) u79 79)
  have u33 := (R (R (R (R Z3983 u8 8) u15 15) u72 72) u79 79)
  have u97 := (R (R (R (R Z3984 u8 8) u15 15) u72 72) u79 79)
  have u20 := (R (R (R (R (R Z4768 u8 8) u15 15) u72 72) u79 79) u84 84)
  have u39 := (R (R (R (R (R Z4776 u8 8) u15 15) u72 72) u79 79) u103 103)
  have good : Claims4 f s16526 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6092,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1383,(R (R Z7611 u64 64) u128 128),Z1383,Z1383⟩,(R u109 Z2313 109),(R Z3260 u128 128)⟩,⟨⟨(R u65 Z441 65),(R Z6516 u118 118),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1499 93),(R u113 Z2550 113),Z3843⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R Z6816 u68 68),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z1811,Z2820,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z1181,(R Z7278 u118 118),Z1181,Z1181⟩,Z2030,Z2997,Z5670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6196,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1404,Z7663,Z1404,Z1404⟩,(R u45 Z2331 45),Z3454⟩,⟨⟨(R Z509 u76 76),Z6596,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u93 Z1534 93),(R u113 Z2605 113),Z3886⟩,⟨⟨(R u20 Z995 20),(R Z6840 u68 68),(R u20 Z995 20),(R u20 Z995 20)⟩,Z1828,Z2850,(R (R Z4874 u8 8) u72 72)⟩,⟨⟨Z1205,Z7349,Z1205,Z1205⟩,(R u109 Z2115 109),Z3037,Z5785⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z6406,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u12 Z1425 12),(R (R Z7711 u64 64) u128 128),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u109 Z2365 109),Z3635⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z6692,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R Z1628 u64 64),Z2666,(R (R (R (R Z4777 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z6882 u64 64) u68 68) u128 128),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z1867 u68 68),(R (R Z2892 u118 118) u128 128),(R (R Z5236 u15 15) u79 79)⟩,⟨⟨(R u29 Z1255 29),Z7501,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2184 u108 108),(R u44 Z3072 44),(R Z5962 u68 68)⟩⟩,⟨⟨⟨Z293,Z6456,Z293,Z293⟩,⟨(R u29 Z1473 29),(R (R Z7786 u64 64) u128 128),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2506 113),Z3759⟩,⟨⟨(R u80 Z711 80),(R Z6777 u68 68),(R u80 Z711 80),(R u80 Z711 80)⟩,Z1750,Z2749,(R (R Z4814 u8 8) u72 72)⟩,⟨⟨Z1135,(R (R Z7106 u64 64) u128 128),Z1135,Z1135⟩,Z1948,Z2967,Z5474⟩,⟨⟨Z1342,(R (R Z7563 u64 64) u128 128),Z1342,Z1342⟩,(R Z2237 u108 108),(R u109 (R u93 Z3151 93) 109),(R Z6000 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6124,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1389,(R (R (R Z7626 u64 64) u118 118) u128 128),Z1389,Z1389⟩,(R u109 Z2317 109),Z3319⟩,⟨⟨(R u12 Z471 12),(R (R Z6532 u64 64) u128 128),(R u12 Z471 12),(R u12 Z471 12)⟩,(R u29 Z1504 29),(R u113 Z2557 113),Z3861⟩,⟨⟨Z980,(R Z6821 u68 68),Z980,Z980⟩,(R Z1815 u97 97),(R Z2834 u103 103),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z1187,Z7318,Z1187,Z1187⟩,(R u39 Z2035 39),Z3005,Z5711⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6224,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1408,(R (R Z7677 u64 64) u128 128),Z1408,Z1408⟩,(R u45 Z2337 45),Z3495⟩,⟨⟨(R u12 Z522 12),Z6616,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u29 Z1555 29),(R u113 Z2615 113),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u20 Z999 20),(R Z6848 u68 68),(R u20 Z999 20),(R u20 Z999 20)⟩,(R u44 Z1832 44),Z2859,(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R u20 Z1212 20),(R (R Z7369 u64 64) u128 128),(R u20 Z1212 20),(R u20 Z1212 20)⟩,Z2136,Z3046,Z5840⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6416,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 (R u12 Z1433 12) 20),(R (R (R Z7726 u64 64) u118 118) u128 128),(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,(R u45 Z2394 45),Z3644⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z6708 u64 64) u128 128),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,(R (R Z1632 u16 16) u64 64),(R Z2676 u84 84),(R (R (R (R Z4781 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u93 Z1083 93),(R Z6954 u118 118),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u45 (R u39 Z1873 39) 45),(R u113 Z2928 113),(R (R Z5295 u15 15) u79 79)⟩,⟨⟨(R u93 Z1292 93),Z7512,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2188 u108 108),Z3093,(R Z5976 u68 68)⟩⟩,⟨⟨⟨(R Z297 u72 72),Z6472,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1487 93),Z7804,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2512 113),Z3769⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z6795 u68 68),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,Z1755,Z2757,(R (R Z4819 u8 8) u72 72)⟩,⟨⟨(R Z1145 u118 118),Z7120,(R Z1145 u118 118),(R Z1145 u118 118)⟩,(R Z1971 u118 118),Z2975,Z5555⟩,⟨⟨Z1348,Z7572,Z1348,Z1348⟩,Z2241,Z3183,(R Z6014 u68 68)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6148,Z35,Z35⟩,⟨Z1393,Z7637,Z1393,Z1393⟩,(R u109 Z2321 109),Z3337⟩,⟨⟨Z491,Z6556,Z491,Z491⟩,(R u29 Z1509 29),(R u49 Z2577 49),Z3874⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R (R Z6828 u64 64) u68 68) u128 128),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R u44 Z1820 44),(R Z2838 u103 103),(R (R Z4862 u8 8) u72 72)⟩,⟨⟨Z1196,(R (R Z7331 u64 64) u128 128),Z1196,Z1196⟩,Z2068,Z3026,Z5747⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6290 u64 64) u128 128),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1412,(R (R Z7696 u64 64) u128 128),Z1412,Z1412⟩,(R u109 Z2357 109),Z3566⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z6656 u118 118),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,(R u93 Z1580 93),Z2628,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u20 Z1003 20),(R (R Z6858 u68 68) u118 118),(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u44 Z1836 44),Z2872,(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z1229,(R (R (R Z7391 u64 64) u118 118) u128 128),Z1229,Z1229⟩,Z2156,Z3050,Z5851⟩⟩,⟨⟨⟨Z267,(R Z6432 u118 118),Z267,Z267⟩,⟨Z1452,Z7735,Z1452,Z1452⟩,(R u109 Z2420 109),Z3672⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6752 u68 68),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u80 Z1649 80),(R Z2680 u84 84),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z1111,Z7001,Z1111,Z1111⟩,(R (R Z1920 u97 97) u103 103),Z2942,Z5422⟩,⟨⟨Z1321,(R (R Z7521 u64 64) u128 128),Z1321,Z1321⟩,(R u44 Z2199 44),(R Z3102 u108 108),(R Z5984 u68 68)⟩⟩,⟨⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z6490 u64 64) u128 128),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1491 93),(R (R Z7816 u64 64) u128 128),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2523 49),Z3794⟩,⟨⟨Z883,(R Z6804 u68 68),Z883,Z883⟩,(R Z1762 u97 97),(R u39 Z2795 39),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z1154,(R (R Z7169 u64 64) u128 128),Z1154,Z1154⟩,(R Z1975 u118 118),Z2985,Z5598⟩,⟨⟨Z1354,Z7580,Z1354,Z1354⟩,(R u44 (R u12 Z2252 12) 44),(R Z3209 u118 118),(R Z6024 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6160,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1400,Z7654,Z1400,Z1400⟩,(R u109 Z2325 109),Z3385⟩,⟨⟨Z504,Z6572,Z504,Z504⟩,(R u93 Z1530 93),(R u49 Z2591 49),Z3879⟩,⟨⟨(R u20 Z991 20),(R (R Z6834 u68 68) u118 118),(R u20 Z991 20),(R u20 Z991 20)⟩,Z1824,Z2843,(R (R Z4867 u8 8) u72 72)⟩,⟨⟨Z1200,Z7343,Z1200,Z1200⟩,(R (R Z2080 u72 72) u103 103),Z3032,Z5771⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6378,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1418 20),Z7703,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u109 Z2361 109),Z3615⟩,⟨⟨(R Z564 u79 79),(R Z6676 u118 118),(R Z564 u79 79),(R Z564 u79 79)⟩,(R u93 Z1592 93),Z2659,(R (R (R (R Z4772 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z1007 20),(R Z6872 u68 68),(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z1847,(R (R Z2887 u118 118) u128 128),Z5174⟩,⟨⟨(R (R Z1248 u72 72) u84 84),Z7490,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,Z2179,(R u44 Z3055 44),(R Z5954 u68 68)⟩⟩,⟨⟨⟨Z283,Z6440,Z283,Z283⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z7758 u64 64) u128 128),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,(R (R Z2482 u108 108) u128 128),Z3691⟩,⟨⟨(R Z695 u16 16),(R Z6768 u68 68),(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1733 u33 33),(R Z2731 u118 118),(R (R Z4808 u8 8) u72 72)⟩,⟨⟨Z1124,Z7086,Z1124,Z1124⟩,Z1940,Z2958,Z5454⟩,⟨⟨Z1330,(R Z7552 u118 118),Z1330,Z1330⟩,Z2230,(R u45 (R u29 Z3121 29) 45),(R Z5992 u68 68)⟩⟩,⟨⟨⟨(R (R Z352 u79 79) u103 103),Z6500,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1495 93),(R (R (R Z7847 u64 64) u118 118) u128 128),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2528 49),Z3826⟩,⟨⟨Z927,(R Z6810 u68 68),Z927,Z927⟩,(R Z1789 u33 33),(R u39 Z2807 39),(R (R Z4837 u8 8) u72 72)⟩,⟨⟨Z1175,Z7238,Z1175,Z1175⟩,(R u39 Z1987 39),Z2992,Z5615⟩,⟨⟨Z1358,(R (R Z7587 u64 64) u128 128),Z1358,Z1358⟩,(R u44 (R u12 Z2260 12) 44),(R Z3235 u64 64),Z6060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6098 u64 64) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1384,(R Z7618 u118 118),Z1384,Z1384⟩,(R u109 Z2314 109),(R Z3261 u128 128)⟩,⟨⟨(R u65 Z446 65),Z6520,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u29 Z1501 29),(R u113 Z2551 113),Z3847⟩,⟨⟨(R u20 Z941 20),(R (R (R Z6817 u64 64) u68 68) u128 128),(R u20 Z941 20),(R u20 Z941 20)⟩,(R (R Z1812 u97 97) u103 103),Z2822,(R (R Z4848 u8 8) u72 72)⟩,⟨⟨Z1182,(R (R Z7291 u64 64) u128 128),Z1182,Z1182⟩,(R u39 Z2031 39),Z2998,Z5689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6200,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1405,(R (R Z7666 u64 64) u128 128),Z1405,Z1405⟩,(R u45 Z2332 45),Z3455⟩,⟨⟨Z510,(R (R Z6600 u64 64) u128 128),Z510,Z510⟩,(R u93 Z1535 93),(R u113 Z2612 113),(R (R (R (R Z4751 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z996 20),(R Z6842 u68 68),(R u20 Z996 20),(R u20 Z996 20)⟩,(R u44 Z1829 44),Z2852,(R (R Z4885 u8 8) u72 72)⟩,⟨⟨(R u20 Z1206 20),Z7351,(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u109 Z2116 109),Z3042,Z5788⟩⟩,⟨⟨⟨Z194,Z6408,Z194,Z194⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z7718 u118 118),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,Z2382,Z3637⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z6696,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,(R (R Z1629 u16 16) u64 64),Z2668,(R (R (R (R Z4778 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z6883 u64 64) u68 68) u128 128),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R Z1868 u68 68) u108 108),Z2893,(R (R Z5271 u15 15) u79 79)⟩,⟨⟨(R u93 Z1281 93),Z7506,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2185 u108 108),Z3080,(R Z5964 u68 68)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z6460,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1484 93),(R (R (R Z7790 u64 64) u118 118) u128 128),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2507 113),Z3763⟩,⟨⟨Z714,(R (R (R Z6778 u64 64) u68 68) u128 128),Z714,Z714⟩,Z1751,Z2750,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z1142,Z7107,Z1142,Z1142⟩,Z1951,Z2969,Z5480⟩,⟨⟨Z1344,Z7567,Z1344,Z1344⟩,(R Z2238 u108 108),Z3158,(R Z6006 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6126,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1390,(R (R Z7629 u64 64) u128 128),Z1390,Z1390⟩,(R u109 Z2318 109),Z3320⟩,⟨⟨(R u12 Z472 12),Z6536,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u29 Z1506 29),(R u113 Z2558 113),Z3866⟩,⟨⟨Z981,(R Z6823 u68 68),Z981,Z981⟩,(R (R Z1817 u97 97) u103 103),Z2835,(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z1193,(R (R Z7319 u64 64) u128 128),Z1193,Z1193⟩,(R u39 Z2038 39),Z3006,Z5715⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6230 u64 64) u128 128),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1409,(R Z7678 u118 118),Z1409,Z1409⟩,(R u45 Z2338 45),Z3500⟩,⟨⟨Z554,Z6620,Z554,Z554⟩,(R u29 Z1557 29),(R u113 Z2616 113),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u20 Z1000 20),(R Z6850 u68 68),(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R u44 Z1833 44),(R Z2861 u64 64),(R (R Z4894 u8 8) u72 72)⟩,⟨⟨(R u20 Z1214 20),(R (R Z7376 u64 64) u128 128),(R u20 Z1214 20),(R u20 Z1214 20)⟩,(R u44 Z2150 44),Z3047,Z5847⟩⟩,⟨⟨⟨Z244,Z6420,Z244,Z244⟩,⟨Z1440,(R (R Z7729 u64 64) u128 128),Z1440,Z1440⟩,(R u45 (R u39 Z2396 39) 45),Z3645⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z6712 u64 64) u128 128),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,(R u80 Z1638 80),(R Z2677 u84 84),(R (R (R (R Z4782 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1095,Z6971,Z1095,Z1095⟩,(R u109 Z1905 109),(R u113 Z2933 113),(R (R Z5305 u15 15) u79 79)⟩,⟨⟨(R u93 Z1293 93),Z7516,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2189,(R (R Z3099 u108 108) u128 128),(R Z5978 u68 68)⟩⟩,⟨⟨⟨Z298,(R Z6476 u118 118),Z298,Z298⟩,⟨(R u93 Z1488 93),(R (R Z7807 u64 64) u128 128),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2515 113),Z3771⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z6800 u68 68),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,(R Z1759 u97 97),Z2759,(R (R Z4822 u8 8) u72 72)⟩,⟨⟨(R Z1146 u118 118),Z7124,(R Z1146 u118 118),(R Z1146 u118 118)⟩,Z1972,Z2976,Z5568⟩,⟨⟨Z1349,Z7574,Z1349,Z1349⟩,(R u44 (R u12 Z2246 12) 44),(R (R Z3205 u118 118) u128 128),(R Z6016 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6152 u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1394,(R Z7638 u118 118),Z1394,Z1394⟩,(R u109 Z2322 109),Z3339⟩,⟨⟨Z492,Z6560,Z492,Z492⟩,(R u29 Z1510 29),(R u49 Z2578 49),Z3875⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R Z6830 u68 68),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1821,(R Z2839 u103 103),(R (R Z4863 u8 8) u72 72)⟩,⟨⟨Z1197,Z7332,Z1197,Z1197⟩,Z2070,Z3028,Z5754⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6292 u64 64) u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1413,Z7697,Z1413,Z1413⟩,(R u109 Z2358 109),Z3572⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z6658,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,(R u93 Z1581 93),(R u20 Z2646 20),(R (R (R (R Z4769 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z1004 20),(R (R (R Z6862 u64 64) u68 68) u128 128),(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1837,Z2873,(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z1231,(R (R Z7394 u64 64) u128 128),Z1231,Z1231⟩,Z2170,Z3051,Z5852⟩⟩,⟨⟨⟨(R Z270 u8 8),Z6434,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z7740 u64 64) u128 128),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,Z2435,Z3675⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z6763 u64 64) u68 68) u128 128),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R Z1654 u128 128),(R u49 Z2682 49),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z1114,Z7010,Z1114,Z1114⟩,Z1924,Z2946,Z5433⟩,⟨⟨Z1322,(R (R Z7530 u64 64) u128 128),Z1322,Z1322⟩,Z2203,(R (R Z3103 u108 108) u128 128),(R Z5986 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z6492 u64 64) u128 128),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1492 93),(R Z7833 u118 118),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2524 49),Z3813⟩,⟨⟨(R u20 Z894 20),(R (R (R Z6805 u64 64) u68 68) u128 128),(R u20 Z894 20),(R u20 Z894 20)⟩,(R Z1763 u97 97),Z2796,(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z1155,(R (R Z7187 u64 64) u128 128),Z1155,Z1155⟩,(R Z1976 u118 118),Z2986,Z5605⟩,⟨⟨Z1355,Z7582,Z1355,Z1355⟩,(R u44 (R u12 Z2255 12) 44),Z3211,(R (R (R Z6026 u64 64) u68 68) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z6168 u64 64) u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1401,(R (R Z7659 u64 64) u128 128),Z1401,Z1401⟩,(R u109 Z2326 109),Z3433⟩,⟨⟨(R Z506 u76 76),Z6578,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u93 Z1531 93),(R u113 Z2602 113),Z3880⟩,⟨⟨(R u20 Z992 20),(R Z6835 u68 68),(R u20 Z992 20),(R u20 Z992 20)⟩,Z1825,Z2844,(R (R Z4869 u8 8) u72 72)⟩,⟨⟨Z1201,Z7344,Z1201,Z1201⟩,(R (R Z2081 u72 72) u103 103),Z3033,Z5772⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6400 u64 64) u128 128),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u12 Z1419 12),(R (R Z7704 u64 64) u128 128),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u109 Z2362 109),Z3619⟩,⟨⟨(R u12 Z567 12),(R Z6680 u118 118),(R u12 Z567 12),(R u12 Z567 12)⟩,(R u93 Z1594 93),Z2660,(R (R (R (R Z4773 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z1008 20),(R (R (R Z6873 u64 64) u68 68) u128 128),(R u20 Z1008 20),(R u20 Z1008 20)⟩,Z1850,(R Z2889 u118 118),(R (R Z5219 u15 15) u79 79)⟩,⟨⟨(R (R Z1250 u72 72) u84 84),Z7495,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,Z2180,(R u44 Z3060 44),(R Z5956 u68 68)⟩⟩,⟨⟨⟨Z290,(R (R Z6448 u64 64) u128 128),Z290,Z290⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R (R Z7762 u64 64) u118 118) u128 128),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,(R u49 Z2492 49),Z3733⟩,⟨⟨Z696,(R Z6771 u68 68),Z696,Z696⟩,(R Z1735 u33 33),Z2736,(R (R Z4809 u8 8) u72 72)⟩,⟨⟨Z1127,Z7091,Z1127,Z1127⟩,Z1943,Z2959,Z5464⟩,⟨⟨Z1335,Z7555,Z1335,Z1335⟩,Z2232,(R u109 (R u93 Z3141 93) 109),(R Z5994 u68 68)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z6504,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1496 93),(R (R (R Z7848 u64 64) u118 118) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2529 49),Z3827⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R Z6812 u68 68),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,Z1799,Z2815,(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z1177,(R Z7243 u118 118),Z1177,Z1177⟩,(R u39 Z1996 39),Z2993,Z5621⟩,⟨⟨Z1359,(R (R Z7604 u64 64) u128 128),Z1359,Z1359⟩,(R u44 (R u12 Z2261 12) 44),Z3255,Z6068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6118,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1385,Z7621,Z1385,Z1385⟩,(R u109 Z2315 109),Z3263⟩,⟨⟨Z455,Z6524,Z455,Z455⟩,(R u29 Z1502 29),(R u113 Z2552 113),Z3848⟩,⟨⟨(R Z962 u17 17),(R Z6818 u68 68),(R Z962 u17 17),(R Z962 u17 17)⟩,(R (R Z1813 u97 97) u103 103),Z2828,(R (R Z4850 u8 8) u72 72)⟩,⟨⟨Z1183,Z7307,Z1183,Z1183⟩,(R u39 Z2032 39),Z2999,Z5708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6204,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1406,(R Z7673 u118 118),Z1406,Z1406⟩,(R u45 Z2335 45),Z3456⟩,⟨⟨(R Z511 u76 76),Z6606,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u93 Z1536 93),(R u113 Z2613 113),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R u20 Z997 20),(R (R Z6843 u68 68) u118 118),(R u20 Z997 20),(R u20 Z997 20)⟩,Z1830,Z2853,(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R u20 Z1208 20),(R (R Z7352 u64 64) u128 128),(R u20 Z1208 20),(R u20 Z1208 20)⟩,(R u109 Z2121 109),Z3044,Z5801⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6410,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z7719,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,(R u45 (R u39 Z2384 39) 45),Z3639⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z6700 u64 64) u128 128),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R (R Z1630 u16 16) u64 64),Z2671,(R (R (R (R Z4779 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u93 Z1077 93),Z6921,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R Z1869 u68 68) u108 108),(R u49 Z2895 49),(R (R Z5273 u15 15) u79 79)⟩,⟨⟨(R u93 Z1286 93),(R Z7507 u118 118),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2186 u108 108),Z3082,(R Z5968 u68 68)⟩⟩,⟨⟨⟨(R Z295 u72 72),Z6464,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1485 93),(R (R Z7796 u64 64) u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2508 113),Z3765⟩,⟨⟨Z722,(R Z6793 u68 68),Z722,Z722⟩,Z1752,Z2754,(R (R Z4816 u8 8) u72 72)⟩,⟨⟨(R Z1143 u118 118),(R (R Z7117 u64 64) u128 128),(R Z1143 u118 118),(R Z1143 u118 118)⟩,Z1957,Z2970,Z5547⟩,⟨⟨Z1345,Z7569,Z1345,Z1345⟩,(R Z2239 u108 108),(R Z3181 u64 64),(R Z6008 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6130,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1391,Z7634,Z1391,Z1391⟩,(R u109 Z2319 109),Z3326⟩,⟨⟨(R u12 Z475 12),Z6546,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u29 Z1507 29),Z2575,Z3868⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z6824 u68 68) u118 118),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z1818,(R Z2836 u103 103),(R (R Z4859 u8 8) u72 72)⟩,⟨⟨Z1194,Z7321,Z1194,Z1194⟩,(R Z2056 u8 8),Z3009,Z5716⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6238,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1410,(R (R Z7684 u64 64) u128 128),Z1410,Z1410⟩,(R u45 Z2339 45),Z3531⟩,⟨⟨Z558,Z6624,Z558,Z558⟩,(R u29 Z1566 29),(R u113 Z2617 113),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u20 Z1001 20),(R (R (R Z6855 u64 64) u68 68) u128 128),(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z1834,(R Z2864 u64 64),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨Z1216,(R Z7383 u118 118),Z1216,Z1216⟩,(R u44 Z2151 44),Z3048,Z5848⟩⟩,⟨⟨⟨Z247,Z6426,Z247,Z247⟩,⟨Z1443,(R (R Z7731 u64 64) u128 128),Z1443,Z1443⟩,(R u109 Z2409 109),Z3649⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6720 u68 68),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u80 Z1640 80),(R Z2678 u84 84),(R (R (R (R Z4783 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1107,(R Z6987 u118 118),Z1107,Z1107⟩,(R u109 Z1906 109),(R u113 Z2934 113),(R (R Z5309 u15 15) u79 79)⟩,⟨⟨(R Z1304 u81 81),(R Z7517 u118 118),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u44 Z2197 44),(R Z3100 u128 128),(R Z5980 u68 68)⟩⟩,⟨⟨⟨(R Z299 u72 72),Z6480,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1489 93),(R Z7808 u118 118),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3773⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z6801 u68 68) u118 118),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,(R Z1760 u97 97),Z2787,(R (R Z4823 u8 8) u72 72)⟩,⟨⟨(R Z1147 u118 118),(R (R Z7127 u64 64) u128 128),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R Z1973 u118 118),Z2983,Z5587⟩,⟨⟨Z1350,(R (R Z7577 u64 64) u128 128),Z1350,Z1350⟩,(R u44 (R u12 Z2249 12) 44),(R (R Z3206 u118 118) u128 128),(R Z6018 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6154,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1395,Z7639,Z1395,Z1395⟩,(R u109 Z2323 109),Z3375⟩,⟨⟨Z502,Z6564,Z502,Z502⟩,(R u93 Z1527 93),(R u49 Z2579 49),Z3877⟩,⟨⟨(R Z988 u81 81),(R Z6831 u68 68),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1822,Z2840,(R (R Z4864 u8 8) u72 72)⟩,⟨⟨Z1198,Z7341,Z1198,Z1198⟩,Z2073,Z3029,Z5757⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6350,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1415 20),(R Z7700 u118 118),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 Z2359 109),Z3613⟩,⟨⟨(R Z562 u76 76),(R (R Z6670 u64 64) u128 128),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u93 Z1583 93),(R u20 Z2648 20),(R (R (R (R Z4770 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z1005 20),(R (R Z6869 u68 68) u118 118),(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u44 Z1838 44),Z2876,Z5093⟩,⟨⟨Z1236,(R (R Z7397 u64 64) u128 128),Z1236,Z1236⟩,Z2171,Z3052,Z5857⟩⟩,⟨⟨⟨Z281,Z6436,Z281,Z281⟩,⟨(R Z1461 u84 84),Z7742,(R Z1461 u84 84),(R Z1461 u84 84)⟩,(R (R Z2459 u16 16) u64 64),Z3677⟩,⟨⟨Z671,(R Z6765 u68 68),Z671,Z671⟩,Z1712,(R u113 Z2719 113),(R (R Z4803 u8 8) u72 72)⟩,⟨⟨Z1119,(R Z7022 u118 118),Z1119,Z1119⟩,Z1936,Z2947,Z5439⟩,⟨⟨Z1327,Z7535,Z1327,Z1327⟩,Z2209,(R (R Z3104 u108 108) u128 128),(R Z5988 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z6494,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1493 93),(R (R Z7839 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2525 49),Z3816⟩,⟨⟨(R u20 Z897 20),(R Z6806 u68 68),(R u20 Z897 20),(R u20 Z897 20)⟩,Z1765,(R u39 Z2797 39),(R (R Z4835 u8 8) u72 72)⟩,⟨⟨Z1158,(R Z7210 u118 118),Z1158,Z1158⟩,(R u39 Z1983 39),Z2987,Z5608⟩,⟨⟨Z1356,(R Z7583 u118 118),Z1356,Z1356⟩,(R u44 (R u12 Z2257 12) 44),(R Z3232 u64 64),(R (R (R Z6028 u64 64) u68 68) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z6182,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1402,Z7661,Z1402,Z1402⟩,(R u109 Z2328 109),Z3451⟩,⟨⟨(R Z507 u76 76),Z6580,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u93 Z1532 93),(R u113 Z2603 113),Z3881⟩,⟨⟨(R u20 Z993 20),(R (R (R Z6838 u64 64) u68 68) u128 128),(R u20 Z993 20),(R u20 Z993 20)⟩,(R u44 Z1826 44),Z2846,(R (R Z4871 u8 8) u72 72)⟩,⟨⟨(R u20 Z1202 20),Z7345,(R u20 Z1202 20),(R u20 Z1202 20)⟩,Z2083,Z3034,Z5773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6402,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z7706,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,(R u109 Z2363 109),Z3632⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R (R Z6686 u64 64) u118 118) u128 128),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,Z1606,Z2662,(R (R (R (R Z4774 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z1009 20),(R (R (R (R Z6877 u64 64) u68 68) u118 118) u128 128),(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z1856,(R (R Z2890 u118 118) u128 128),(R (R Z5231 u15 15) u79 79)⟩,⟨⟨(R (R Z1252 u72 72) u84 84),(R Z7496 u118 118),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,Z2182,(R u44 Z3062 44),(R Z5958 u68 68)⟩⟩,⟨⟨⟨Z291,Z6450,Z291,Z291⟩,⟨(R (R Z1465 u76 76) u84 84),Z7770,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,(R u49 Z2499 49),Z3756⟩,⟨⟨(R u80 Z708 80),(R Z6773 u68 68),(R u80 Z708 80),(R u80 Z708 80)⟩,(R Z1736 u33 33),Z2742,(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z1132,Z7099,Z1132,Z1132⟩,Z1945,Z2962,Z5466⟩,⟨⟨Z1336,(R (R Z7556 u64 64) u128 128),Z1336,Z1336⟩,Z2235,(R u109 (R u93 Z3147 93) 109),(R Z5996 u68 68)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z6510,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),(R (R Z7850 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2530 49),Z3829⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z6813 u68 68) u118 118),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,Z1800,Z2817,(R (R Z4840 u8 8) u72 72)⟩,⟨⟨Z1179,(R (R Z7247 u64 64) u128 128),Z1179,Z1179⟩,(R u39 Z1998 39),Z2994,Z5653⟩,⟨⟨Z1360,Z7606,Z1360,Z1360⟩,(R u44 (R u12 Z2262 12) 44),(R Z3258 u128 128),Z6078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6120,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1388,(R (R Z7622 u64 64) u128 128),Z1388,Z1388⟩,(R u109 Z2316 109),Z3318⟩,⟨⟨Z459,(R (R Z6530 u64 64) u128 128),Z459,Z459⟩,(R u29 Z1503 29),(R u113 Z2556 113),Z3854⟩,⟨⟨Z979,(R Z6820 u68 68),Z979,Z979⟩,(R (R Z1814 u97 97) u103 103),Z2831,(R (R Z4855 u8 8) u72 72)⟩,⟨⟨Z1184,Z7314,Z1184,Z1184⟩,(R u39 Z2033 39),Z3000,Z5710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6220,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1407,Z7674,Z1407,Z1407⟩,(R u45 Z2336 45),Z3491⟩,⟨⟨Z512,Z6608,Z512,Z512⟩,(R u29 Z1554 29),(R u113 Z2614 113),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R u20 Z998 20),(R (R (R Z6847 u64 64) u68 68) u128 128),(R u20 Z998 20),(R u20 Z998 20)⟩,Z1831,Z2856,(R (R Z4887 u8 8) u72 72)⟩,⟨⟨Z1210,(R (R Z7361 u64 64) u128 128),Z1210,Z1210⟩,(R u109 Z2122 109),Z3045,Z5812⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6412,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u12 Z1432 12),(R (R Z7722 u64 64) u128 128),(R u12 Z1432 12),(R u12 Z1432 12)⟩,(R u45 Z2385 45),Z3642⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z6704,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,(R (R Z1631 u16 16) u64 64),Z2675,(R (R (R (R Z4780 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u93 Z1082 93),Z6948,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R Z1870 u68 68) u108 108),(R u113 Z2921 113),(R (R Z5276 u15 15) u79 79)⟩,⟨⟨(R u93 Z1287 93),(R (R Z7511 u64 64) u128 128),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2187,Z3087,(R Z5974 u68 68)⟩⟩,⟨⟨⟨(R Z296 u72 72),Z6470,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1486 93),(R Z7803 u118 118),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2511 113),Z3767⟩,⟨⟨(R u80 Z819 80),(R Z6794 u68 68),(R u80 Z819 80),(R u80 Z819 80)⟩,Z1753,Z2755,(R (R Z4817 u8 8) u72 72)⟩,⟨⟨(R Z1144 u118 118),Z7119,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1963,Z2972,Z5550⟩,⟨⟨Z1347,Z7570,Z1347,Z1347⟩,(R Z2240 u108 108),(R Z3182 u64 64),(R (R Z6012 u68 68) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6146,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1392,Z7635,Z1392,Z1392⟩,(R u109 Z2320 109),Z3335⟩,⟨⟨Z478,(R Z6552 u118 118),Z478,Z478⟩,(R u29 Z1508 29),(R u49 Z2576 49),Z3873⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R Z6825 u68 68),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,Z1819,(R Z2837 u103 103),(R (R Z4861 u8 8) u72 72)⟩,⟨⟨Z1195,Z7326,Z1195,Z1195⟩,Z2067,Z3018,Z5734⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6256,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1411,(R (R Z7687 u64 64) u128 128),Z1411,Z1411⟩,(R u109 Z2356 109),Z3533⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z6628 u64 64) u128 128),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R u29 Z1568 29),Z2626,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u20 Z1002 20),(R Z6857 u68 68),(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u44 Z1835 44),(R Z2865 u64 64),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R u20 Z1219 20),(R (R Z7387 u64 64) u128 128),(R u20 Z1219 20),(R u20 Z1219 20)⟩,(R u44 Z2152 44),Z3049,Z5850⟩⟩,⟨⟨⟨Z256,Z6428,Z256,Z256⟩,⟨Z1446,Z7733,Z1446,Z1446⟩,(R u109 Z2411 109),Z3651⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z6747 u64 64) u68 68) u128 128),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u80 Z1646 80),(R Z2679 u84 84),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z1108,(R (R Z6991 u64 64) u128 128),Z1108,Z1108⟩,(R u109 Z1917 109),(R u113 Z2939 113),(R (R Z5310 u15 15) u79 79)⟩,⟨⟨Z1307,Z7518,Z1307,Z1307⟩,(R u44 Z2198 44),(R (R Z3101 u108 108) u128 128),(R Z5982 u68 68)⟩⟩,⟨⟨⟨(R (R Z321 u8 8) u15 15),Z6484,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u93 Z1490 93),(R (R Z7814 u64 64) u128 128),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2522,Z3793⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z6802 u68 68),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,(R Z1761 u97 97),Z2792,(R (R Z4825 u8 8) u72 72)⟩,⟨⟨Z1148,(R Z7158 u118 118),Z1148,Z1148⟩,(R Z1974 u118 118),Z2984,Z5588⟩,⟨⟨Z1353,Z7579,Z1353,Z1353⟩,(R u44 (R u12 Z2251 12) 44),(R (R Z3208 u118 118) u128 128),(R Z6020 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6156,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1396,(R (R Z7642 u64 64) u128 128),Z1396,Z1396⟩,(R u109 Z2324 109),Z3380⟩,⟨⟨Z503,(R (R Z6568 u64 64) u128 128),Z503,Z503⟩,(R u93 Z1528 93),(R u49 Z2589 49),Z3878⟩,⟨⟨(R u20 Z990 20),(R Z6833 u68 68),(R u20 Z990 20),(R u20 Z990 20)⟩,(R u44 Z1823 44),Z2841,(R (R Z4866 u8 8) u72 72)⟩,⟨⟨Z1199,(R (R Z7342 u64 64) u128 128),Z1199,Z1199⟩,(R (R Z2079 u72 72) u103 103),Z3031,Z5768⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6358,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u12 Z1416 12),Z7701,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u109 Z2360 109),Z3614⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z6672 u64 64) u128 128),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,(R u93 Z1590 93),Z2649,(R (R (R (R Z4771 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z1006 20),(R Z6870 u68 68),(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z1845,Z2885,Z5138⟩,⟨⟨Z1242,Z7489,Z1242,Z1242⟩,Z2172,Z3054,Z5859⟩⟩,⟨⟨⟨Z282,Z6438,Z282,Z282⟩,⟨(R Z1462 u76 76),(R (R Z7747 u64 64) u128 128),(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u80 Z2470 80),Z3680⟩,⟨⟨(R Z694 u16 16),(R Z6766 u68 68),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1723,(R u113 Z2720 113),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨Z1122,(R (R Z7067 u64 64) u128 128),Z1122,Z1122⟩,Z1937,Z2953,Z5441⟩,⟨⟨Z1328,(R (R Z7545 u64 64) u128 128),Z1328,Z1328⟩,Z2229,(R u45 (R u29 Z3115 29) 45),(R Z5990 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z6496,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1494 93),(R (R (R Z7845 u64 64) u118 118) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2527 49),Z3823⟩,⟨⟨(R Z908 u17 17),(R Z6807 u68 68),(R Z908 u17 17),(R Z908 u17 17)⟩,(R u39 Z1770 39),(R u39 Z2804 39),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z1167,Z7227,Z1167,Z1167⟩,(R u39 Z1984 39),Z2988,Z5610⟩,⟨⟨Z1357,Z7584,Z1357,Z1357⟩,(R u44 (R u12 Z2258 12) 44),(R Z3234 u64 64),Z6050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6192,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1403,(R Z7662 u118 118),Z1403,Z1403⟩,(R u45 Z2330 45),Z3452⟩,⟨⟨(R Z508 u76 76),Z6592,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u93 Z1533 93),(R u113 Z2604 113),Z3882⟩,⟨⟨(R u20 Z994 20),(R Z6839 u68 68),(R u20 Z994 20),(R u20 Z994 20)⟩,(R u44 Z1827 44),Z2847,(R (R Z4872 u8 8) u72 72)⟩,⟨⟨Z1203,(R Z7348 u118 118),Z1203,Z1203⟩,(R u109 Z2110 109),Z3035,Z5777⟩⟩,⟨⟨⟨(R u20 Z157 20),Z6404,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u20 Z1424 20),Z7708,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u109 Z2364 109),Z3633⟩,⟨⟨(R u12 Z573 12),(R (R (R Z6688 u64 64) u118 118) u128 128),(R u12 Z573 12),(R u12 Z573 12)⟩,(R Z1627 u16 16),Z2665,(R (R (R (R Z4775 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z6880 u64 64) u68 68) u128 128),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R Z1866 u68 68) u108 108),(R Z2891 u128 128),(R (R Z5234 u15 15) u79 79)⟩,⟨⟨(R (R Z1253 u72 72) u84 84),(R (R Z7500 u64 64) u128 128),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,(R Z2183 u108 108),(R u44 Z3066 44),(R Z5960 u68 68)⟩⟩,⟨⟨⟨Z292,Z6452,Z292,Z292⟩,⟨(R u29 Z1468 29),(R (R Z7775 u64 64) u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3758⟩,⟨⟨(R u80 Z709 80),(R (R Z6774 u68 68) u118 118),(R u80 Z709 80),(R u80 Z709 80)⟩,Z1749,Z2748,(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z1133,Z7103,Z1133,Z1133⟩,Z1946,Z2965,Z5471⟩,⟨⟨Z1341,(R (R (R Z7560 u64 64) u118 118) u128 128),Z1341,Z1341⟩,(R Z2236 u108 108),(R u109 (R u93 Z3150 93) 109),(R Z5998 u68 68)⟩⟩,⟨⟨⟨(R u65 Z440 65),Z6512,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1498 93),(R u49 Z2532 49),Z3830⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R Z6814 u68 68),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1801,Z2818,(R (R Z4846 u8 8) u72 72)⟩,⟨⟨Z1180,(R (R Z7271 u64 64) u128 128),Z1180,Z1180⟩,(R u39 Z2001 39),Z2995,Z5660⟩,⟨⟨Z1380,Z7608,Z1380,Z1380⟩,(R u45 Z2312 45),(R Z3259 u128 128),(R Z6084 u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16526 ok16526)
