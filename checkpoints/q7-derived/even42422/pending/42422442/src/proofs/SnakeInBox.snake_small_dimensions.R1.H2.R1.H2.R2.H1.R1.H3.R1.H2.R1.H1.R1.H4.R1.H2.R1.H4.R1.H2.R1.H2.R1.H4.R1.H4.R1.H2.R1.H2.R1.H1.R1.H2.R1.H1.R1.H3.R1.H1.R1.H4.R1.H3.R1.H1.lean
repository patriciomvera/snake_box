import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s38614 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 1153011673955860492) (lf 57349)) (node (lf 10773132750418740527108) (lf 95668786282512) (lf 1153056760912593012) (lf 10773132750418740527108)) (node (lf 516127) (lf 864786797241565230) (lf 516127) (lf 516127)) (node (lf 1990819) (lf 1130531059885998102) (lf 1990819) (lf 1990819))) (node (node (lf 13356032135) (lf 3473789) (lf 8560181040999756775438) (lf 13356032135)) (node (lf 59926403964965) (lf 6346391613663047041048) (lf 59926403964965) (lf 59926403964965)) (node (lf 4899528773) (lf 7379517380278345973806) (lf 4899528773) (lf 4899528773)) (node (lf 16980484331) (lf 1071947981182058534) (lf 16980484331) (lf 16980484331))) (node (node (lf 26939175854089) (lf 13690830915) (lf 127550328537120) (lf 26939175854089)) (node (lf 31339638579237) (lf 112160789856286) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309199059) (lf 1135023662652096590) (lf 16309199059) (lf 16309199059)) (node (lf 135805189939383) (lf 140750777180230) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7896026205551422750854) (lf 1008913530592428078) (lf 1153055656166457382) (lf 7896026205551422750854)) (node (lf 4362543129) (lf 116561655005256) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 1098963530625744908) (lf 1827037) (lf 1827037)) (node (lf 3195149) (lf 1107960283042938888) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3457357) (lf 9076626823570268815372) (lf 1204363)) (node (lf 8412526037914533249156) (lf 819750793317302288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208974138999439392) (lf 963870387090407478) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15638241445) (lf 138001863180320) (lf 15638241445) (lf 15638241445))) (node (node (lf 756688309476966532) (lf 11275624464) (lf 7305649324896429572116) (lf 756688309476966532)) (node (lf 1062944631225090188) (lf 963862689435271192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595147913) (lf 9298167915131978907694) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927727) (lf 129752774836272) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 92369916772382) (lf 1098986069003108384) (lf 1220629)) (node (lf 103916265447573) (lf 15033761888) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653364932) (lf 137997836353544) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 860217) (lf 1108015261108060268) (lf 860217) (lf 860217))) (node (node (lf 2214797321) (lf 963877535526600768) (lf 1062977062656868400) (lf 2214797321)) (node (lf 864792845495894168) (lf 123159664394326) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510321741) (lf 882790748645785614) (lf 6510321741) (lf 6510321741)) (node (lf 3490079) (lf 8707745983091911983112) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 1153056753933271052) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 1008906378532012048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728707) (lf 7084333445201925619756) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 1130494776941264932) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217707533) (lf 819744752580083736) (lf 9076689878363098628116) (lf 42334217707533)) (node (lf 91277957943849737030778894) (lf 6715425574329711493144) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59929625468997) (lf 864791189248278582) (lf 59929625468997) (lf 59929625468997)) (node (lf 140753462198504) (lf 1130533261190987832) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 954862087049461892) (lf 107214464679988) (lf 140753863868448) (lf 954862087049461892)) (node (lf 65424767508519) (lf 109962840309806) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 1130533257969762312) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131196) (lf 630578716770140168) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269907) (lf 900803493189845008) (lf 9002902921859335503928) (lf 1269907)) (node (lf 1564827) (lf 7379481342685233922078) (lf 1564827) (lf 1564827)) (node (lf 778327) (lf 738675560972320788) (lf 778327) (lf 778327)) (node (lf 3457325) (lf 6051171644292049518604) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764803079) (lf 3309933) (lf 738668407435853838) (lf 4764803079)) (node (lf 1044936279962468516) (lf 1135030259721961488) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8412670170696942895236) (lf 8265006130714777223212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257833) (lf 1130537657895387172) (lf 15638257833) (lf 15638257833))) (node (node (lf 81604190059559036492267526) (lf 13087637548) (lf 9076861016248450646038) (lf 81604190059559036492267526)) (node (lf 11215908654132681342992) (lf 918817892102406168) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 43435743043599) (lf 7896107289032050409536) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664461525) (lf 1098986071620747332) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118207768879251) (lf 878307491996762156) (lf 8560181053094384680996) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 109963377180726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839069209) (lf 747682759690207244) (lf 5839069209) (lf 5839069209)) (node (lf 3195139) (lf 8707502788712033533960) (lf 3195139) (lf 3195139))) (node (node (lf 35736342749209) (lf 14227767312) (lf 8707908146763358076998) (lf 35736342749209)) (node (lf 12953559221) (lf 9298077834343338311710) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 1071941933398343700) (lf 942181) (lf 942181)) (node (lf 3424567) (lf 747674506507845644) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 1153012773467504652) (lf 155659)) (node (lf 88255274414894044026257412) (lf 11274928144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 954858789789138990) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1098963531296833558) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 1153052356020912142) (lf 79791760533807327459983364)) (node (lf 33538393350157) (lf 7084261376612771282968) (lf 33538393350157) (lf 33538393350157)) (node (lf 4899528713) (lf 7379562416274619760686) (lf 4899528713) (lf 4899528713)) (node (lf 130307900154029) (lf 1107976778201088038) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26940249612301) (lf 1597518) (lf 135247849455648) (lf 26940249612301)) (node (lf 64325255864341) (lf 123155906297886) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 9298167936022699835476) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1112522164304265398) (lf 1071984265065775208) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677910037) (lf 864790095440904244) (lf 1071957873766367280) (lf 1677910037)) (node (lf 101717107974297) (lf 13690847308) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 140754333827084) (lf 1827027) (lf 1827027)) (node (lf 3326223) (lf 1153011673687425032) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3440975) (lf 9076680866765797359628) (lf 1597587)) (node (lf 10847144912193109418018) (lf 95662746484752) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1153027620231151800) (lf 1008911880922333248) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 138004279394336) (lf 16443547845) (lf 16443547845))) (node (node (lf 900812294652502150) (lf 107214061027344) (lf 8560036929110215540756) (lf 900812294652502150)) (node (lf 1433647) (lf 6715389545532692463640) (lf 1433647) (lf 1433647)) (node (lf 15638012041) (lf 7527136372163099492404) (lf 15638012041) (lf 15638012041)) (node (lf 16040911023) (lf 134150821412912) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840614172431630340) (lf 878297595452440606) (lf 1098987168514752544) (lf 83418980840614172431630340)) (node (lf 134702859460757) (lf 100067101294636) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002017000365523092) (lf 1130494775062216712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056427) (lf 1099009161364930670) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462613) (lf 117660831105102) (lf 1071986461069115440) (lf 101715094462613)) (node (lf 516147) (lf 783718704742776862) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 1044920335231418382) (lf 8389369933) (lf 8389369933)) (node (lf 3227941) (lf 8707754990291166740488) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 738668406630514702) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 954868679756480528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926090784102505085681668) (lf 8264925065921484406828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 1130504672546062372) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835717) (lf 918841536568459288) (lf 828744798566613014) (lf 112711552835717)) (node (lf 131403384938639) (lf 8264952076524132401176) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980293) (lf 900819986267308086) (lf 13758980293) (lf 13758980293)) (node (lf 16443662547) (lf 1130537659237564472) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836387863) (lf 116561320149076) (lf 882795691481890852) (lf 47830836387863)) (node (lf 65424633159703) (lf 117659421818926) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951430) (lf 1130537656016338952) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 210014640652382) (lf 7305541231908302716936) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 86440483642843358226989070) (lf 1008889885857349648) (lf 9076861034940148318264) (lf 86440483642843358226989070)) (node (lf 2056371) (lf 8264925058224903012382) (lf 2056371) (lf 2056371)) (node (lf 778271) (lf 85222083657748) (lf 778271) (lf 778271)) (node (lf 3506479) (lf 7305550241306580729868) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 882783596853985294) (lf 2617434119)) (node (lf 1044936279962452104) (lf 95667712540696) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 47834057990151) (lf 8265060173910305767468) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449976939) (lf 140754334023716) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911371) (lf 12080930868) (lf 891802890870751264) (lf 96217938911371)) (node (lf 1369129474381414416) (lf 1134990677303214104) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12322920488879339946054) (lf 963875879145553984) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1135041812513980628) (lf 140750642962500) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615582834823) (lf 107213927071788) (lf 1153055656032239652) (lf 100615582834823)) (node (lf 9076653869361651826838) (lf 117659958689846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696393) (lf 828747552983023628) (lf 696393) (lf 696393)) (node (lf 3350935) (lf 5534689829625983565832) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293663) (lf 92369580179472) (lf 1153051260267364422) (lf 53330676293663)) (node (lf 16980091061) (lf 1134993975838097438) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 137998775877654) (lf 1925349) (lf 1925349)) (node (lf 3391803) (lf 891789696731185164) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1044912086343614476) (lf 1138821)) (node (lf 99517145063557) (lf 783720896249823248) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581121) (lf 864790095776448564) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 137999715434528) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205143287027277828) (lf 3506559) (lf 81367081943060) (lf 9740205143287027277828)) (node (lf 90673421238059478307651596) (lf 7822131139562495524888) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 8265006131814288850990) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484301) (lf 101165472088112) (lf 16980484301) (lf 16980484301))) (node (node (lf 10035244966473436872716) (lf 14362001475) (lf 1044936275599491104) (lf 10035244966473436872716)) (node (lf 93091568025198314593337364) (lf 12080971828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704818709) (lf 1130480481410842632) (lf 5704818709) (lf 5704818709)) (node (lf 974965) (lf 1108013062084804712) (lf 974965) (lf 974965))) (node (node (lf 1677910025) (lf 878307492667850806) (lf 1044942872669356080) (lf 1677910025)) (node (lf 106115288703145) (lf 138552156323916) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728715) (lf 85221680873486) (lf 1728715) (lf 1728715)) (node (lf 3195157) (lf 1044909887320358920) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3178841) (lf 9076689873965052117004) (lf 1409359877)) (node (lf 100617059377319) (lf 1135002771930857488) (lf 100617059377319) (lf 100617059377319)) (node (lf 140750441906360) (lf 1008916278968844360) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892455) (lf 134150821412896) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 117653515821072) (lf 7231952420594004721684) (lf 2885804043)) (node (lf 25841409253391) (lf 774702704026288152) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302214667) (lf 9298023803242437673012) (lf 5302214667) (lf 5302214667)) (node (lf 1958125) (lf 17181925424) (lf 1958125) (lf 1958125))) (node (node (lf 99516071190661) (lf 89620801503262) (lf 1099005860212703264) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 11543363628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839052823) (lf 1130504670667014152) (lf 5839052823) (lf 5839052823)) (node (lf 1711436585662906428) (lf 140753461534830) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 84122707067016) (lf 10200743952) (lf 1108019656671526960) (lf 84122707067016)) (node (lf 11584834534455200006170) (lf 1008898686111711262) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14832804045) (lf 1130534357884059662) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 9076842994153359736840) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3178857) (lf 882783596853854222) (lf 11074183301)) (node (lf 101716168335497) (lf 963880277192015888) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111747322053) (lf 8264952087519248678956) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 1130512369127571492) (lf 16040911015) (lf 16040911015))) (node (node (lf 112161729912970) (lf 1008913529116033048) (lf 140747554947094) (lf 112161729912970)) (node (lf 1071952929991475342) (lf 8264961083723387158552) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15906480325) (lf 918834384776822838) (lf 15906480325) (lf 15906480325)) (node (lf 9224480056519836713138) (lf 891820488761327684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447049751) (lf 138551552704636) (lf 1071946878650023972) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 109963242962996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553853078) (lf 140754333794312) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1720439936224313406) (lf 1152998479547695112) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 105014031999119) (lf 11543085072) (lf 8707755023276515573828) (lf 105014031999119)) (node (lf 9224227824150015983770) (lf 9297969747952281223198) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 882790749048438804) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 9076437672385918910476) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134560903) (lf 3424633) (lf 1107963581577953294) (lf 10134560903)) (node (lf 11611234443) (lf 109961363914776) (lf 11611234443) (lf 11611234443)) (node (lf 127008023060679) (lf 8265096202707324796972) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023324234301610) (lf 882796796832153638) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95667109314694) (lf 12886237248) (lf 91262686642208) (lf 95667109314694)) (node (lf 12282405043) (lf 9298167903037351002136) (lf 12282405043) (lf 12282405043)) (node (lf 15101173961) (lf 8265105220901695832128) (lf 15101173961) (lf 15101173961)) (node (lf 1135041811574325428) (lf 1062958374113345606) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118208171532435) (lf 1135001675037114412) (lf 7305793449980110340134) (lf 118208171532435)) (node (lf 31339772813337) (lf 112163071557696) (lf 31339772813337) (lf 31339772813337)) (node (lf 598041) (lf 891797947766325260) (lf 598041) (lf 598041)) (node (lf 3547567) (lf 8707538817509052563464) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293649) (lf 819741997224149008) (lf 9076861061328427384936) (lf 53330676293649)) (node (lf 4362592303) (lf 810742502201393196) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 85222217875478) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 1107962482066194444) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 140746883989516) (lf 1138823)) (node (lf 125905692565637) (lf 918828887084204048) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806208975238779568176) (lf 1135006073419169844) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 16844718112) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001325701) (lf 83567380201488) (lf 1098959680723746836) (lf 92919001325701)) (node (lf 103915460010125) (lf 819747501359153176) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147973) (lf 8265060175009817395246) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307497500845) (lf 108862053597232) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 15033983072) (lf 1107986671322202144) (lf 12013707411)) (node (lf 134702591025331) (lf 13691584588) (lf 134702591025331) (lf 134702591025331)) (node (lf 117112149942421) (lf 1130484879457419272) (lf 117112149942421) (lf 117112149942421)) (node (lf 974905) (lf 1130534364192292972) (lf 974905) (lf 974905))) (node (node (lf 31337759285257) (lf 1135007172595253302) (lf 1044943972181000240) (lf 31337759285257)) (node (lf 7084382990303170461848) (lf 16912449614) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1663131) (lf 1130494775464869902) (lf 1663131) (lf 1663131)) (node (lf 3359007) (lf 7305739390291907379208) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 8781713105571002810380) (lf 2483134469)) (node (lf 127005875314855) (lf 1008905279020367888) (lf 127005875314855) (lf 127005875314855)) (node (lf 680003) (lf 1008923975550238806) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 138005219033120) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624270987) (lf 13087473688) (lf 7305793440084505690132) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 7084333434206809341976) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1053954476615417994) (lf 1008905279020580916) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17248919785) (lf 1130512370469748792) (lf 17248919785) (lf 17248919785))) (node (node (lf 810731505810817156) (lf 1134996726899245086) (lf 140753326932000) (lf 810731505810817156)) (node (lf 1499191) (lf 138550008840236) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 1130512367248523272) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304224719069) (lf 140753998405750) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 101165338624136) (lf 783709901133381648) (lf 8560172056890246201400) (lf 101165338624136)) (node (lf 1548443) (lf 8264916051025648255006) (lf 1548443) (lf 1548443)) (node (lf 6510338127) (lf 140747891392526) (lf 6510338127) (lf 6510338127)) (node (lf 3309863) (lf 1153055654153191432) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3342697) (lf 1071934784021987342) (lf 1105927)) (node (lf 128105521160357) (lf 116553870327824) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111747289221) (lf 7896026213243641315372) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 1130533259848810532) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 25840603766799) (lf 13087522846) (lf 140747555078166) (lf 25840603766799)) (node (lf 35737416622125) (lf 8265006119719660945432) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629957) (lf 8265105215404137693238) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852433461) (lf 1062957274601717828) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517546408279848181766) (lf 810742501865848876) (lf 8707691955289546227748) (lf 84023517546408279848181766)) (node (lf 135802102669463) (lf 117659824472116) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272585) (lf 85221546655756) (lf 6510272585) (lf 6510272585)) (node (lf 17248821441) (lf 6789041405042750504968) (lf 17248821441) (lf 17248821441))) (node (node (lf 999903581552459926) (lf 12885426192) (lf 9076843027138708570180) (lf 999903581552459926)) (node (lf 8389140541) (lf 7822284265248361283614) (lf 8389140541) (lf 8389140541)) (node (lf 17248821469) (lf 1044920335634071572) (lf 17248821469) (lf 17248821469)) (node (lf 3391797) (lf 1153002877862707212) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 8560117990604973473806) (lf 11208351879)) (node (lf 15771984011) (lf 117657945423896) (lf 15771984011) (lf 15771984011)) (node (lf 1035937878814244998) (lf 6715425586424339398702) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13429788191944845590572) (lf 1044926383417786406) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9346855575561) (lf 13422362691) (lf 140748628738080) (lf 9346855575561)) (node (lf 16308953267) (lf 98966650126366) (lf 16308953267) (lf 16308953267)) (node (lf 15034056904) (lf 9298113886230101524552) (lf 15034056904) (lf 15034056904)) (node (lf 974903) (lf 1098987171132375110) (lf 974903) (lf 974903))) (node (node (lf 118209782210711) (lf 900815593925050414) (lf 1153030367398641702) (lf 118209782210711)) (node (lf 3825655833) (lf 123158187999296) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 1062934733606715404) (lf 761883) (lf 761883)) (node (lf 3293449) (lf 891787497707929608) (lf 3293449) (lf 3293449))) (node (node (lf 1368227) (lf 963857187447488528) (lf 9076870070726705397868) (lf 1368227)) (node (lf 4228309023) (lf 94569274916908) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 1130511268676403222) (lf 1990891) (lf 1990891)) (node (lf 3473729) (lf 7231862344203410636812) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 747674507178983436) (lf 90117)) (node (lf 10773348927599370608674) (lf 100066832859152) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575607) (lf 900815594260594734) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 1062934734277804054) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1122313) (lf 3506557) (lf 9076689875064563744782) (lf 1122313)) (node (lf 33538393350181) (lf 6420178589958019465240) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259987013) (lf 819750794927980590) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726093) (lf 1130534359494672422) (lf 15906726093) (lf 15906726093))) (node (node (lf 26940249612303) (lf 13691805772) (lf 129749620228128) (lf 26940249612303)) (node (lf 29140480991253) (lf 10603839518) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 1008923970718318670) (lf 14295916691) (lf 14295916691)) (node (lf 135805928259798) (lf 140754334302278) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1253401) (lf 1135002774548742190) (lf 882806686598234160) (lf 1253401)) (node (lf 11511056563710617616408) (lf 117661166649416) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1810643) (lf 1130537656284774412) (lf 1810643) (lf 1810643)) (node (lf 3244301) (lf 140746615422984) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3490125) (lf 7305793435686459179020) (lf 1335435)) (node (lf 8412526040113556504708) (lf 864786790262095888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 1008906383364194358) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 108862053597216) (lf 16443613413) (lf 16443613413))) (node (node (lf 900803497552822404) (lf 94568939094032) (lf 1153011674492731412) (lf 900803497552822404)) (node (lf 1062952877763674252) (lf 1008898685709058072) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15638012101) (lf 7084369478396991160372) (lf 15638012101) (lf 15638012101)) (node (lf 7449731119) (lf 138004547862576) (lf 7449731119) (lf 7449731119))) (node (node (lf 46732801155093) (lf 774708756708950046) (lf 1107993268392067104) (lf 46732801155093)) (node (lf 101716973625493) (lf 16912810108) (lf 101716973625493) (lf 101716973625493)) (node (lf 990909030104334484) (lf 738675560167014408) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693418338862825528) (lf 1130538762238869612) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 3825475609) (lf 1008911880586788928) (lf 1099005860212703280) (lf 3825475609)) (node (lf 864792845361676440) (lf 138552827412566) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389402717) (lf 1130511268139532302) (lf 8389402717) (lf 8389402717)) (node (lf 3522847) (lf 9076680864566774104072) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 666610812324053006) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 1135007169977434128) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 7527055302971760164908) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 90170355744804) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887652990688889487364) (lf 864780748853870616) (lf 9076843000750429503508) (lf 9887652990688889487364)) (node (lf 96218744414351) (lf 7084360455804573614104) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 7822284278442500816950) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 1071957876786708536) (lf 1990771) (lf 1990771))) (node (node (lf 954862087250813060) (lf 100066833752118) (lf 140753998102560) (lf 954862087250813060)) (node (lf 65424767508503) (lf 112161863598126) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 1071941932593037320) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345000124) (lf 630578717843881992) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269899) (lf 83568118398992) (lf 1153030368606601272) (lf 1269899)) (node (lf 2056383) (lf 783713201815928862) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 1130493676355878932) (lf 6376054815) (lf 6376054815)) (node (lf 3506477) (lf 6124958620587021942796) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1543626759) (lf 3162479) (lf 747675606690611214) (lf 1543626759)) (node (lf 1044928033423917192) (lf 86871619387416) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8412670172895966150788) (lf 7527172396562072010796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241449) (lf 1107975678689460260) (lf 15638241449) (lf 15638241449))) (node (node (lf 81605370723237347941498886) (lf 11678277678) (lf 1153056754604359702) (lf 81605370723237347941498886)) (node (lf 1369129474381430828) (lf 9298077831044803428376) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 61029271330887) (lf 8265042170506912530496) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104664461493) (lf 1130537660042870852) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 87421443301511) (lf 918828892922937388) (lf 8707755005684329529380) (lf 87421443301511)) (node (lf 9076653869361651925158) (lf 112162400469046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 712729) (lf 1130494775330652172) (lf 712729) (lf 712729)) (node (lf 3219847) (lf 8781289765007005958152) (lf 3219847) (lf 3219847))) (node (node (lf 53328528793625) (lf 14362001424) (lf 9076843028238220197958) (lf 53328528793625)) (node (lf 12953559213) (lf 954849988058923038) (lf 12953559213) (lf 12953559213)) (node (lf 876647) (lf 1130534358286712852) (lf 876647) (lf 876647)) (node (lf 3506487) (lf 76969035431948) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 828739301008605196) (lf 286731)) (node (lf 99517413531813) (lf 117659019165712) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 963865989043896366) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 1130538756467507222) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205138888510980100) (lf 3408255) (lf 1153055654555844622) (lf 9740205138888510980100)) (node (lf 59926672416781) (lf 7379409281792660979736) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 864786791201767470) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980484325) (lf 1130538757541249062) (lf 16980484325) (lf 16980484325))) (node (node (lf 26940249612297) (lf 14228414548) (lf 17180262432) (lf 26940249612297)) (node (lf 64324987297813) (lf 138549069316126) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 137999849668635) (lf 1744981) (lf 1744981)) (node (lf 135805122822326) (lf 1130534363923857512) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 18143619768329) (lf 954862087988478004) (lf 1107986671322202160) (lf 18143619768329)) (node (lf 106115288719529) (lf 116561923440716) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827019) (lf 698139315632504846) (lf 1827019) (lf 1827019)) (node (lf 3375377) (lf 8707610875103090622472) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 1153029266142167052) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 954858784151683088) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231151800) (lf 109962437705800) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 129752774836256) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812294652502148) (lf 98966985670672) (lf 828743699055116308) (lf 900812294652502148)) (node (lf 26941189316623) (lf 7084324427007554584600) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044945627757707400) (lf 864790089736650804) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407344877742) (lf 138005084799024) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10182981059645284720644) (lf 810737553727979550) (lf 1107994367903711264) (lf 10182981059645284720644)) (node (lf 134702322458773) (lf 105564659515436) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653250196) (lf 85221278351368) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2072701) (lf 1130537662861443182) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462601) (lf 1008922877850550356) (lf 1108015258624950320) (lf 101715094462601)) (node (lf 516139) (lf 819747501761806366) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 1130531059349127182) (lf 15101305045) (lf 15101305045)) (node (lf 3260709) (lf 9076689871766028861448) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 747675606019473422) (lf 10000375941)) (node (lf 101716168335525) (lf 963875879145439248) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681079912863791333380) (lf 9297942734051098345516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 882795697320525860) (lf 15638257831) (lf 15638257831))) (node (node (lf 94567463469188) (lf 954852741401444376) (lf 891795194289324054) (lf 94567463469188)) (node (lf 131404458745999) (lf 7084369463003828371480) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758980237) (lf 7896107283534492270646) (lf 13758980237) (lf 13758980237)) (node (lf 16443662515) (lf 1130538758749208632) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447000599) (lf 123156577935456) (lf 891802890870849572) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 123156980039726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917328870719638) (lf 1107970729612066824) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 210014640652350) (lf 8707493781512778776584) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 86441664369572614550798358) (lf 1134990677302771728) (lf 9076897063737167347768) (lf 86441664369572614550798358)) (node (lf 1400987) (lf 7822230222052832739358) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 137998641790996) (lf 15101321431) (lf 15101321431)) (node (lf 3522863) (lf 8559928838321111941132) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764917767) (lf 3342703) (lf 891790796242944014) (lf 4764917767)) (node (lf 1400875) (lf 98966247473176) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 9298077842039919706156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 91269867372582) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 13087703092) (lf 1062939679260966944) (lf 96217938911367)) (node (lf 1466419) (lf 8265096191712208519192) (lf 1466419) (lf 1466419)) (node (lf 12322848423038629232654) (lf 1008911876090347584) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1135041812513980596) (lf 140754334285892) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118207768879239) (lf 963864889196724268) (lf 1062940778772693030) (lf 118207768879239)) (node (lf 9076653868811560468630) (lf 123157516910646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696345) (lf 1130504670935449612) (lf 696345) (lf 696345)) (node (lf 3449251) (lf 666607513789169672) (lf 3449251) (lf 3449251))) (node (node (lf 35736342700049) (lf 774706000279355408) (lf 1153052359779008582) (lf 35736342700049)) (node (lf 16980091053) (lf 9298113863140357341214) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 738675561106538518) (lf 1990885) (lf 1990885)) (node (lf 3473723) (lf 1044912086343483404) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1062926485121531916) (lf 1204357)) (node (lf 125906229469349) (lf 810742494416699408) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356228145) (lf 900818892795478068) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315693605) (lf 91269867290656) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001325703) (lf 3539327) (lf 828743699054985236) (lf 92919001325703)) (node (lf 90673421238057828838834188) (lf 8264852997332330070040) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028745) (lf 900815588220796974) (lf 7047028745) (lf 7047028745)) (node (lf 16980484269) (lf 138001057775664) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 14362894422) (lf 1062950674377408544) (lf 1204243)) (node (lf 93091568007182266614972436) (lf 12215189558) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7852433429) (lf 698136016694919176) (lf 7852433429) (lf 7852433429)) (node (lf 7986913337) (lf 1130538761970434152) (lf 7986913337) (lf 7986913337))) (node (node (lf 3825410071) (lf 900827140072210486) (lf 1062957271447273520) (lf 3825410071)) (node (lf 106115288703129) (lf 14227767374) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056403) (lf 137998239006734) (lf 2056403) (lf 2056403)) (node (lf 3277077) (lf 1062924286098276360) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3211609) (lf 1153030365653811212) (lf 2483101701)) (node (lf 96218610196615) (lf 900818886352863248) (lf 96218610196615) (lf 96218610196615)) (node (lf 565315) (lf 123156577386574) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 138005084799008) (lf 7449944167) (lf 7449944167))) (node (node (lf 80396297311661228071944203) (lf 117660831105040) (lf 7305739396888977145876) (lf 80396297311661228071944203)) (node (lf 61026049810471) (lf 8264916047727113371672) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 7822320306140008218676) (lf 15772262603) (lf 15772262603)) (node (lf 17248936169) (lf 882806692436803640) (lf 17248936169) (lf 17248936169))) (node (node (lf 117108257235077) (lf 107212987547678) (lf 1108013059601661984) (lf 117108257235077)) (node (lf 9002839869819446395028) (lf 116559775957036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7986667543) (lf 882790748243132424) (lf 7986667543) (lf 7986667543)) (node (lf 1711436585126035516) (lf 140754334629998) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 101165338640532) (lf 711652306021711888) (lf 140753863868464) (lf 101165338640532)) (node (lf 1564861) (lf 6420241643651337650206) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 1098963530759962638) (lf 16980353237) (lf 16980353237)) (node (lf 3211559) (lf 1153049057083326472) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 891790796242812942) (lf 13221666949)) (node (lf 128105521160359) (lf 1135017065582231568) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111478853765) (lf 9297969755648862617644) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781959) (lf 1044925283906158628) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891447050372) (lf 1134996726496591896) (lf 738672805482364950) (lf 918828891447050372)) (node (lf 1071961176664260750) (lf 9297978751853001097240) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758931085) (lf 7896125297933001785398) (lf 13758931085) (lf 13758931085)) (node (lf 2007157) (lf 1130512371275055172) (lf 2007157) (lf 2007157))) (node (node (lf 84022336846697872777953286) (lf 783720904101576748) (lf 1098968476816900132) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 112162266251316) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 698136016963354636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050849) (lf 639585916024897544) (lf 17249050849) (lf 17249050849))) (node (node (lf 122606218043535) (lf 11677319184) (lf 9076689904751377694788) (lf 122606218043535)) (node (lf 1548349) (lf 7896026205547059920926) (lf 1548349) (lf 1548349)) (node (lf 6510321697) (lf 1130511268542185492) (lf 6510321697) (lf 6510321697)) (node (lf 3309873) (lf 1152999579327774732) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 140747018207246) (lf 11208302727)) (node (lf 15772000427) (lf 112160387203096) (lf 15772000427) (lf 15772000427)) (node (lf 118210990497927) (lf 9298113870836938735660) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941613) (lf 1130511269750145062) (lf 1941613) (lf 1941613))) (node (node (lf 95668115988618) (lf 12885450816) (lf 828753594659684384) (lf 95668115988618)) (node (lf 12148170899) (lf 11275583518) (lf 12148170899) (lf 12148170899)) (node (lf 1679561) (lf 9298167925027583557696) (lf 1679561) (lf 1679561)) (node (lf 2023543) (lf 1130533262130511942) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 810743601377476654) (lf 8560172046994641551398) (lf 118209782145171)) (node (lf 3825655861) (lf 12885540928) (lf 3825655861) (lf 3825655861)) (node (lf 12691792315561036808216) (lf 1130512367516958732) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3178761) (lf 74770012176392) (lf 3178761) (lf 3178761))) (node (node (lf 303139) (lf 864777994168942608) (lf 9076897090125446414440) (lf 303139)) (node (lf 4362592287) (lf 819749701456150572) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 137998776008726) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 140746883858444) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 7305739392490930634764) (lf 1204359)) (node (lf 6641602578041397330052) (lf 94563234840592) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806208975238779568160) (lf 864791195288076342) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906709733) (lf 101165472088096) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370117) (lf 1335312) (lf 1107966880112705556) (lf 110511187370117)) (node (lf 130303739076749) (lf 864783497632940056) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 963865983540903982) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127393965) (lf 138001997414448) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 16912769148) (lf 140749836845088) (lf 14161191059)) (node (lf 134702322573477) (lf 1376334) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206597) (lf 698140414741495816) (lf 134705007206597) (lf 134705007206597)) (node (lf 958569) (lf 1099008061853302892) (lf 958569) (lf 958569))) (node (node (lf 1677893641) (lf 918841539252813888) (lf 1062958370958917680) (lf 1677893641)) (node (lf 864792845495992488) (lf 117661971955796) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9224371956932425629850) (lf 85221681004558) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408159) (lf 8560117987306438590472) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 9076861010750892507148) (lf 4630618117)) (node (lf 127004935774343) (lf 1135006070465789968) (lf 127004935774343) (lf 127004935774343)) (node (lf 1614019) (lf 1135030262674980960) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 17181138976) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624500363) (lf 92369916723224) (lf 9076680871163843870740) (lf 13624500363)) (node (lf 91277957880799342247591950) (lf 7527055291976643887128) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1679437) (lf 1135006070466002996) (lf 1679437) (lf 1679437)) (node (lf 1941737) (lf 1044936279022436408) (lf 1941737) (lf 1941737))) (node (node (lf 954846693886673028) (lf 94569275613228) (lf 1108016358136594464) (lf 954846693886673028)) (node (lf 31339772796967) (lf 98967723868206) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 1044920334828765192) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224719037) (lf 140754334695542) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269787) (lf 810731499300257808) (lf 9076680890955053170744) (lf 1269787)) (node (lf 2056381) (lf 9297933719155262193694) (lf 2056381) (lf 2056381)) (node (lf 794719) (lf 140754333843470) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 1153056753664835592) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1098956382188863502) (lf 1006706695)) (node (lf 128104447385737) (lf 123151745400848) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172896167502018) (lf 8264961094718503436332) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 1071946881670430756) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 1376419) (lf 7305739397988488773654) (lf 43432789811215)) (node (lf 26941189365777) (lf 9298023787849274884120) (lf 26941189365777) (lf 26941189365777)) (node (lf 130305886822541) (lf 9298167919530025418806) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664576213) (lf 1130533261996294212) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84023517546408279781031942) (lf 810742495423397932) (lf 9076626836764408348708) (lf 84023517546408279781031942)) (node (lf 135801968418983) (lf 123157382692916) (lf 135801968418983) (lf 135801968418983)) (node (lf 794711) (lf 137998104789004) (lf 794711) (lf 794711)) (node (lf 141304157438144) (lf 7231763262812585050120) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 999903581552459918) (lf 13422362640) (lf 1153049061109858372) (lf 999903581552459918)) (node (lf 4094074925) (lf 8265006123018195828766) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668572) (lf 1130531059751780372) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424565) (lf 9076473701182937939980) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 9002839848374808018958) (lf 13355835527)) (node (lf 1417261) (lf 123155503644696) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 7822230230848925761582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429720636300764741676) (lf 1130531060959739942) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 18143082831885) (lf 13423370312) (lf 101158828245024) (lf 18143082831885)) (node (lf 16308920467) (lf 100066161770526) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 954875276826361932) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 1130537660177088582) (lf 7986667575) (lf 7986667575))) (node (node (lf 6715326495144419672198) (lf 900827139535339566) (lf 9076861025044543668262) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 138551351017536) (lf 35737953542169) (lf 35737953542169)) (node (lf 778267) (lf 1130533258238197772) (lf 778267) (lf 778267)) (node (lf 3326217) (lf 1044909887320227848) (lf 3326217) (lf 3326217))) (node (node (lf 1400995) (lf 1008893184392282128) (lf 9076897092324469669996) (lf 1400995)) (node (lf 516151) (lf 963864889532268588) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 891797948437413910) (lf 1925315) (lf 1925315)) (node (lf 3506497) (lf 7305649320498383061004) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 7305658327697637818380) (lf 155653)) (node (lf 10773348923200854310916) (lf 105564391079952) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575599) (lf 918829992770109486) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 1071941933532561430) (lf 1876069) (lf 1876069))) (node (node (lf 40133852274697) (lf 3539325) (lf 9003056021156922195982) (lf 40133852274697)) (node (lf 26941055082509) (lf 6641539518842936737816) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 7896026214343152943150) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726061) (lf 1098969578946330662) (lf 15906726061) (lf 15906726061))) (node (node (lf 18143082815497) (lf 1335374) (lf 130849266073632) (lf 18143082815497)) (node (lf 31339638464533) (lf 116558836432926) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 1135030259721961550) (lf 16309215443) (lf 16309215443)) (node (lf 135805928259766) (lf 1062977065811017832) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 18143619768341) (lf 1135014320159031342) (lf 1044936275599491120) (lf 18143619768341)) (node (lf 106115288719541) (lf 123158724870216) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 1107970729880502284) (lf 2056413) (lf 2056413)) (node (lf 3162383) (lf 738665108900970504) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3359055) (lf 8560172032700990390284) (lf 1597579)) (node (lf 1368103) (lf 900815587817930768) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 900825489865244736) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 138001997414432) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812293645844612) (lf 94562496643088) (lf 7231871355800711905300) (lf 900812293645844612)) (node (lf 8707709974640019669132) (lf 6420241640352802766872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490495625) (lf 7896026217641687826484) (lf 13490495625) (lf 13490495625)) (node (lf 13503516619794991923246) (lf 130852286480432) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10182981044251920580612) (lf 878296495940796446) (lf 140750642249760) (lf 10182981044251920580612)) (node (lf 134702591025317) (lf 95669054717996) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364884) (lf 1130493675550572552) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2072827) (lf 140753327317100) (lf 2072827) (lf 2072827))) (node (node (lf 3825410057) (lf 1008913531800387648) (lf 1108013059601662000) (lf 3825410057)) (node (lf 516157) (lf 138553498501216) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 891797947900542990) (lf 6241820749) (lf 6241820749)) (node (lf 3178789) (lf 1153029265873731592) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 675618011578810382) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 900825483422728208) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 783720898397323308) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 137999715532836) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017446539126980612) (lf 878307490654584856) (lf 9076861015148939018260) (lf 81000834017446539126980612)) (node (lf 131403384971431) (lf 810731501045317656) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249052438445024641036) (lf 7896071254737473241142) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7986913395) (lf 1130534360702631992) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 105564391891008) (lf 747687701318516772) (lf 1237015)) (node (lf 30239992635415) (lf 11677581358) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 1130534357481406472) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513899808129212) (lf 6789032397843495747592) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302559) (lf 954846689523597328) (lf 9003056044246666379320) (lf 1302559)) (node (lf 1466539) (lf 7822203200455068467230) (lf 1466539) (lf 1466539)) (node (lf 778319) (lf 747682760227078164) (lf 778319) (lf 778319)) (node (lf 3359023) (lf 639588116121894924) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3211631) (lf 1153012773601722382) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 11275534360) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630279) (lf 900814488709169196) (lf 1630279) (lf 1630279)) (node (lf 15638012073) (lf 1130538757407031332) (lf 15638012073) (lf 15638012073))) (node (node (lf 81605370723245044590043146) (lf 11677491246) (lf 90163174998048) (lf 81605370723245044590043146)) (node (lf 1369121227842879504) (lf 954846689524039704) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232104501263) (lf 8265060184905422045248) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104664330421) (lf 1107993270875504708) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985504407) (lf 918841537910636588) (lf 1153030367264423972) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 12214452278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510256201) (lf 85221546786828) (lf 6510256201) (lf 6510256201)) (node (lf 3227907) (lf 9076437670186895654920) (lf 3227907) (lf 3227907))) (node (node (lf 35736342749201) (lf 15033171984) (lf 1153049061244076102) (lf 35736342749201)) (node (lf 16980123837) (lf 963857187447881758) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 1130537656821645332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277113) (lf 828739301008474124) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 882782497342357516) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 123156577386512) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 1008901985317683246) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 140754333909014) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205143286557491204) (lf 3441023) (lf 1153056754067488782) (lf 9740205143286557491204)) (node (lf 59926403915789) (lf 7526983234382605828120) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028805) (lf 7822284274044454305838) (lf 7047028805) (lf 7047028805)) (node (lf 15906676941) (lf 140748629696550) (lf 15906676941) (lf 15906676941))) (node (node (lf 82208726765350394861289480) (lf 14227767363) (lf 882806686598234144) (lf 82208726765350394861289480)) (node (lf 93089501971846011145191444) (lf 11544100908) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6241820741) (lf 16844718107) (lf 6241820741) (lf 6241820741)) (node (lf 1112522164304265398) (lf 1099005862830047336) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 2214797335) (lf 1135006073083625524) (lf 140749836845104) (lf 2214797335)) (node (lf 106115288719513) (lf 117661435084876) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056415) (lf 698140415144149006) (lf 2056415) (lf 2056415)) (node (lf 3457297) (lf 882780298319101960) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3539279) (lf 8560181039900245147660) (lf 1089541)) (node (lf 10847144912192639614982) (lf 963865983540641808) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 140750441922748) (lf 954873083440300104) (lf 140750441922748) (lf 140750441922748)) (node (lf 15369543845) (lf 130852286480416) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 100066497314832) (lf 1062930883168043028) (lf 1138699)) (node (lf 61026184060967) (lf 7379472332187444281368) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663051) (lf 7822284277342989189172) (lf 1663051) (lf 1663051)) (node (lf 16040960233) (lf 135250333057072) (lf 16040960233) (lf 16040960233))) (node (node (lf 99516071190675) (lf 878301993499017246) (lf 140750776483872) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 109962706092076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 137997836484616) (lf 1761367) (lf 1761367)) (node (lf 1711436585663037532) (lf 1108016360619688046) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 101715094446217) (lf 1135023665269669972) (lf 1108016358136594480) (lf 101715094446217)) (node (lf 516123) (lf 864783498035593246) (lf 516123) (lf 516123)) (node (lf 15101305037) (lf 1062934733740933134) (lf 15101305037) (lf 15101305037)) (node (lf 3309861) (lf 1153030365385375752) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 78068547059726) (lf 11074117765)) (node (lf 92919941079177) (lf 1008911876090232848) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115941660810297348) (lf 7084360466799689891884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 1130511269615927332) (lf 16577847527) (lf 16577847527))) (node (node (lf 112159649513604) (lf 954870333587488792) (lf 1098960780235374614) (lf 112159649513604)) (node (lf 855780147877691534) (lf 819738700300075032) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871749) (lf 8265042165009354391606) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880275) (lf 140749837656120) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832446984211) (lf 123158389915744) (lf 1044925280483147812) (lf 47832446984211)) (node (lf 93696104730989123407855638) (lf 138550143057966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 1130538755527983112) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 210014640521278) (lf 9002641686692668473352) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 86441664369572614550798350) (lf 10603446288) (lf 1153056756886061112) (lf 86441664369572614550798350)) (node (lf 2056363) (lf 7896017198347805163550) (lf 2056363) (lf 2056363)) (node (lf 15101321375) (lf 828747553519894548) (lf 15101321375) (lf 15101321375)) (node (lf 3178801) (lf 8707502790911056789516) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 1044913185855242254) (lf 4765048839)) (node (lf 3154485291) (lf 100065759117336) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 1008900880974069804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 137999849750566) (lf 15906726091) (lf 15906726091))) (node (node (lf 783713206178758790) (lf 12215148598) (lf 1107975676205760544) (lf 783713206178758790)) (node (lf 3691421747) (lf 9298113859841822457880) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879339945998) (lf 8265096213702441074752) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135041812513849524) (lf 1044943975603830854) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782161559) (lf 1008900885470511148) (lf 1107976775717486630) (lf 118209782161559)) (node (lf 1515577) (lf 138550679928886) (lf 1515577) (lf 1515577)) (node (lf 794697) (lf 882790748511567884) (lf 794697) (lf 794697)) (node (lf 3482023) (lf 6789068426640514777096) (lf 3482023) (lf 3482023))) (node (node (lf 53328528744465) (lf 783713199668314128) (lf 9076897071433748742214) (lf 53328528744465)) (node (lf 1564735) (lf 9298167906335885885470) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 747682760361295894) (lf 1876163) (lf 1876163)) (node (lf 3506491) (lf 1062926485121400844) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1098955282677366796) (lf 1335429)) (node (lf 99517413499013) (lf 864785690750451728) (lf 99517413499013) (lf 99517413499013)) (node (lf 35737953509409) (lf 954862088324022324) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852564549) (lf 137999849668640) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370119) (lf 83565232717840) (lf 882786895388737556) (lf 110511187370119)) (node (lf 95119232770189) (lf 9297870665461944008728) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101532526851584983048) (lf 7822320302841473335342) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15906480301) (lf 107762541953072) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 15033720928) (lf 1071957873766367264) (lf 1543675923)) (node (lf 101716973740197) (lf 12886278208) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 1130481580922486792) (lf 64327135043605) (lf 64327135043605)) (node (lf 974953) (lf 140754334580840) (lf 974953) (lf 974953))) (node (node (lf 18143619751945) (lf 963877534855512118) (lf 1098986069003108400) (lf 18143619751945)) (node (lf 101716973658265) (lf 14362001486) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728667) (lf 738675560569667598) (lf 1728667) (lf 1728667)) (node (lf 3162391) (lf 140746615554056) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 9003056020057410568204) (lf 4630585349)) (node (lf 127005338443943) (lf 98961281417232) (lf 127005338443943) (lf 127005338443943)) (node (lf 581699) (lf 963886879764824148) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 135247849324571) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 10939990040) (lf 8560117993903508357140) (lf 9597722763)) (node (lf 34637770711055) (lf 9297933715856727310360) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980235) (lf 8265060178308352278580) (lf 13758980235) (lf 13758980235)) (node (lf 1958121) (lf 1130511270958104632) (lf 1958121) (lf 1958121))) (node (node (lf 117110136316053) (lf 963877533244899358) (lf 140753058463776) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 117659287601196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426781003847) (lf 1130511267736879112) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020088509751603462204) (lf 140753864188020) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 828746454143238280) (lf 92369177477136) (lf 140753998102576) (lf 828746454143238280)) (node (lf 1548467) (lf 7379472335485979164702) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 1107970730014720014) (lf 16980353229) (lf 16980353229)) (node (lf 3227943) (lf 9003074032256896827400) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3228009) (lf 1044913185855111182) (lf 13221798021)) (node (lf 128104447402121) (lf 112155421147152) (lf 128104447402121) (lf 128104447402121)) (node (lf 125907571875973) (lf 7084369473998944649260) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781927) (lf 1130531060825522212) (lf 16577781927) (lf 16577781927))) (node (node (lf 112161729912964) (lf 10940039198) (lf 9076545764274534137878) (lf 112161729912964)) (node (lf 1071961176664227982) (lf 7527136356769936703512) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832738445) (lf 8265060179407863906358) (lf 14832738445) (lf 14832738445)) (node (lf 8389566549) (lf 1044942876092203076) (lf 8389566549) (lf 8389566549))) (node (node (lf 84023517438318590189256710) (lf 783720897659125804) (lf 1107975676205858852) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 12080234548) (lf 101717107859607) (lf 101717107859607)) (node (lf 712789) (lf 698139315498287116) (lf 712789) (lf 712789)) (node (lf 17249050817) (lf 6124958618387998687240) (lf 17249050817) (lf 17249050817))) (node (node (lf 855771350710796430) (lf 12080021520) (lf 1153030369411907652) (lf 855771350710796430)) (node (lf 4362575925) (lf 8264961087021922041886) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348640) (lf 891797948303196180) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195187) (lf 666609712812425228) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 7231952417295469838350) (lf 13355786375)) (node (lf 11745452171) (lf 10201186328) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575462789314) (lf 8265105209906579554348) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792478765) (lf 891803996086911014) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95668115988614) (lf 13087801408) (lf 1071947978161569824) (lf 95668115988614)) (node (lf 16308936883) (lf 94568603549726) (lf 16308936883) (lf 16308936883)) (node (lf 1843405) (lf 1135017065582280776) (lf 1843405) (lf 1843405)) (node (lf 974963) (lf 1071965573368102982) (lf 974963) (lf 974963))) (node (node (lf 100615985488007) (lf 819750800632234030) (lf 1153029267886997542) (lf 100615985488007)) (node (lf 35737953558553) (lf 116561118134336) (lf 35737953558553) (lf 35737953558553)) (node (lf 778333) (lf 1044920335097200652) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 828737101985218568) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 900806791724777488) (lf 1153055660595642472) (lf 319523)) (node (lf 532543) (lf 864785697729937452) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 1130504671606538262) (lf 1892547) (lf 1892547)) (node (lf 3408193) (lf 738667307924226060) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 8707691942095406694412) (lf 1335431)) (node (lf 8412526040113757855906) (lf 1008900880973791248) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806208975238779502624) (lf 900819992307105846) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16443580645) (lf 138001057775648) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261111941) (lf 548880) (lf 140747420729364) (lf 110512261111941)) (node (lf 846771849111306380) (lf 900812294651969560) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15638012103) (lf 1008901980485697582) (lf 15638012103) (lf 15638012103)) (node (lf 9298226494919463764140) (lf 127553751547952) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161207443) (lf 16912449603) (lf 891820483057057824) (lf 14161207443)) (node (lf 134702322573461) (lf 14228455508) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330671253) (lf 1130485978969063432) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852597305) (lf 1130537662727225452) (lf 7852597305) (lf 7852597305))) (node (node (lf 3825410069) (lf 107215269249088) (lf 1107994367903711280) (lf 3825410069)) (node (lf 864792845495992472) (lf 123159530176596) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810525) (lf 137998239137806) (lf 1810525) (lf 1810525)) (node (lf 3440927) (lf 7305793433487435923464) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 1153051256375050252) (lf 2483200005)) (node (lf 100617059360903) (lf 100060793061392) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 6641611587432091074604) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 17181925408) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 774708756306296856) (lf 8560181044298291658772) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 783709903281045528) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551710789) (lf 8265096207105371308084) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105581) (lf 1130531062167699512) (lf 2105581) (lf 2105581))) (node (node (lf 954862087250813074) (lf 95668787241006) (lf 140753461166112) (lf 954862087250813074)) (node (lf 31339772796951) (lf 100067235512366) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038389123694614) (lf 1130531058946473992) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664527037) (lf 5239505895649074839560) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 253979) (lf 819738698689216528) (lf 1153029269094957112) (lf 253979)) (node (lf 1564851) (lf 6715398556030482104350) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 698140415546802196) (lf 6510338079) (lf 6510338079)) (node (lf 3375405) (lf 5534662810227242549260) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543577607) (lf 3195245) (lf 1107963581577822222) (lf 1543577607)) (node (lf 128105521160329) (lf 138546787237904) (lf 128105521160329) (lf 128105521160329)) (node (lf 7822338331541218279556) (lf 864785691690139692) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621353597059760200) (lf 1130534359360454692) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 43433863553039) (lf 1597608) (lf 7305793441184017317910) (lf 43433863553039)) (node (lf 35737416622097) (lf 7822320290746845429784) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854107422429315212) (lf 900825483825446976) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664576181) (lf 1071964473856475204) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 87421443301523) (lf 819749701120606252) (lf 7305793448880598712356) (lf 87421443301523)) (node (lf 135802505322663) (lf 138550545711156) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510272537) (lf 738675560435449868) (lf 6510272537) (lf 6510272537)) (node (lf 3162371) (lf 7305550239107557474312) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140077751713934) (lf 13690830864) (lf 9076861041537218084932) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 900806792127774750) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 1062934734143586324) (lf 843877) (lf 843877)) (node (lf 3359031) (lf 1153003977374351372) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 7305793436785970806798) (lf 11208417415)) (node (lf 26941055131685) (lf 138548666662936) (lf 26941055131685) (lf 26941055131685)) (node (lf 1035945575395639430) (lf 8264952088618760306734) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788191944845393964) (lf 1062940781927301158) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 26939175854093) (lf 13690830883) (lf 107756703318048) (lf 26939175854093)) (node (lf 8929043885775664726162) (lf 105563719991326) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7718215763) (lf 1135019264605536332) (lf 7718215763) (lf 7718215763)) (node (lf 7986667575) (lf 1107994370387132486) (lf 7986667575) (lf 7986667575))) (node (node (lf 7895918115861830975622) (lf 918841538044854318) (lf 1153052357631524902) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 112163608428616) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 1071941932861472780) (lf 680011) (lf 680011)) (node (lf 3457291) (lf 1062924286098145288) (lf 3457291) (lf 3457291))) (node (node (lf 1466531) (lf 1134993975837704208) (lf 1153056760375722092) (lf 1466531)) (node (lf 4228243487) (lf 1008900885806055468) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 1130512368188047382) (lf 1925283) (lf 1925283)) (node (lf 3522881) (lf 8707601870102859120652) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 8707610877302113878028) (lf 90119)) (node (lf 10773348927598900822020) (lf 109962437656592) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575583) (lf 95668786544686) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 1130534358420930582) (lf 7315726437) (lf 7315726437))) (node (node (lf 9739988966106397196292) (lf 3359103) (lf 9076861011850404134926) (lf 9739988966106397196292)) (node (lf 59926672416805) (lf 6715326495137909162008) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028807) (lf 8264961095818015064110) (lf 7047028807) (lf 7047028807)) (node (lf 139104127639757) (lf 1130537658029604902) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175837705) (lf 639043) (lf 134148203610144) (lf 26939175837705)) (node (lf 64325255864357) (lf 117658348077086) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 9298122900026426048596) (lf 14430134419) (lf 14430134419)) (node (lf 135805928128694) (lf 1130533264412213352) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 13745439023113) (lf 819754099167117364) (lf 1062950674377408560) (lf 13745439023113)) (node (lf 101717107974313) (lf 138551887888456) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810587) (lf 140747891376140) (lf 1810587) (lf 1810587)) (node (lf 3244303) (lf 8707601867903835865096) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3408207) (lf 8707745985290935238668) (lf 1335443)) (node (lf 10846928735012479320070) (lf 918829986595848208) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115624304824) (lf 954868685393788992) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 127553751547936) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793297612932) (lf 95668450738192) (lf 7305658332095684329492) (lf 7379454317793297612932)) (node (lf 1062952877763625100) (lf 6641602569237720039448) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595131529) (lf 8264961099116549947444) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943791) (lf 138004682096688) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981059645284720658) (lf 783715955963707422) (lf 1044943972181000224) (lf 10182981059645284720658)) (node (lf 134702591025301) (lf 98967589650476) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098995421161226388) (lf 747682759421771784) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056435) (lf 140754334613612) (lf 2056435) (lf 2056435))) (node (node (lf 84122774184073) (lf 963880284506996808) (lf 140753058463792) (lf 84122774184073)) (node (lf 499763) (lf 774711505488019486) (lf 499763) (lf 499763)) (node (lf 8389369941) (lf 1130512367651176462) (lf 8389369941) (lf 8389369941)) (node (lf 3195173) (lf 8560181037701221892104) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 675618012652552206) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 105558351282192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943860034904130) (lf 7822203208151649861676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577798375) (lf 828752501791981604) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 900827138058944536) (lf 82466593570838) (lf 112711552835723)) (node (lf 131404458746023) (lf 7822230218754297856024) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124504285601153036) (lf 8265006136212335362102) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577896691) (lf 1098979474550980664) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650343447) (lf 11274928163) (lf 828752495148138532) (lf 30238650343447)) (node (lf 34638307581975) (lf 116559910174766) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 1098963530357309448) (lf 135804116066455) (lf 135804116066455)) (node (lf 9335178535360133824700) (lf 7231754255613330292744) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18144022421519) (lf 963853888912556048) (lf 9076843020541638803512) (lf 18144022421519)) (node (lf 1466523) (lf 7895990176750040891422) (lf 1466523) (lf 1466523)) (node (lf 6375989279) (lf 1130494775867523092) (lf 6375989279) (lf 6375989279)) (node (lf 3457327) (lf 7231763265011608305676) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764852231) (lf 3244399) (lf 828740400520232974) (lf 4764852231)) (node (lf 1044936279962468488) (lf 94568200896536) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 47834058006599) (lf 918828887218683948) (lf 47834058006599) (lf 47834058006599)) (node (lf 1049465172316979368) (lf 140748495478820) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81605370723245044590043142) (lf 13087653934) (lf 828752495148040224) (lf 81605370723245044590043142)) (node (lf 1369129474381430800) (lf 963853888912998424) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 61028197523471) (lf 954868679756595264) (lf 61028197523471) (lf 61028197523471)) (node (lf 134705544077493) (lf 1130538759554515012) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118208171548823) (lf 94568939372588) (lf 9076861023945032040484) (lf 118208171548823)) (node (lf 9076626847213796245654) (lf 116560447045686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794709) (lf 137998104920076) (lf 794709) (lf 794709)) (node (lf 3260675) (lf 1152999579059339272) (lf 3260675) (lf 3260675))) (node (node (lf 53328528793617) (lf 16912449552) (lf 9076861042636729712710) (lf 53328528793617)) (node (lf 12685058221) (lf 1008893184392675358) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 1130538756333289492) (lf 1892581) (lf 1892581)) (node (lf 3359035) (lf 882782497342226444) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 891789696731316236) (lf 1106053)) (node (lf 125905692598437) (lf 138549740404752) (lf 125905692598437) (lf 125905692598437)) (node (lf 864796144030826654) (lf 819754099502661684) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852630117) (lf 90170355646496) (lf 7852630117) (lf 7852630117))) (node (node (lf 9740205143287027277830) (lf 3473791) (lf 675621310113693716) (lf 9740205143287027277830)) (node (lf 90671650296583557193433100) (lf 711652309242986520) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 4899512329) (lf 7896071250339426730030) (lf 4899512329) (lf 4899512329)) (node (lf 15906676909) (lf 140754334040102) (lf 15906676909) (lf 15906676909))) (node (node (lf 10035172900632860393480) (lf 14362632278) (lf 891813885987192864) (lf 10035172900632860393480)) (node (lf 93091568025198314593337380) (lf 11678318638) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852433477) (lf 698134917183275016) (lf 7852433477) (lf 7852433477)) (node (lf 7986913385) (lf 1130537662458789992) (lf 7986913385) (lf 7986913385))) (node (node (lf 31337759301641) (lf 864791194952532022) (lf 891820483057057840) (lf 31337759301641)) (node (lf 101717107875993) (lf 123158993305676) (lf 101717107875993) (lf 101717107875993)) (node (lf 1826971) (lf 1130485979371716622) (lf 1826971) (lf 1826971)) (node (lf 3490065) (lf 891787497708060680) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3424599) (lf 8707754992490189996044) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 1008901980485435408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441922744) (lf 963880282695057480) (lf 140750441922744) (lf 140750441922744)) (node (lf 9003074085041038983332) (lf 138004682096672) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739467) (lf 107215269134352) (lf 140747420860436) (lf 1006739467)) (node (lf 61026184060943) (lf 7527046284777389129752) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302231115) (lf 8265006135112823734324) (lf 5302231115) (lf 5302231115)) (node (lf 17248936173) (lf 138005219033136) (lf 17248936173) (lf 17248936173))) (node (node (lf 117108257235091) (lf 878307491057238046) (lf 1071984262045827104) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 112161729380396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986667591) (lf 828747552714588168) (lf 7986667591) (lf 7986667591)) (node (lf 1711436585663037500) (lf 1130538762373087342) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 828746454143238280) (lf 1008923977362178134) (lf 140753461166128) (lf 828746454143238280)) (node (lf 417835) (lf 92369580572702) (lf 417835) (lf 417835)) (node (lf 16980386013) (lf 1071941932995690510) (lf 16980386013) (lf 16980386013)) (node (lf 3326245) (lf 8707908112678497615880) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3342691) (lf 828740400520101902) (lf 13221601413)) (node (lf 128104447402149) (lf 918844280247222288) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115943859833552900) (lf 7379508371979579588652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 891802896575283236) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 963877532842246168) (lf 1107967979624333334) (lf 918828891447050372)) (node (lf 1071961176664260774) (lf 7896026202248525037592) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 9298059833138968330294) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880243) (lf 140754334187576) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650327047) (lf 138549740724348) (lf 1062939679261065252) (lf 30238650327047)) (node (lf 93696104703966975552176150) (lf 105565196386356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108003719927611542) (lf 140747891343368) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 210014103650366) (lf 9076428662987640897544) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 86441664369572064459407374) (lf 1376272) (lf 8560181070686570725444) (lf 86441664369572064459407374)) (node (lf 2056347) (lf 8264952079822667284510) (lf 2056347) (lf 2056347)) (node (lf 14967038111) (lf 1130504671472320532) (lf 14967038111) (lf 14967038111)) (node (lf 3211569) (lf 8781289767206029213708) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 1062927584633159694) (lf 9597689991)) (node (lf 11745468587) (lf 105563317338136) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821735768159698950) (lf 1135001672419491884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 1130504672680280102) (lf 16040943819) (lf 16040943819))) (node (node (lf 86871016292486) (lf 12214362166) (lf 140748494503968) (lf 86871016292486)) (node (lf 92487031301390908245950482) (lf 8265105198911463276568) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12322920488879339913230) (lf 9298113881832055013440) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1103514964915290292) (lf 1130531063107223622) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985488019) (lf 1008913530458210348) (lf 140748628820006) (lf 100615985488019)) (node (lf 35737953558581) (lf 109964048269376) (lf 35737953558581) (lf 35737953558581)) (node (lf 794649) (lf 1130511268005314572) (lf 794649) (lf 794649)) (node (lf 3514795) (lf 8707529810309797806088) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293657) (lf 810734797835190288) (lf 1153056757825585222) (lf 53330676293657)) (node (lf 4362592311) (lf 783720904437121068) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 1130494776001740822) (lf 1876131) (lf 1876131)) (node (lf 3522875) (lf 1098955282677235724) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1107962482066325516) (lf 1597573)) (node (lf 125906229502117) (lf 900814488306286608) (lf 125906229502117) (lf 125906229502117)) (node (lf 96716463925156082222497824) (lf 1008905283852566580) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852564517) (lf 10402267168) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261111943) (lf 89620398407696) (lf 891794094777696276) (lf 110512261111943)) (node (lf 130303739125925) (lf 783718704340123672) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490512069) (lf 9298059828740921819182) (lf 13490512069) (lf 13490512069)) (node (lf 139104127590573) (lf 138001863180336) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 15033172035) (lf 1098979471933243424) (lf 10134659219)) (node (lf 101716973740181) (lf 13423149128) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470319301) (lf 698139315229851656) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986815033) (lf 1071986464089030764) (lf 7986815033) (lf 7986815033))) (node (node (lf 2214797333) (lf 1008906383028650038) (lf 140750642249776) (lf 2214797333)) (node (lf 106115288604825) (lf 15033172046) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056395) (lf 747682759824424974) (lf 2056395) (lf 2056395)) (node (lf 3277079) (lf 7231952413996934955016) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1153049057351761932) (lf 1409392645)) (node (lf 100616656707719) (lf 954862082686615568) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 1135023665605214292) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 135250333057056) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 10201096216) (lf 9076626827968315326484) (lf 11476787339)) (node (lf 61026049777679) (lf 6715398552731947221016) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 9298077846437966217268) (lf 15772246155) (lf 15772246155)) (node (lf 2105583) (lf 891813891691561016) (lf 2105583) (lf 2105583))) (node (node (lf 117110136283269) (lf 1008913529518686238) (lf 1108015258624950304) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 123156845821996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 891797947497889800) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304224719085) (lf 140754334679156) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101165338640520) (lf 774702701744422928) (lf 7305793459875714990136) (lf 101165338640520)) (node (lf 1548459) (lf 7527046288075924013086) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 1130538755930636302) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 9076861008551869251592) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 1062927584633028622) (lf 7231862348606289805445)) (node (lf 101716168319113) (lf 1135019264605519888) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377247941) (lf 7379517379178834346028) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 1062939682415673380) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 10603749406) (lf 1107967979624464406) (lf 1171471)) (node (lf 8781505959233624260750) (lf 864774696573861912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906480269) (lf 1008906378532208694) (lf 15906480269) (lf 15906480269)) (node (lf 8389566517) (lf 1130531062973005892) (lf 8389566517) (lf 8389566517))) (node (node (lf 84023517546404981246148614) (lf 878297596391964716) (lf 140748494602276) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 116560312827956) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167513) (lf 698140415009931276) (lf 5839167513) (lf 5839167513)) (node (lf 141304224555201) (lf 639585917098639368) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 999886538786652302) (lf 12214255632) (lf 8707908145663846449220) (lf 999886538786652302)) (node (lf 4362575917) (lf 864777995108745246) (lf 4362575917) (lf 4362575917)) (node (lf 17248821471) (lf 1130512368053829652) (lf 17248821471) (lf 17248821471)) (node (lf 3375413) (lf 6051198665889813790732) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134610055) (lf 3219847) (lf 7305739393590442262542) (lf 10134610055)) (node (lf 15772016811) (lf 116558433779736) (lf 15772016811) (lf 15772016811)) (node (lf 963880284776317062) (lf 9298167914032467279916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792233005) (lf 1130512369261789222) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206178758790) (lf 13423108168) (lf 1107976775717404704) (lf 783713206178758790)) (node (lf 12282388627) (lf 95668115193886) (lf 12282388627) (lf 12282388627)) (node (lf 1843401) (lf 8265096218100487585864) (lf 1843401) (lf 1843401)) (node (lf 974935) (lf 1130534361642156102) (lf 974935) (lf 974935))) (node (node (lf 118208171532423) (lf 864786796906020910) (lf 8560181054193896308774) (lf 118208171532423)) (node (lf 4362543159) (lf 117660629778496) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 1130531059214909452) (lf 761931) (lf 761931)) (node (lf 3227913) (lf 882780298318970888) (lf 3227913) (lf 3227913))) (node (node (lf 1351843) (lf 954849988058529808) (lf 1153056760107286632) (lf 1351843)) (node (lf 4228309039) (lf 900814494748966956) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 882790749182656534) (lf 1892515) (lf 1892515)) (node (lf 3440961) (lf 6789140486433576091660) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3440973) (lf 9002839847275296391180) (lf 1597575)) (node (lf 8412490009117514285188) (lf 810743593928343568) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238511067168) (lf 100066833055798) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15638241477) (lf 107762541953056) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261243017) (lf 1597456) (lf 738671705970737172) (lf 110512261243017)) (node (lf 1062952877763674276) (lf 954855490180513816) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13490512009) (lf 8265105211006091182126) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 138004279394352) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 16913031292) (lf 1044942872669356064) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 14362673238) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470204565) (lf 85221278220296) (lf 134704470204565) (lf 134704470204565)) (node (lf 958521) (lf 1108015258624950299) (lf 958521) (lf 958521))) (node (node (lf 31338296188937) (lf 954870336271843392) (lf 140750776483888) (lf 31338296188937)) (node (lf 833265998702641304) (lf 138552693194836) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510321749) (lf 1130504671069667342) (lf 6510321749) (lf 6510321749)) (node (lf 3473695) (lf 8560172030501967134728) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 1153055654421626892) (lf 4630683653)) (node (lf 127005875364007) (lf 954863182198259728) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 6715398563727063498796) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 747687708499165220) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 810737553325326360) (lf 9002902902068126203924) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 9297942723055982067736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 42336231399437) (lf 9298167918430513791028) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105577) (lf 1062950677531951160) (lf 2105577) (lf 2105577))) (node (node (lf 7822230218758660702340) (lf 98967322124340) (lf 1108019656671526944) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 105564793733166) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 1062934733338279944) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131228) (lf 5534653800828964536328) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302683) (lf 864774695634010128) (lf 8560181064089500958776) (lf 1302683)) (node (lf 1564843) (lf 7084333437505344225310) (lf 1564843) (lf 1564843)) (node (lf 6376054863) (lf 85222083526676) (lf 6376054863) (lf 6376054863)) (node (lf 3391789) (lf 639588115048153100) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 140747018076174) (lf 2617319431)) (node (lf 828755251310133384) (lf 1135023662652096528) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8412634141899923931268) (lf 7822284272944942678060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 1098968479434702884) (lf 15638257865) (lf 15638257865))) (node (node (lf 43433863667727) (lf 11544059948) (lf 8560181045397803286550) (lf 43433863667727)) (node (lf 35737416605713) (lf 8265042148516679974936) (lf 35737416605713) (lf 35737416605713)) (node (lf 61028197556295) (lf 7822320312737077985344) (lf 61028197556295) (lf 61028197556295)) (node (lf 134706483601589) (lf 1130534361507938372) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615582834835) (lf 864785697394393132) (lf 1153029267752779812) (lf 100615582834835)) (node (lf 135801968320663) (lf 105565330604086) (lf 135801968320663) (lf 135801968320663)) (node (lf 712777) (lf 1130493675819008012) (lf 712777) (lf 712777)) (node (lf 3187075) (lf 8559928836122088685576) (lf 3187075) (lf 3187075))) (node (node (lf 18144022437905) (lf 638992) (lf 1153051260133146692) (lf 18144022437905)) (node (lf 8389107757) (lf 8265060166213724373022) (lf 8389107757) (lf 8389107757)) (node (lf 876645) (lf 1130533258775068692) (lf 876645) (lf 876645)) (node (lf 3408183) (lf 738667307118886924) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3441021) (lf 8560172033800502018062) (lf 13355901063)) (node (lf 26941055131661) (lf 756691609017630744) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 7084369475098456277038) (lf 1646665) (lf 1646665)) (node (lf 13429788191944442740780) (lf 1130533259983028262) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 18143082831881) (lf 13691543628) (lf 108856349163552) (lf 18143082831881)) (node (lf 1482805) (lf 109961766567966) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 8265105227498765598796) (lf 14430150867) (lf 14430150867)) (node (lf 135805995245751) (lf 1130538759688732742) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026202252887867526) (lf 107214061289518) (lf 9076897053841562697766) (lf 7896026202252887867526)) (node (lf 3825639449) (lf 13422411848) (lf 3825639449) (lf 3825639449)) (node (lf 12765570287955020955674) (lf 1130534357749841932) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3178765) (lf 1098953083653980168) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 94569274638352) (lf 9076897093423981297774) (lf 1351717)) (node (lf 516143) (lf 819750800967778350) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 1044920335768289302) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 9002749775282748817420) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p38614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0643687c099df1b5c36c8ceea6ff18b4111537d86be0d6413045198a32166a9bdc0b501954de636386eaa6ef1b1c31486ea83b70ee41d985cd03b54dd638d90108493102c2068248a6e710241b05371822e05f2842c7210e3e42129b7c56714ed4db60608b8e90b31fc442c50358e421c7c81a420583e600e41468204a6d702d40785369816a03b29b3c0b5019d4d9608b80b500554d8e392875a8e171b1c37747078e0e17cc385524d837e49342cd536183f24d7e32a8248a6bb101494f535b81e209c405a82a4a6b30efc14f5353a5ca4d4a3ffc3b7077e10b23f7c89307621ffc3f75357869a4d5644687e190e61f829a9ca7b26a3077c5844a89a6a24d4c0f881e715114d4e9a88a9303ca2b629a8c1df03da07ac5ed534f853e0a9c13880cca69b1c14381835f0a954d2e1ac854a8e8b1d140f881ed14dd4d269a481eb03ca298a9a4ca6f03be2bf29a3c0b501994d160e180cca68702d407752dd862e04e28d2d2dd23494d060fd827100554c76030931ca67f48441cb8138a67b0d04116533b8556288a99cc405084d4cde00e8602a66b190c235c43508d54cce38d872123954cc621a806d08d94cbe17883d0a65b0ee41e5829ca65707e43288602a65308b4993d22f0ee5297e128865100e6091251dc257053928de52f8a3b0daa28da52fc6d70db2297a992c08b0f4f1e9c991c8770ee91f4643787d0a6431974115931fa45e21423e6c8750f994c7621a846b2637022c406c80d10ea1dca98cc01b004203ba98bc26f05994c5676483051bc94c4e0248460a623180c39386cd0b3521c61f884188ed71dac438444b8866112a987c87510194c360f98204a6172dbc57f81e114e14c2603880a2a60f26d41c08a04a60b071c4f45303a606346c0c28d16a60706540c58dbca6030f7439746c98e4e1b2297fc7830f511b26364859aa5fb0c14306803d040d4bee13780b701d94be63728742a5ef045c09d52f5895e168426240d582ce173c0ee40d181a2004406a52f383ce044291ac40b24694bc60de83f9028e072a977c1bd07fa037c0e652d187e24b42976c6e10db6180a975c3df0cee1cca974c5d5083a4b9e42288470ff507660df81d8a5cb07b40f38a628e8b29ec0f58b78886316d43a241438e4a1d0c3a286c70c46180a09ec13d0026050a217c1f7008e18ac1928257044102ae21883b3085d02a6055800f01514b8e029845c8ec7141c014801b0a9a152c32984788ec300343b187608cdf19bc25c447d80fe11f2970c5d50e9e4b7e909883e88fb10f42a3865308f94b662a392d8a34b461438c91a4a5bb1c8438a918aa5b7187c22d50ff83f20d541298246a18f01840828107218e43fa965c60d0409431e083810500ba431c083810500be016421e90f10cae4b2a28dc4ff0281145e28b851b0b354b661af92b8a5af194c96ac6c706b21c22969c2f907a14b461ec841ca59f045c0bf47e590d21f92966c497255d4b2e95b847d2202151c38a9108a59310ec0fb805500554b1e27f859aa58b126495a52c384de0a723c8c8770f21218e43a8862a58336c46d7859aa57f4aec42952bd8c5a015422f4809907a202295dc8770f4d4ae63638708a56f127495ac649255d4ace08c83d0a563045c3d7c051065604fa3b4c7690f5d02f60e180bc88ef10f423b52af887a11e2956c64f2553195c16752a3887a4aa23d1c20d00551dc63d185d50ee221223ccd2a30f314aae34f82d2a45713ac3b6879e905748ac41552a98cae11e2953c1f904914a9608b817aa547222441f52a1825e04cc015529f84de0b4a94ec5b10a454a6e21e847ca5334a242ea5297887a195c23e529583f2195c1244805900a1e0e4378782a5270f942164825911220923c9c8690f25217e437885ea5231b1c374528f8e4a1d12946c87710054a2e32b82468edb1db441547bf90fa1efa944c87b108120be3b5882ea50f202441e87aca50b0f8c9315283900621dc419528182ce06da93fc80310ee214a93ec1bf038603ba443c6d707ba1cc23ebc88711121f5a93dc26f059d1a661378699041e0a7a93cc5e70e0949de38d871f222149d688b8721226149ce3268704a4e3484c43c526f87c6109a936c3e324d70e5c21352698726483a933c36b078a0b5a932c1fb03fa0f42930d2610835498e13782a2a4c348243a7525f8e4a0fac34d8746a4bb01bc052801101dd496e03b80eea4b348fc20d52578eda1e340885255a47e10623c7c7fb02221dbe3b7878ea4a70e7487d525184160f9c14e524f81d6076a926c11d03b1492e3fa87d990fa1f62924c43f0882166a923c0c9042a0a92922c2f12481490e1ec8b86a48309bc1f383d0a47f21ec3fa523d94e207ac4ed523b85da0d3291cc38f036d48de09a81b8a46b06fc0b281d8a46718a423052318f4a48be43a87b0a45b1d34904841e81eb036482640f381e6006407a484b912610643fec7710ff91f2e3b887ca8ebf1d7c42585e4a45721b44475229871e024c0b481b6a44f1d3c912c2bd2447223c3e3c86d0f8d48862e4874e8f8b22243e2521f822e00aa90ec1bf03b5486e27f852490f721f443d52198fe6485e4448798a42b22443d0c8470f41484e4448886a4230e44907c3e1084d48361f3829ea4171074904c88711121fca210c5b90ba9107e21083a5083d481e0de85bd07e6072a902c09f0371480e33883cb0b35) (ReplayFast.packedGroup 6 0x211e21a9396908b01b49f7483d82324b7241dc1f3259520e60f69350906f1c9497c41c9837a07220e6c1bd0399080e0f98202841307cc104420183e60802103c1f3040d111e2198446889310cc224444f8866113a0e7c1bd039d072e0de81ca844f07d4113446d886a11b2115c1f5045508a60fa8228906b1034927446f886a11ba411c48d28551fa642387e89043211c42247f1908e208a3bdc7f10ef5205641e8814816721b4059481d90da20823c6c86d0f19206643988188fb721cc3ed47d590fa1f523b3c87d0ecd1fb643e881c8fd722243f547dd91121f72177c87705dd1e0643b87808ebb21d43ae457f907215fa3f5c8350afd1fa641d857e8fab20dc2bf43b18fda0ec23bec7eb07611d9e3f483b085df1f5417740b38efa02ca006c76700191d963b2800c8ebb1d7400653f180ce4fc29dbc06d276d0da621e8368a79712249e54337887a0cda124c1f904914dfe0fb937e840b184c102533580da4cd206ac1bf01a919be21f866e88631c9421852ef8b8e4bba971c43b25c550de202926ea5b710ec96d411f8382047a368c7270da109160fc8244848707e412144b9887e12e2903c1e9240d088e0fb8222844307dc110421d83ee087210fc1f7043d09060fc824088bb10ec22e44638876118a338c7290ce11d0e39287428e831c943a0473f8e4a1cfa23dc43d08f50bf60fe82fc843707dc10d41d7837e075a0eec1bf03b907560df81d48e8f1c943a3445f8876117a22dc43b08b521963298864a1ff01f487f529581024a5295ec43b2579497e2da925ea86b134c22f5433878a0efc1b15431873e0f841d0542f89fe15229d4c15d00554b5e2a392d6854f045c9d442a185420edc1535385824206ca434c49b255d0b162bf83b1058a20ea0abc06903ea055c4349384a73312349cc542d8ca64aba982c103260950ae01f9398a85301d4a13c64f255d491603a92a2864318941904a5f88124912162c8470fd9091e128807303f2297c32882c5058e091aa12c2ff027d508e039825127811eee3f887baa843160c2a4541f867214b40bf4247848e0d4c1e8541d8c0217dc381541b8c9a4e8c93954198c9a1c0a990c1f5055a4c8298fd31f0cb94b862dd92e0a82f004407853c183f24f02a05c2ff02514e66219860b27311b2621a940a8a1319541ab92b8823b1b242cd811d0a11147604092968237046c2cd45198a3a1462a0ac1f5056e08aa226c433089908b60fa822ca7a307d431b93d0a8270fa41e8541186b21c1a9d8c1f527e20adc9d8540f81f2022a9afc07d03f20d7c9af53bd8c464ef2945c1f925155036018819b0119502e298846ca74307d49d0528b86aa4a2aa04c6372769501e03d929aa80b182c319865ca807041c045533d8d8e18a499e53c18caa4f02a00c6550e054ffe2e7855290b31dec42c865ca7fb21643bd4157822a06240ab53cfa64e021a427c545279d17963dd85e50fe2213a437c64910d711fc9574865887a01fc2a3847a909b1a942f2886510ee2132433c5b10a491e263248479887a01d423c422f8556190c0fa843509ce4ff4433886b10de1fc440887b50f1211bc117815101cd4ff627393fb8cd21a9242ec87710b91e1643a8784a7f321bc43353f785161844261867aa7eb1ec41725383869214ec9c193b68f9b07d43e647e791121f9c1d853f3822a0624288803f02514ed60fa93b4a7c314c49f053f18c76139c23553e1886a190c9f093ef867e4eda9f6c04501454fae3638704a7d312ec9a353e7887a19242508478a7cb07e4945452b834e029a293c5270b0614aa31fc06d0c7d1e1e3c38810a7c7191c95c478790de1e1c0704461887611829f0d3a708d94f7e071938b10211f3611582e70f631f343d853dd88060d841da8426a787192c12a84a727854f6e400879590ea1e529e8c33f04590c8621d804f27a10c5e190831707a118fe31f93a7012307d4048467b8cd219ea9ecc32702794f5e2fa85f700554f5615480f0a7a710d41a49397276e4e9e9d38814a7a3136c22f53cf8a7e166a9e6c16d036d4f2e030863ea7930d6c1ae83d0a78f07e412353c58c9212649e1c61f0ccd4cf628f83270ddd0246320933c811f023c0008090a7830d5c12353bf886600d422652cf83524b3a9dec6c70e6e1ba2991c27707a1200e9918802a77700d498953b98d8e1c0a9dbc1f50c8608b287fc64b21fd4ca60fa818f067e4ca404753b5855608aa9d9c2a901ed4ec640a93a704554ebe02592f68c7f10d431f852f08d94eb62968706a7574a3440753a9864e04fa9d3c83d0f714e96326870d274717e435553a1855a08aa989c4330c2a143c2264551887a126c989454f8a9e16242a8539f81024a8a9cec4ff0a994e6e36386290c054e66288844ca46710ec919538f86924e3a409c43508da05543cb8812a72f18fc29d846c8ef320f43bc43698ca601d423d436786ce0ef41b4539580864d9a9c9c063038e05529c8c61d0ccd4bf60f992fca71f07d49c2538d83ea0aac11580e10f6a4e2e4378786a713004c007817aa70f07d4115932701194e1631b8069045911d621e8474a707055c434c7b70f2f21a43cb433780f611e2199c337076a0cca945c0812515314e0b385cf0a9931366298cb107be3132629c3d907aa0f5c6295381834a066c84946f1822e04e2376c6f10bd61bb2440c5a901824bac33b82911102)) (q (ReplayFast.packedGroup 6 0x1204094d1dd0c3e21f2092c643090e4e5c23640e7a1c214c48438063235611fc25491f10c6a11b440b87bb01ce4ed48bd40e7a1c2421c25491f100e60384a29938681c30944a4340ad801a40ec02190e100de02b405280a108fe060c070917b00d2127c8f385310c8611b440b87bb108a47240d690c5022a204c0e29369055208aa070c06f001a40ec02180ad014a054c03780ad271a47e4006903b0086029423f90e11e463c8403585310c7611b44078815251a215c07091f1094e271c8ee91670c3201049f4844a81c301bc9f794a323b902b6006903b21c202b4070917b04a20954a4940e188fe054c03480b500de14c4321846d102e1eec9ea40ada1c2003481d812522ce01bc02191ab0146060c05691c904a209741cb81ad22f647c489b90c500d218dc306811501c2479c2a784870a62294467081e51025038607092dd293103860c991dd10fa179c19b40ad8e4247c435f91fc801b43840069087015a0384073812584ae096ca4940e781ce038403780bf2356459c1508039050a285c0c991dd0092028c0c18129239209740d691f1218a20ec2b481150f561e4c09241298306012409494430e3e47ea094c36d22ce431408a83051426080419987ab0c521e4c230850b02511d9630c930d250e1132070c06f017e46ac0528049008e47748b382a1050a064c0708a1683271234240949123e102b60a990e1015a039c23285310a9e282a073c0e1235502b60069087235602b4070c109226d02b604f847f00de43848d580e122f6039c8e4825704ba459c8f88039050a20ec3d280ad02a7127c8f340e786da064c19f83671379038605f87872355003605f90e1235602bc07e80e708fe4e140e2800d02a6038404f876522f61e1e128824d2392459c1508193050a26da3b2d1ab2642190c31b91e7094247c2070c04501c202820a9c063235601d403991e722f614c432182ab0f0e11b2070c0d7235602540d6913728a607548e4841522f61034203933a801b07148d580fd015e43848628115031200dc006809f28a100360318895113200343b287972716054c0aa80e1067214c415482ab23ce4a548bd5451a35603f406b809528a607548bd840d0556274a9c2d38521c14e1e8d59305a60a44da9c2d1ab01fa44dc4fac1c71399271e325862111634f1c122822114be087a10dc62d0441039e8d580fd017e438410d80e71162153c03a80a3008e01148b382a1218a0a140c489b6916343842ac85710abe271a2acca51138205244fa40e78ab2039c52885631381039e05490e12882479c24380e723e2229612e91c88ab343842a785cf00ea153405184ff009201148ee90c50a2206244e2421ba35603f406b80bf21c222948628045035a44dc8e48415038e15644fa89f304360a261f1842704ff0efc151421ba35603f48709137038e10544f9938522ce035c78f88b1051209fc9c3926904364dfc12d91dd091a47c29c3c3ed080a100c4f689f1055e0cf43f7874a8ab307540eb9445080e173c5228a4d0ab2292a9c2c0fd01ae02fc0ff8285054222c650a945113d522960c191ab01fa02bc8708063017e045401b93851162459c15081f3050a229406187830ec922c6870811504ae011c21780a523f601d428991e70a9e049421a853111624e1aa51c049094a0292a50c62d043d527e0e39136a93b01c40d580a0a93721f481d5499a84e47e2a4bd2bb06e6081aa4ad2bb040d524ea4391f0a7cf01d49f35489a9124312a48d2b723cd523e02484a70149523639091f0a9170db41b3833f1841522639081ad2391521e39091c8a84b010422682070a165092a42c71b23f50c0e3ba8773257648bc103930d045608b41ed830304da0fdc3b387df0699518602f940c8ebb48bca4193b700425182056c64300da07d421a922f261e520c9db846d015a05343ae54838c8601b4a40d22f27ab4f54115547f859251f632892a6a71b0b249c646c980d61b22a3dc38d084d1cf6363873d0dd551c62018428a7bf019c9f882af27bd039e298947081cb09dc301400781ce001c0725479823e00aaa3bc51f08c551ce0319472900b1844057803b05160314402844aa8eb148409f5473838e039a9c9c115272551c60c989c6a8df297c1d053d180d24f42a36c3270a4151ae202842aa8d3193c94d54678b56148aa32c56f0ab6271a567c193068614cc56754638cd621caa30c33902fd50663639418a8bf052c236545d8a664552a2dc60b25b951661d9836aa8af012430f845ea8ab191c333545383aa102c2068240a8a3101c0ea544f807e4c4a99ac33f266951362889438a897326c0a88c82a893095403980a4a88f191c9dc53aba75611b2a22c5cd03ad510e28f9232a88301d423b543f80ea4e0aa1ec4b5017950ee7278e510b35499e2049266a8734fbc305803f10a64a3422654358c6a11aaa04c065281150ae31b822aa7df182c32e5335a66a4f869d393b6a7a7189422f53b18eb202aa9cdc5cd24394e5e40b87bb04554e363288244a70f1e4c006447b8cae11ea9c1c64908f50476924811ca69b19549a6535180de4aba117c065045d204e0358812a64301949c652f980be4e1a96ec63726414b2e303865ca4ef18ec9d8527580da4e0a927c06d27c122061ef8880a4071ca49014889a4ee49d243ec43b286921de02d940890eb017c9da487388764e6a436c06d27a5) (q (ReplayFast.packedGroup 6 0x43140ca808d0eea4a34a42948fa3ba521e2699346a88744dc9d080b5288552163058784a88700347db806123f2001c8f8863303421b2404690e10ee61de403b811710ae520c8bd81f9005610ec9f791dca74300347db8061102e1dec791808b2677042c8d54f23800e47c40068fb7006600d4018916723ba431431684d308c6147ca424007801a3edc8d580070827042c89b433d8c3e128c43e4007801a3edc19e91e7091247e419e91e70c7600347db80612356104c8ee861f000e45ec156822b0f72128c3bc887d011600bc81d40078826477419e91e7001a3edc03080071e463c8403c933b272f0154177533b8c3e128c43e903b235600347db91670066022c3ba92bb05420a14990820117ee185c12991fb23920c1486289c780a6510a43ec04f10f9104e8fc833d23ce18ec0068fb700c2001c8d58f1f006a4c7404584df09c61dd43b98777251a4aec917930f0fa204a4236917b0826459c30c93210f0b113422585a509f61786263881d0afd104e20986c921c1104e3258079049e091415490ff239244dc20a82e6867b507c00342ef849e271a094c63d2741001e8d591f9001a3edc84382af0202001c8e48129245e1e14005917b21fe438499d84e723ce020495b4129800e4724177800d1f6e46ac080805b0ee61dfc0458087025240ec057833d00c6431219ec129207611fc0068fb7067a123c8ee433d85de187c029829308be459c25d8285018904a623f8063218a012c094800d091e3eda177c00d1f6e00b4019803122ce4314149c2590c4202c61918220800f00347db91ab020247e4a43903b000e00b4019803522ce477431081a501621dcc047847f10f902c60068fb7245e4c3c00580b122f6479c071c0812589001ea43903b001a3edc8d5810123f2016ca4d8773261e02c400391e681634e5c9f8400b8c7a21d2004c307291d001e8d591f91e3e0abc0068fb70202521c02d949b0eea1dcc3bb87d129321e1400380e30016002405892bb05ca0b9c1eb8415082617243a6888b11221efc3b387a105260c040e58207067a17841775499893a5262a43c00d1f6e46ac08091f9055e016c01780af29361dcc3c280e309ce521ca4c549b801a3edc0d28086a93300347db91ab0202016c8fc84e72932479c87092b5031e0204043917b0ee618f49178874a933139c8f3949380fe4ad2a48c6190895507e324941ea8a718f401780f928a5523e30b8206a91b12cc338548985e20d92a43c49d23cd52062888764a8e7068489b5397801a3edc9cb8485009e47729c8c64909324e42a29c2b728a3022c993822aa893041489b541f893a0cdaa0bc07d138d4fa632b8244a7ab03fc89b5397801a3edc23f848502514e4e02d93f1101a02229c5d41701454e1e092844aa70b01bc05a9482a67751cc89b532180720a149865305807e0c141035287a9021e92922c069067e08b2670c62b04413096178840906c928ce29088a58b02153244cc3e724c521a609a921a9027058408f47ab882a30923cbc40524211da695d80e0854f195c43442478f521e0c06141938082186444a830510161da410340ad834e4bda031c197226d00368d5806323ce02b48b3800d005a0124022804323ba431481d848102a714441428764801b003403191e7015a054c8f891672356064c23f848123ba187c89b887d20760a84142810913a1064e006806323ce02b40a991f122ce01c48d581930c0a186430b91dd23f6129c12394430146118486281830a1600f415382010f561e4c09542a7850a526a0c9c15323e2459c03888130f2e0a9c8ee81170082431444a880b0ed2081c0c98305114a0282409c15323e2459c8d582ff1026069c862803d040e1e943d6922f101247f444a91dd27861acc8bd91f900da190c9d048958a221132409c0710f0f12a405142a780e21e1c3d9880f0f2e477402082a710161da41038193014209548bd806d0c864edca0f846c8327069c0d581928f2f46ac253861f048e28cc89b810929351e1e038928d25760a9c8ee84a7048e028c10381a7007a4312153c041089a142c28890c5034e04fa123c071094e523c051825d034e064e8e483052189054e8b3819302a6521a0c9d1ab005a0124022804323ba431481d81598a220a1407341538356121c31a807101461c6c8fd8153094a47720a9c1530a16144415390c482a70104306844d024b4a34070c8530cb902b60068047015a47c439091c904ae5272056c047001a01c412d84a90149018e00680712356018c0168049008e011402191dd22ce431481d8511050a038414280ad01cf12343b240e188fe1d92056d2b523e1018e006849f00e2028c0d591c9291a01c495a400da3564384006903b008602b4843806301c2479c03a80e723e21284a249383014602948bd852d0306097415591c9067e089c3db8797293e0562073c0ad01ce18dc8bd863323f2521c84390e123563c8c7908251048e0ecc0ea930481cf03848f380e70a5a127ca2040e781c2479c03a90e1015a421c031800d2076010c8d580e722f60aac11587b30f6e4a343cb849f0146060c09291dd032606b4a219332824b208ca4440e781c2479c24f80e1248a479a070d0e1015a421c006903b0086039c092917b00e6512405280e123e104962988063008646ac1558643024a47c40a988170f764ed20c9d137272643120a9c53108da) (ReplayFast.packedGroup 6 0x2d8443c92130e9a1bcc37b9530aa7710149355539808a0292a9bc3e50eae5292a9ac3e5251d54ce1f287570859549e2e484010dfa549a215c3e1072610aaa98cb8302da0d92910c401244154be1ef8b868f97189c10f42bd857a1f2c276552d880a49a2a95c3270dd51fbe37c82ed0fde1d32a94c35500fa4a92a6cd4d915fd549e0a895258ea248540e752ab81ae4aaaa91d52305795366a6c8a70aa471e843e455218b5652d2a8fc231059d547617683fb0dae0dcc37c830f0e460d2c0ff865b044a0982a8dc755015552de2dd94b6a5d716a497544c7895e131aa8cc23d26e5545e34786850c0554561fa94f38b8253caa89c6f72a230fd43a647e38fc62bfaa3dc40328f5543e201842caa1b0e2c213550ba42654262dd94b8aa0f1004a7954f587d653d292ad2550e61541643c92132a071724a5c5501a47e1ccaa7fc22506951f6e1ee87daa9fb0fe42e181510df6073c1a687e10f39146e007801b0b96152c28d81b0a9eb16bca7a54fb8c52117a3f1c7e329f32dbc0f289daa9ef140c08f54f58ea648eaa79c6f70e9953c643c888690ff0a7431382208fb70c443ed887f0e6153be1cb8093036d53b610594e70e6e0a7aa73c20b065d53961f194c0a9c713fc2a547e38fc65394a7180aaa9cb1d54a7287e329ce0e341c98b6129d22e1aa73cb8729ce0f8c213840316c253a62e494b9111621ec5c285a3110e2d42664c6a31991539e1f18427077a539ca7454eb826a1b4c19854e9970204d4196820b162d539e2b38b84a9cb1f8c9d894e3872e2c5aa70c6f70df2332aa6fc4af09d9536e09a8330a9af01e4015530b812609a23f1c7e314e148ee349928e8fc7060c0f194d726162e143ac842d2982100c9d885c908022d045b0814724761f8c3d094daa4770db458b839116a21be491d54b184ae52c2a6ec5a7110d536e0e780df16fd53660ef89daa9af0f8c98554d58b9a48d2a69c4010e9a534690a81cca99f194c23a54cd8b8a12bc415474f8d461d3aa65c88b299321ec443482b8e9e20ac27654c78b4e1b5439854c5a4e21cc2a61c7e911215306202842ca97f101416954bd8dfa1d32a5dc5c529730feca5bc6f90e9952d62e585daa9670e5c05547cb8f9620b2a58c047014d52be3298478a95b1bcc3a647f18fe2220a907c403070a483aa55c1450de60d92a54c2310599529e03f8476a94b100c1c6842aa5e7030406c82db039a4bcca1fc78d0f3d4dc602f84890c860234406c80d08d94c1630c93208efb069c9b84761938626e406f89b2896318841a3c047043d0a0e250943e84fb016c0808086829b066498287a7011d02ce0f984350eea1dcc95d922f261e4c349db846b08da0a0c13e8347068a05343be8761096202ca90fc077243d527e321822aa8271bbc37482f12825526e99081072649523e3bc808ea8e7125ca07544980f251faa12c033020e4c9489b450d811a431c04742c58c8600cc02f931d01161dd43b9928d257648bc987844b089a4c3410393b7045611b425784fb0a1a0f6c17683f704da16fc162540f80f6509a9c6c031281a200c9cc47bd8c12197215ac07927190ac630680330c6e016c3ba8773257648bc41d820710ee50ac11682ed07b60ac415a87e70f7a0a429eac031091e225299dc04d043d4a5e18282009e3f18b478f51fd8f4e081a149c051052547ee30c9424a3f3173c90e51f1801e08828f3c6cb05f947760258140a39318b402a88b0a357091452f93c6a2f70144315832b0441459e027845ca26f183499050e18c5a0154231503b880649a2003c0070d6e47f2209c635091600cc031c60d0f29003601a808c800f47e400391f100c640ec209800d22ce46ac862c60d0c661da49904fb7805e016ca074155822e0c8c09f400d82aa1dcc91791f9001a3edc862917b00be04a48d550c582aa1de442b841323f2001c8f8863327de19748ee86050c121c8402a91fb23920c94843c24b04413c8e125928a82ab104c031903b001a3edc79190c702aa023a791c413001a3edc031903b005e51240454f1f80aa11823cac8590115104e0068fb7000e124c8f84063800e47c40068fb7092647e400391f10c6600347db806322ce18340aa91ab0cba215c3bc8413011d055600694731f6d018ea47800d1f6e018c843805b02aa4f5404541559e3e479c8fc800723e218cc3bc885727de19748ee86052741018e89b90c5009a07dca478f1f23ce10f400391f1001a3edc05a807b0056044c9a181c500c64a5c0468773245e1e54791852d02e205548705297801a3edc02e805f21c245ec0b89296a26f00347db804d1e3e479c21e81f72936421c03d80b50056045c870805d291e44dc04587730f2a48bc089800723e24d0c0788f23038a0aa429681552856056c0c7917b0672472412593e49e4701ec078929b0552195c7915137801a3edc99d9136a9370134a4791ab001a3edc02d91f9000e47c431982af0202022c3bb87790fa2215c17293ef0cba09ec8ee860926fe0cac8fd5499856e50aaa47cf1f23ce00347db8033006a459c8ee862d2741510e0d2808ea743125c43e4f1fa3f2001c8f886331e3e013c02591dd289a4312791d42b22f53c7e0068fb723f2001c8f886331e3e421c2738f2327aa4c7278fc00d1f6e3c7c01a948e9e3f47e40068fb700c2001c8f88633226e4e8423584e309be11b405f8f1f2886)))) (q (q (ReplayFast.packedGroup 6 0x4fdcab180ed1b41558e15780fd05c9310e02481c3037e392c2618c4318cf0abc0768d9492d3145472d8d7d005a08143d6877912d201240298d431bc216642c785870b2a070c0df8c6704fa4ff607b92c098cf065471649699afa16642c384dd12fa3b7210ec3b907960a8c2cc81c10b0e070c96484dd043a3b744c28d7c92c70a2c597421d8b0e16640e181c12592137425f8051008e0ee41e582a312d2319c6b68d0f1aaa18444b18d61048a18c4325821d1ae9319e14593fd0986310c3518c66a7fb0a2c699810713fd25a6028804703860704964802d12d20a2c4c28d331ba2041c9fe8e712ac30ab431e805f05ca1ec411553fd83860704964824b049e3acc76a81990c66124c96593fd0a192616145897d89862cba4b4c051008e070c0e092c91ada343c6aa861112c635841278d750c6608724b1c2ad0c7a017c11587b3124b4a349ea44bf87720f2c15181c10782070c25f892503ee07fc964897d2aca00ac21e896912c60a2cab18d7d1ada35c46b09561059e0ab46ba825b0cca343c242897a92c710f41e583c11af23c5c76c8ef112c60b3c73e82ad11cd258e31d803b049a093c69f8f05020e1214030956c92af4ff49f74925897e0ee41e582a303820f040e18963130a249416781f90056145447049258a2a070c0df8957124a3c5c15780ed1b5924964ab81c3037e03dc0e081c32ae607e4015843b124955d615780f71aa51456aba85151af126164b184bf07720f2c151859903820f042c381c309ba10ec01581f9059e55acab989572aea26146bc5575850a0a2c72b5573aae60abc1558e80aae716642c785870b2a365cab7c2ad258155ae0e181bf01ed258e25f83b907960a8c2cc81c10782161c0e181bf1d4235947528e4312c60a3426e843b005607e41678e6b12ae0adc07b8d9a897f0ee41e582a30b3207042c381c3037e12fc7508d652aca390c146896309ba10ec01581f90bee248c735893b2ad6081474c87a50c8601b4917822b055203dc4b380df1b35258e721828d0382070c4b184c31d2a10ec01581f90bde117c25284a304c624eaab2cd651d4216640e08587038607dc964802b09ba3a542618902930b35846a98d5d05560a1c4ab497d8382070cab744bf897e0ee41e582a32aca07040e18969050e0a2c6ae81f700560a2c0e181c1050e357496485870b3213746b083cb078249f41668d53130a0aac33b897c930b35841e583b90782161c1668d5305561adc9478984aae34c9c045556f843e07dc2f6802a92d30ee41e582a32add25961f9841a92c707040e1896312ca00aa492c1bf12d2259449280df1b42130c6a9556f8382070c46f88e1005512fe0e081c31af212fc01581f71cae0a141dc83cb0546237aab5d2af0936126413144bf87720f2c15195651cfa35e434f81c3037e10ec21e8ed91de200ec321806d097e395c1428619261a55ac3d244bf9cfa10f4778806d0c8610ec76c803b0bda070c0df821f097e3c1412d8d3f020e121404587732ad748bc9da93b2897f39f421e8ef100da190c21d8ed900760f2c0dd83c10906182cab58809102a1134225846b08da169425f84fb0b7e1f5441384ed01ae0aac16688e6aad701b432181c3037e1ee4a0493b384564ecc6d655658382070c0fc802b087610f42f695651af23b64778803b2ad6395c10f824d049e34fc78281070922018431a956d8c161e52ab5c28511c155962c385990876137421e9563050e184c4b295651ada35c402086b51aea18d424195698ed220eaab2c4c32ac9559e35a8ed4aacb10ec35b8ee8aac717b421e843b2ac60a2c4705563838235b46b88d5d0c22087c125824d049e35a46878d75006a124403086350cba214c42b928d0ef21134046850b0306066409d8d54aac335f46bc860707720f2c1518d6503820f040e18d61059e0ab44ab82871aba07dc964802b1ada10f46b8955f80da120c96e49578382070c4ab8953005514561438d5c843b070c0e092c91ada00b402380511a1e355424894390cba145442b8d810ef218acaae81991ad2092c10e555d838606fc13e80ef1aa520de2d983e9106d472632b8081239154be0f8952e843b0c9410e468d84620e3c13346838d061a34301555b888210f42a555598c4a188c29055578b464964399555583f607e4166555383de26c2aa8c17102ee00aa345c4ff0a451a0634586810c05553e36e86e30c05550e13680dd2a85553620585cf02f20762aa5c5f30bce1bbaaa4c40b02ca0752aa3c5cf02ce075aaa2c5cf02ce0762aa1c2db2a830ffc3519226aa7f102c0ba81d4aa7b1a4426e552f83ce2bf2577c56d0abe2bbaa8ec23105a119b633684b8a9f30f5c16c94f8aa0f18ac11142d5871e08dc12f42d185aa0efc16854f984da0a42a6cc5c32a0d50cea1982ce8fc71f8ca7c8afe992f48243a647e38fc62bfc64b94d8a9d70bb41b980d929f9325e64b8b16a9d3195412154b78b46221a64bcb2d072e325c664951b296e0f845a854b7872e51ec21383bd16a22e14a978b8716c216f42d194b9111621eca63873129d62e02667c26d05b6220264bcc9719931d64a594c97970a53a4a9d83972a3651ec20085bd07b606f466494b70fde222c446826d0fb21f843b5951d192d33266678c810b46221c43c921319924882a98c507023d53a62de82ff072e0ed41d983e5170e168c20094e9110e) (q (ReplayFast.packedGroup 6 0x3a5438593c18a9a4a6a385d3c1049614347218775251a4aec989844d040e3aa428582ff0c461c2aaaec05d09264e64016805500a6390c6e4940d0eea4aec103830b1d521c5475686c727c70d5c38253d79be23a742c7859508ca18d424385310d92152c407928d276634ac0c88a78a76701240228e95104637229ccc60b0c1a3a5402a8e42a72300b402a80531c86372410382ff06161c2c754520389a2117a792c0611c8f06940464c638382070c9eb4bf78be21a724c2c6bb03e512fe1a08c0e88ab1f8c70b41f3897e07cc7508d65130a3a540248d2b17ee11fc244849308a92fde0248d2b00a637240cd80551c8600b4556cdc1040926160f98d651d4212fc2cc85870b2a110c26184dd130a0a3472180511b92148c2888b8a88ab115474e49858b0e166422184dd03e6359475084c307720f2c1518b2e88ab4ad474c41f3897e0ee41e582a303e635e422a8d3f008e14544b480fd13a125f60df886e92d349f46d6486f8fc638aa22ad27d08a91776319944c88ab07cc1dc83cb054612fc22a8ed9005a35e42ee8e5700a221bc78284911bba36b44b1c05b271921be35f8f248f07070c0df864310ea4eca2eec107260a1eb43bc87831e0a17747788061090a022a3c1d3050f5a1de408384911f6e022c8628dad00be3c5cab582c91cf9177698287ad0ef221bc7db941f1b5911566bc802d00aa012402985151cae34fc6ee84550bba1e0a3e9c05d030e021a3c1c19b0a1a09f424484931b5a3bc4a0f8f048bbb35e408387750ee61ddc95d922f261e1f449869137252e177430b8f051d7e3c6c3c18ef12722094c73e82e500be4ed4154956b1b591e0e030848903364f2c5fb846d155a3c841c7852d27c511560248d3f020e015472b80531bba00b422a84530f061dd43b992bb261e4c3410091370c2e0bfc7828f1b09323bc49e586ef0d8e3c823c1c47f048f066c04741f3897e0ee41e582a30b32161c0f982470fa61e0c02484dd12fa26144b484a9093e3b544b18ed092fb161c024859909ba1f4c145897d009225a4a138ed12ace258e3098635090e391a3c1c4bf03e6091c3e98963284e34dc3c184c312d2184c10292bb10a61ad469d8635090e19723c1c24703e612fc1dc83cb05461f4c4b194271a6e0a2c01681c3037e318c4b482050f521e0c90180ef1a25480e05780fd0189318e2cc85870886120426e8c6292c712fc0f982470fa616642c392030886130c26e8962a40711fc4b48d330c26128c24b8d3b1a6e18d4723c7690409258e25f81f3048e0ee41e582a312c61f4a621ce230906389a3e9c02d1a1e012402380451ada14546ae8d55188620ec3d688092731091e0f984bf005a091c7238d710c9e480c6ba86072ac214546ae87d30f5a4abc3bc847f092e55746b6856b0ec9558601681c103864b240288d6d1aaa4e640cd880b0ef65572901c2471c8e4adc6b84e47848e07cc25f802d24fa354c080879518871ad46ba47d38a2a4c346ae424783e612fc01683b907960a8c0838c430fa6091c3ca8805a4fa36a23cac0610c0e122c31a8794848f041c145802d015e391c4028ed500aa394c1238204900b041c24288049c8f181c245863512b721647db47d3805a1f4c083828b1dda391c3ba87b30f9e0b94154895b00a63754ab58da5281209f473a8187033219449538dfb06aa3ada4adc5990b0e13744ad8ed09c8f181c2cc81c10b1e161c2ca81c3251a4aec102943b25923b446f5c4c30922112a3e9c1070b32161c32792af08fe125c26e87d324fa391a3e9c107051637ac15482e51f6e1de43e94e478516256c6d04deb820e016c4028ed51bd60aaca1593271f6d37ae02d8ed51ce2181c122949b1c96092c3908eb29b831eb43bc850c98cf070c0df82c901ed310e35a81f2900b130c402486190c220242254a19a5761f3a4b4c96900aa012469149699a66011c725495b898628620f9c3cb078207cc361d27d05a51a861aa9388843b07040df81830332061c7238deb06aa05ea0f9c4bf07720f2c151821d0a2a25a462181f30d42348c08386c32ac238fa361c21d18861a840f98d23020e0ee41e582a3097e25a428a802d0d86256c9538c6704a6391c6e087770fa20ba420a8e0e9b83041c01685990b1e161c2ca81a504fa021c6ca8061283e50ea633c02d1a46041c4ad82691ca60d546f5805d18ce022c0438491030e392c0298dc098cf18cc30385990b1e161c2ca87770ef21f4442b95630cba365423f848b066e50ea4adc6310cae192c7278e5300c2181c24587948d87070c0df8c6717dd1a860f98c4307720f2c15184bf043a25a428a81c3037e08143d487d12ac61a8407b8d128d4307cc10e81070a2a0ee41e582a313a107ce62183b907960a8c25f821d12d214542c3858f0b321654901802d1aba343c309930d0f4a48bcab281f31ac20f1e02f812883e719a46ae8613005a4c3495d88530f5a1de43d281f3002a005cab68d750c96094c6b483c71ada10cc350875f0d86198c30146a18c7635c4a0f8d53034a09f21e3cd691aba07cc00a801707720f1c029861f1aaa0cb430183050d86256c61e86a10ebd55b631984930cb955961dc83cb0546070c0df957517dd310e1dc83cb054612fc10e89690a2a310cab58d53055e2c92621c5870b3212fc02484dd07720f2c151821d12d214540e181bf188608143d4885f0fa2) (ReplayFast.packedGroup 6 0x2614015843d03e6015c46e815908aa0f2c1dc83c104f60a741268f2d1aba3b4473886b1059e3b74ab582ad1dca3682796c6b1087a3bb473c83cb07820b3c784956b055a36a4772c4e712fd357621e83cb07821ac4167956b2ae625ec2418e751b4a3bd4a0487b12ac531160e181c1130a00ac21e81f300ae35c446e8d6d037e1aec6ba84831dc926160f9845507960f040fc86b1059e55acab988e291bb189402484a52405056646d805708aa23740238159130a357408489ce930b015c46e83b90796011c14e8b0d008a11544c282851aa926160ac83b90796015c46e8047053a01144c28455037e31146b68f3101363cb2798cd6d0b0e165429181970a222a7a796c48d0fc5056602b88dd008a00b44c284551e5a356470f81591b7d3cb60238e0e91bb07040e188dd0055310e6218e1e930b07cc3588984988b0a145864985930a1154796927d130a3c2422a83cb07820b4c6d482af130a3c246ba805708aa0f2c1dc956b27d209146d48eed18c6139c023829d1ca60a146224f2d9e120f2c1e08e79059e0ab45874769a26e18343b44f299aea0a147294efd9dfa35b2756cead1c753c062cc858f0b0e16546b8828528753bf61428e4a9ccf0a147334ef9872a097a774c5990796163c1e085870b2a070c0df82cf27f93b963f18d589b9b06946e64ecd82da06d2704c6b91a9d1b0e0459327025103de02f93cf0251015e02b84551c1226146ba8f091a7600bc08380f70d863b9473c805f02521ecc3dc92bb0ef2022c23f8dc51b523b34631805300a23b549828e529dcb10f408381c1038607e432b802b00a6014476a8e53260a1eb43bc8ecd1b52371423f808f0342389a766c86b1f6d1b0e07b8057130a34ec22a8d75020e382478483cb03820ee41e081c30d8637141698da9055e3b34964829d1ca63b861428a109d9b015c4c28d3b01ee38243618dc51aea36a47848ed51d9a4a8c73c4ecd80b6123ca2946c39bb2161c2ca84970a4611546ba84971daa144408389e081ef015c4c28e0907960f0477686c300ae261469d8e091e1211546ba81c3037e122469780f71b513b1e6b08e811cea34bc6cb4ec3805e00d46b64ead882a3b32754d2ff01893a4691881289d1348c41154e85806600bc6ae4e63a45e21d46d44e5f80c24c6c9e54e098d6207ca6a5c47f284e124c69b84831a65015e02b84931a9537061578dc1161d352e6a581f29b8b0f2c1e081c3037e03dc95483369b834a8c1314db586aa09a26d9ced10826392a6c3cd5d1ae2104e03084129a971af46a74d4780da4b72697c0af01fa1c2e27393de80af11540f981c10386015c3858d0f1a664b2469190c512af350c3578d4e9143014c378470b88aa07cc0e081c30e421c6c38a870b2592255c4508d811d8e397ca1290c500be016c7948e851b660d5ca3f49579b0a398ca1290c500be016c7968e8918ce36d2450c1c303824b2421d8957277a361c7339425218a017c450495783860704964851f0d7a3b346c38e6712ae00bc6e0913692af07040df81830322066c6de835902f51c2e2c385951d663b84774870b1dc9015e0f984430e421c6c38a80570b0e16546978d471a9e352c385c623277a1b1c39b952b0a45015e22a81f30e421c2c02b928d10a6501438a871b0886161c2ca89570a42556429186b11e5a3cc476186c70e6e54aa4abc1f30d623712385c0350e2a1c6c30587750ef24a3442b844d280a142c6e289570c6a18dc385843d0d5e3ce44508f349b8b3cb479893bd1e51232e030846c80af00d4305844310461134989850b00ae35a428681a11c35015e75481070a1a022c0c1805700be3a149ec8dc480af3aa4083808b00c214340c881830382070c0fc8e91049638246ea8057119538260df8e089d5335546c08327027a060c0d4808d00ba355a748c1bf020e14340458183032201847488e09aa5204f41938e089d2337549458dbc9d1b0cac0a048cb887a00aa450c6230d8e4ef47988e8d101b19ac995470b9dfa3c049de8ef888ab261474e84550e423a4222ac9851d3a35940f981c1038606fc46584552aca1c2c756880d1be23aa470b87e31142027c46d802b087a244c2988e98914307cc4c28e9d08aa55940df8e170fc607040e19391114200aa9c8c43b087a12aa754cd65130a3a7446581f308aa55943858ead101a07042c785950386556c2a5802b1c2e06fc3f1849f114326140fc81f71aca34ac1318105114120360c181c1037e06ac1ac8d2b1c2e060401781050a5a151c74c863500c22034044470b8e2a3a7222ac8cb130a3a746b281f31d5239acaae9399005a060c0df94231a56124c286870b0eea3a5495d86252722114c22a4ea9a73200b40c1836d1aca06ec31b93b31be206ac0d48d2b1b92124c02f850d271a3a5402a87150606390a465c9851d3a07040df88cb02f60d64aae48cb9be24f5c75481c10b0e16540e18e9528da3724291851103122334465802aa8db07042c38595027651b409c4ea99be2261474e93d70382070c21d802b0e2a3ab445a81891b924cf438d8ea8aacb11fc2468e952ac3189490153d79be2261474e8d6503e64f5c73593b3a766124c2468d2b00923a529d9c6372732359432e802d10a6215c9468779276634ac0c8850ca7af3a749eb94232abb1c5475653d7a7ae3a6432b8e9d273200b46f8858f0b2a34ac24981912aba))) (q (ReplayFast.packedGroup 6 0x1dd413d807d251a4a2c02b44e189ca36b403b927c83e725f476c80891cae0104437847f03e6138404681a11c5513862708ddd0112395c437897d1db21864020847f03821dd494692bb089a081c28582ff0282477477241f389c2377421e805900be39f4798804b03e51386437849d1e0a25f476c847f271a016402d896881130224007804d03e502264be8ed910de11fc2708f050952127469f8ef1006a0184044895b052645ec75f824f034a1e0c046495b90de138478284a91a7e1274778806112fa3b6401a847f1bba256c127940d0f073a8473e87731d1248bc3c1495b89c23c14044897d0b2a161c2918621077208841928ebf0e323c8436386e90d7e4a3a044c86f09c23c142548d3f093a3bc4030897d1db200d423f81c31e364eec405877b12b637740cd808909e603340a9495b9e360a4c38f8ebe89c33cd42708d3f085e27d2270c97d1db2182c0fb886f08fe07040e1803509c23bc421e802b00b201fc9c68e031bba06440468775251a11349dd850b1d1a3c6a270c63512fa3b64305886f08fe13844ad86351b5a01844be8ed9006a21bc23f8c630ee6480c0454c6380c206fc917927d01e601e4154822b1cf91386030897d1db200d4437847f038606fc6bc84e11b5a033493e84bb00f2112c0798e7d10020aa478b44e192fa3b64437847f03761384272c1011d411386030803501164c743ba877309ca1384946930f0f0a232a4bec97d25fe35e24bec86f094a34fc6318ddd033625f472b81c303824b2401784971de201842518f050c6a11fc0468773245e4c3c3648e0300ee01f46d68e7d28123a82631c97d1cae015443784a31e0a070438d8f1b0a3e3a324bec86f094a34fc017897d1bba014c43784a51a7e00bc2518f0518c63cd638d8f1a98c725f46ee886f09463c140e0851f02820c9c4fac7211d7d25f643784a51a7e128c782860d092e3bc4030863508fe06eca0687730e361c8438a930f1e363afc79088cb0d9214b418185091cf921be631897d10de36b403d806f1e6921be4be8c6310de380c038807f1e6921be4378ed9263606fc4fa8e2aa6374bfc6bc80fb1c553cd677884891a7d3c5e917822a9d13016432184551c0601dc6d681012ae221d2437c1bf10de3a242478d3e831f0aac0c7833f04fa4c9c1134e8998c601d42408ef098c707cc79a8f05037e4bfc76c8c63008634fc248886e98c73cd4782931b1de2509c78b8633087a4bfc76c860b0382070c63180cb1e6200ac19b827b1cfa07dc6d68e5700ca0adc0208e88a6373cd478281bf263621ba97fc04f25fd4c6e24584831a7e3b6402192ff89a64d12954c3cb0772070c06680d1009a0a7a951c48508d54a2e19e8ed90c32070c065804b27aa3772918c04b0195480e0828e2a9e6b3cd469f92b71de206fc02b833d1db212144374f359e6a07cc79cc04301493cd61e583b90386096c02b829f0086032a798c1c1038607e4040802a9e5b1864020932526193a26744930c9dcb003c0f94ead86461492733c5c90399145628a828d1c85382677a8e0508aa3a026c3d219083535b674e848b1d31357604093e88f831f043fc4d4f82a6273a691c5c92a0648549784d1b9b0e35d2687d13717f32864172451b974e037c5fc418582a6015c02c8d2b1a1e35746898079030a146c69f828b1a361acc6a74d1b9a4e34ac1708d428a3738240c242e1855a4fd4094418580ae357468980791a4e34ac0a98d0f030a0ab46a186b71a9d061668980791a5634ec4e782671a26273c03c8d2700b201ec69b864304561ed43e88d6d1a7e1ecc95d91371a46189c03b8d1b001e0b8413d8223072a0c8c68b8d1f030a26c2170cd1300f2349c02c807b1a6e190c11587b50fa201dc0df82e11a3e274410589cd06da07840f489b113ca0e3c4ea851b13ae0bb4a7e89e29c3f0d8419f8bfe9adb0a2c1724d5d80ae357403e8d1b02a606fc4fa8d1e9abb035c69583cb0782349c16682ab02a6274a4fcc1c70a6227e24c2c489249d11560c8853126e105661c880a882a7054c02b81591aca041407d8d2b00de366a0acc10b0212040c687806f1aa5054e02b8e171ab203f40838d9100de347a02bc3b9078206fc0f9845500ae23740ac8985013e35b40a982571ab9054e6b681f300ae23740ac8985013e11541dc83c1037e054c6aec4272692356407e8d5c82a735b402b898503e623740ac809f013a11fc22a81bf28da399c9a48d591c3e383c6df803b02a5399e0f983b9078238b635e842c9adb07cc02b88dd02b2261404e81c10386227c44d802a9abb49f46c84c438d6235f24c2c1f300ae11541e583b9130a011c14e86b118863574ab58d6d1afa354c157810313a535b60848d6d050a27426b6c1091cb6365415789d29abb06fc62187e303e60ee41e58057130a011c14e86b111ba056422a83c105a60b3c6e282551aba04244e88efd050a3c042418e52988707cc1dc83cb00ae2614023829d0d6223740ac8455078235647168e6705a60b3c6e28255188635b2733c0471c1e0a14ab58d9101fa0abc5084d6d9c4e356470790c51c5935766b68d75090635c2622cd5d091a31126aeced1090e3b52622c4811dd926160f986bb188a070c0e08985005607cc02b88dd02b211541dc83c11aba1ac435e8ee504a209342148e671d5a2582772c3cb07820b3cab5957311cd357662281c30382) (q (ReplayFast.packedGroup 6 0x4046c541bb8016000c21e8f31009a012c30580890376091ca0286b11bc1091e1238775251a208a10ec5990b1e161c2ca927d258106ee00781bf10a6215c94692bb0ef21134045808f00ba060c0dd8dbd0d4237320ddc1bb043908ee0df8e4b1ba2183476e86330cba214c42b92bb0ef24bf404787d31d66060c3508df68377048c10340639c96374431389690536088c1918266800736b400580890006018c74c8ea500c21e0c0168635017e02240dd804f009a3a5472184d701a209ec41d87a50f5a4c3c404823a80c702242cc858f0b0e1654080806305624b043bb8782856318d404482b109ae4d14068802d009e013413d8e4b0c1a55a2158c63500c202fc0dd8035280a214c428928d261e08ee235846d09c6137ca42406381123bd426b878325fe0344016804d1da209ec7279405257e20ea001c00b038206fc15881f90d86000c11d8ef50c66018ca02860b10a6215c9468779089a022c047850b00b201740c18dfb02f60d5475b8199275e3752031c0890382070c768843b009e00ac68d805900c508ee05f80890376070c0308635263a022c3ba87730ef24a3495d930f10ae11b411d87850e163b7469f84db107609ec069470b8b7e182c385844a8f0b16fc05f81bb009e013476e8e5b0c165244385c4af0f0908ee04494050f06013c0268db2800707e404481c1038600b40018035006634fc68d870b18c601e4015843b1b660a6c11d4d1b8b32163c2c38595038650ec68d8ed09a7f070c76e8d1b1cb5318e0e18da11a363652361c2b1001602240e186c31ada00b469f46c380f249f2158c3cb07820b3c361805f05623a64752927718c6366a69fc03500663a547218d1b89b60a6c0694c63837e03ca3bbc00f24f90ac6361805f001602fc0dd87771886003c016804d0116396c1588ee898871e0c044477780be02240e1812905c21ee413d8779011600b411d46c3801602240e18e75082638fc28dc29b009a08ee26b80d28017015c0a98059001608ec03c80771b5a346c361851b1ac239d46f6802f0c6a34fc045451b80ae08ec03c8dad0016346c361807700b2054c31b87771d8600bc0188d651ae2355c28d8d7d1aaa351c99486091ad24cf46c0477780ae01dc02c815301161dcc917942b0eee0ab474c84551be11dde02b807900ee3822361c05700b2054c74e8d751cf23c2401786c28a3735d46ab8d611b0a122c436423b801608ec28d8eed1d32022402b8059001e054c3588d711b4a022477a8c4328a61ddc7634c4388fe12446ee8ed08eef0abc04486271f6e1ddc3e882e504f6087c12587211d6d146e005805700b2054c28d848b0c6a310c03e8c63005e022c98e8773261e354c3648d8c9aa7015c03e808909ce354c3588e049aa718d43644c638c6a122c6a98d5718c634fe3b9930f0d91310e245805700b2022469f802f1aa6358493b8c429a7f015c245805902a602242cc858f0b0e16540458773245e34fc6cd8d9702524b043578db89a7f122c02b805902a6022c3b9930f245e02249f88d3f09160224a0486b11d8d380e25d8da98c16112a6bcc64310e9146e74e8da91aea02242448d2f1af108ee005805700b2054c1e583c11d0a346c04587752576146c11d8dad05a5146e7768e991e0220ec727423b80ae146c0a980591d0a002c68d808b0ee64c3c11d8dad0826380a11dc0570106098c11d807d02a6016474280890016346c0458773261e1dd495d801d1d3a394c6ba8da91bfe4c14a4d8d2f108e3b5430b8f091e22518c7864d1b8912124c776451b9d0a4cb40058153037e36b46b68d1b09123c046d2851b17dd346e0a9800b1d0a36b42cc858f00ae01642c3859501161dcc9878a011a36380ca1d4d1b82a63a146b6932d00ae01640a981bf1a365094142851b1b51380e6ca93f11cb535b66b68e991b363a74752863309ce4c72005c08300ae02040058263078201ec1e582cd00b2003c04486b11d1a380c73c8e3f1cd6358472b8e709d1b125cab04e0380ae01647018ea51e12396c6be8edd1caf1244a124e039d0a4cb402b805902a621dc3dc87790116380c15b8bef1b5e3bf42488f289b5f3a742488e9490ef18f4094822b056e366a005c05700f6020403f805902a602243588e7d00163a9474a8e6b1b363a746b2849128a5002e72b800b1b5e36a46cb945b1b41002e63187730ef248bc42b8e8910ee002c7844e899cf23a04a028e709cfb125c6ee4e57811211fc6ee84931c57123c76a4e039b5212446d04c63811e3edc6314ddd89a24af26d6c6b1011135e63588f089a7f1ac47524969809a25a2631cd590316355a4fac16d036525f63c1815292d3189c14d821e92b723d40f4891890df06fc46c885983ca23d23c1c4d72689139646e8c4489c30adc273944b178507ce007804300ad04ee9a489b0811321bc0f98d3f093e3bc42548f050c6a11fc0e081bf0112200498786c90e2a380c790872100e23afc1ac81ab02f5022643781f31a7e12a4782897d1db2022472b8619008211fc0e0844d112a142c6ee8045027606b44fa42c588fe21620f9c1f31de201844be8ed90112395c020886f08fe163c2ca82c51c06152c0c8808d10de020c0f9897d09563bc476c847f0eea1dcc946930f27764f2c78d94471e410b16437808303e625f42558ef100c23b640448e570c32010423f81bb09c20b140458f2d1cfa) (ReplayFast.packedGroup 6 0xa4633b82909bff09cca464dfb8ffa106a6fbc3f3039922061ec92eb110222141d587fd083937c620583d09bdb05140d94de18702106a19ac3e7041621dc19a4dd984de4832148c0c1052137561f382171ba309bc14f4dcd8d4e1aa43014dc987fa4bca1a8c48306a1063e02f818e9b8b18dc9654dc187b2555a6dec05f1c8d36e62448f24955b00e45564db38912397a6d7c48d2719039e02080e69b5b093ca0b4249810209220f9c1df03e5061630b81849b4b01849514aef8ae22bba16ac09305a936862e295429b3707c4aa947d380621f4a6cbc5b52a7936562e494d28a1b00bc2864d8d87ce539a6c5c49328c1361601e92969b03017ca4c476580821d9244ac03f112935f603293b49a2f172468b4c6387f6318a350c0750d4135c602094909adb01b4a4f4d69891e4eea3bec0710ef9211e03588469ac3101c9cd4d5789ce18ec15793fa906b1c5499944d9837e20d218ec62709b1046618e81188b2b18a42ca4d55887a3cc26a9c055294112c612d84b09a97129ca2b447b810211ea6a1c05526fd34de2009217242634da69fc4072a8934de2e48d1703961bcc0a2854c9a5716842ea4d278b9a176a68dd2bd06420a7268bc4010e99319e118937298c71704a5e4a298b820fd437b8c971451310e1eb82df082d2f0e2e492172426072c1a1874c94a328b4301872705ea4902516c2350d5249ea514c381083d28461df83b3053d05262e181490395282e3aa929292fb4b7c3a64963881252a24abc16508160d82492d21d0fc521de1e283b504160a7a437c2cf05a602d4a6b480d87b2531a405c69505451e2634d84308f0b082c134433b87de0b64136841707620cec15c44d9809a0a6c11144cd899a13642cd47838c4620321a8c0350c1618d41a8808d0eea1dcc946930f089a155446543518c6a00d4305856b0ac64eac226434f86a20ea41a742498cae4a6c2e7824903b1046608c91e68e17017ca1546a1893e3ce22ccd28d257647ea2cac05328ed163e25387888ab319549e344e580821864226446b80e2045c0d3817e847707040e1823a83e7078c4f241858616081a031d31f0455000e0f9808907960f0400186b105a5000e04486bb09ca07e4235800300c607cc6898d2b030a022469d8dad1a860abc31985591a6e10f47988599009634cc68b8561891a51322acc1c10386119424384e712fe324c015804f09551396001806303e6344c0448d2700ca139469b86a11a76121c93b895689cb349c0c28d2b0b321ac46998d430f0a11be305848d25b911ae031800308d6061210ec1c7175107ce0018063030a022410e800300c606140df9342812f0e5c12f406383e60224031878300ad018e03181f30112163c2ca807500e6025c04a806f00e2152c4be83c107960b340df8a01136a27a450581490ac237c2031c0890b1e1654405805702a601d4038854b00c611bc74c8df109ca14c4528446f9016015c0a983c100e60f2c03782cd08de018c03a858f0b2a01c42a58089037e13942b08a07012615622b0cded05563632237c0750b1e1654038854b144a280451680930ac226e2031c80b00ae01d42c7859500e2152c1e08073079601bc166815301121ab403195730e16096c5004063878201cc1e5806f059a01d474c8e6b00c611ba385c05700ea01bc1e0807307960b340a995730e1628945168a2908ce3c02405c1f318852016437889e8f0b1aec69d477780da49da385c15307960ee45088a0104b60a72361c0410c324c32237ce9900da3a940df806f00e2366c43b8df109ce0adc3dc8bc3180e2054049846f02922af2350c6bb0111177634a80cc8007022435d80028a3701ec93e4247855a238a0ddc1c3037e0b2403c80ec829b007c99b40638c76190c740400b90161dec0474003810602241e583c10016000c23f83211b5e018c24584911da2310c007804d1a963b746e282d31b823682031c0030016022423f83211c55000e00580031d3a018c76a8035029a39e40dd8eed0a36091c321805f01161ddc73187728a37310c00541bb801611ac21e8003001607040e181bb1ca608ee0fb804d005506ee005814d000639e474e805f00c63b5401a851b01161dd494686191886012c44a8dd8829b000c0058e9d00c63b540df823b087a3cc4040804b009a376472986190a3605340dd8ebb00ba37fc3508183011e24943ba451b820220120ddc00300163a740318ed5047610f4798804d1ca6186402581bb1bb108ee04481c31dda08ec28d8e528477018c76a8c430096376411d82478216389a11dc61900c206ee01a808b0eea4a3444a40638112013c26d93448007002c0418089000610f40dd802d006a00cc0188f310b32018a0ddc0890d62002c00181bb08d610f41238f31009e012c0268e950476040493e8da0848f002c00181bb08d602242cc8e7124fa017c74a8da10202091c04545998c4a4e82123ce952ae6091a235c21d011106ee00580890376087600787828377022435881bb0c16110c005821d1cd6017c621804b271a372210ed27d2ae6087402d82470563040404542478ee61de4917885728563a2210ecd97043a017c96e41bb800610f400580811e62012c0dd82b10202091c93e8d8a8563020493e8d9b01fe385a123c247010204042ee821c848f10f4798804d0096020463382470112135c068827b12c652046ca42479b92))))) (q (q (q (ReplayFast.packedGroup 6 0xf9c2138cc727fa082c7318c9113462694039938d15b23a345ed8e9501b2051c8228c4902f53a3674681d526d639d49284e8da616082c1f38c4927be173c746921ca617082c1f3804500864c2a746d55126823a329c6ce6300e64ff412a929507ce109c648809f19c64e345ed8e9501b2414c2439054a71b4e349d48cc7192255146788ceb0dfa1a8c89d4e6387ce109c4d189a527fa082c12f82611cc6331c178836306c236341968647189201c4363861d008a00ac30181c324ad398e1f3842719224ff4105826104be398c56c837921f643cc15582ad209e4454356866500de4eac98fc0430145398e1f3842719224ff4105826104be269404c8093013e338c7318bdb1d2a0364826904b209e0ab419f9059208a1ab4624931e9cc73244aa28cf1050633ac06e846720a61aec73153fd87ce109c61440bd87a2165c05e53fb8caa01e412253e98c8e1c1298dd38900e202820a8c5c30802318c0a8931aa4070ffc67586a30b8a480c9118750a7bf01c40bf53d98fc20d3a9ebc04305391f0e1f383d10f8604c49a0532d84de0b3493d80d70d3e4cb473353d580e64f1a9e7cdd50d4e1aa46e687271d6d4eee00c80cca76b09a413093a980e64d829c6c07328f94cb690a92209e0b10447825241881a49026eac68f1ba9480e3519202a64b051c1a6531fa6820a7a985d251078a0cb2951c5c925e14a5ea749295048201f42a7520381ba0afa782d2fd24063c14590840904de0f9c105838704620a7c93d86ad04c1480e5d2920304de0f9c33e8a7b252e0a7c1058b20a52f0f6433986951d861ccc44287fd16d60fbc1ba841a9863392c61880a9010a3dd2901d2fd1e0b0b745a54e4b95460dd46114c4985e6045c1964bc387b21cc24c0c75b22351d2e9b18e3c8cff0c9414f467d8e964bcc3a5867d06da0e241fa867f264919f63a5898117860fd420e87f3242e484c33e82f125463c324c0c74b13012f0e1eb8b3693032d2c43bcb371b422e5a3a5d31f10ee4ea41f4872517861d2c3c48c49265a392c901474b8e964cb4590474b8d260b741f4925f1642082c3a593ab053e0cb49c680c9018e07ec139812d1302553c0158661261521de43b8389072a3c1243bd3a90d2621dc098812d07d24a5c590820b05aa0a7c48c93409e0b3c141fa841f0cff1fcc909867d96d61be43a685c5172d177e33f85df0cf921de9d48b2107d2082c196874b8d2621da159c2b30e954ece0b381b2a75f04d419953ab84160a829d4cbc317494e661c489f4a7231a5415047c18f8253e29c6c26f26ff0fa4a76534584220cb299bc23112ad4cce04f84f8994334143f992171ca5312616e8e57189232841f38431265b0fa41058693269e21dc994c13106594c966218b3688631a44218474f8b8a1d3a5e1cbc3263f0e5459052fd8eb6442a088c0d70221303660680d917614b060378077036139e61f98e52825709d41e841279bf6224a002c12b000a049a5e1cbc31cf20f641fa92c105e2102497e841d05be3a941188c6706c6255c0a286f31772172498ecd17263748540e552fd88121fcc90b921325fa2c242e492ff9a2e52ac0e552fd8fe6484c95152c197864b04979c2df166d4b7e78f85830b221372960c3f507b24b02964c40d01a94b0620e87f324262daca5d8b96a57f5474167827501dd2f0e5e18e78a5170fd49454bc387ce2f0c1788b21041608c4633832d034e097a955d2212556399a5e1c3f504de0f9c1ec8b2104160a7c33986950d0a1a3c0018ec30e6621e444287fd16d6106c48c8915178629442068b08a54710240b28b9706ca1714a56529796d60ddc87d4ee98d2a4d1a73ccb4b1cf23ba292bc72904e60f4273cc3f105ba0f6420e87f3242e484c94b8e7924ad4a5e178840b02ca0d94379874b0d462e5a742c5c91d093ba65b5872b0eb63ba2945c879110a49de5e18dfaa4af399c584416382c64ea2926c06f0149480e782911aa3f703645a547c387ce0f44196821526811dbe92b879e8afb04443b787c28a7b3edc233857d0a7947760ae94f69f6f119c2754f358d2a13e2798c0f320990ebe0dc81b300e20292159c3af05660d2a796c3fd03993ca60e082f324813b760758edc9e4b085409883328fe34bac3f88e049e43036c6754f1ba6be099278bc215268d3c4690e80b51ce13afe6ea8ebe9e1b2c247298b969e130e041bb8ad09e0b0ddc6114f01a4321072704c6651c113bf61998d530a4d3bd690c81cc9de30e045514e058b5219dc7024eed804a03ba774c37722353b961e283b70796039276ec0e900553b660ec924d02fd1b4617a86d09d8f316c1ba8ab29d8716a45c74ebf84de0f9c93d82d311320a7c0fc80b500f24aa41058215116249042fa8ebb85e600aa75bc3e72482499417a86029d674bbc1fe95229c9f04d47274ea585be2ff274ec2cf1d3a0b4a072d26501ca0f42750c3f307de2f52624c2dd05be312274ec079278d220616f88809d33082c1314e95a5f64da49284e8d816a4942744c2f507a13a1606c81cc9d03415438a905c9c8f0f9c7234e799cf2327406d8bc89cf3036406e8be69ceb09c40784e7183b24874735c07701e1398e037935a9cbf013c2314e5ba576080a72bc2dd1819394e06d85c70399393e22885269c9738ec52f4e47853e390e18a83d09c7f0b749684e2b8702446a704c231013e099a702c0c1098d) (q (ReplayFast.packedGroup 6 0x48c2088c23502220b42638c2df156731c45594ad995b215ac676522d87de1be42e2922c9e0b0e5499b49379e0a24da918d23126753a5616982cf00f24d0a733c707239932860128017019531de9a280cb03860f425f6c21126512bc62e48401039528a61f486e50b661d1a3e2c4011ccd19f633e8ba488b3116409b929c8cfb19f45f6875b2aaa442a33ecbed15e21f141048c610cfa31dcaa6838729f228a263bcbed04122bc41b6952297db3a54578d55328c2555caa98b788f8b1f149858cf30cfa2bc45f6820918ee0b7c1eb83f30702328420b421f843e011c196530b8f8a554c1c88c3a9de33cc487d4cf79e0a2f6a3e2c20919ee1f14778838729f24bf2778ccf70f8a08249858ef117722f6caabc2df25f93bc643b84091de14c2e67b88770f8a1024178820929f22c2498592ff07be1fcc9c68b78a61731841ec83f3083a4bfc3f94ef184623c1267bd20f0f892b7e56f85710ad633da56fcaeb0ad22b7a3e2cb6b0f8a3bc410494a125fa53f416f8d2317b51f1698587c4a6134e249844a9381a24db47f247c5aa7a554c3e28bd517b62a4c1ba89808f8b54f4aa9820916d61f1478490fb2aab0b7c5bc4f099e122de23e2c3f918c21f1455983d908364864951555390ee550e1f09338aa7b3bc49348877080a3bc2514cc61156628a463a552b85021cbaa94c6210c3a0ccaa91cc6118b631b41ec951987ea171420d9209297153f656c82df156553e67528c28a9db1a7c06b82d0a9d313fca73c451253902f60158edd04ea02f20bac1752a31535e67587f119c9392e7258cc6a9a71be4a68c0db1b2952f60fd81f9059d4afe11892bea95b08f4a8c807705a152ae8c39147051a402aa54d22108021724a68545781de555210fc32d28ae087aa50cab31772348c62d549f846a0b42991c729264552661619372a92313fc2d884510a4152160ba816f00555206a3b807d05994cde1789336a8ff0fe47294e898e4e3a229a2c3c504ea032c0259344a8fb1be45b5547785a60b3432893c6a58f16c4963546f801e03c2a31c3e9041210c49b68ff2a8c3082459b536da6da2cda3e0c7c10571516e36392790dd13b1e283859a98e31b942b58c708f8b3b1c63042b987ae10720e4d2170f8a072415c8145044a0d8299dd45726760cb297fc5c90802485c90992fea8af0cb43158330857b0ffc06e86a30b8a12bc15e4df185e237c21d8ce850f420ec2a29c3df298d51364488750a89709841348073254d50ae37c941781b236529fec4011ca54feea1f810ca7bf16d43488746a79f22443d08148a777484c68b48779696082443b538d87ea10723eec07702f50ace1fb92130fba0acc3f3428f84da0a3a996c06f01414c762e781dca1e348fc20e4f218b9e05e40ee4ebf8ca61c1272bc40724d123469fd83648f871604291467f8b26161429145e387022342104c7c30d2608242f187c324be082c1f383350cfe4eaa2f1c7c30dca4c742f1494b89e6028a33fc04b269d0c56aa68ba084130824996894b0cfe1f0c39283150ce6000ca374315841209bc996894b0cfe1f0c18a8409074108263e186930411217e67180432775082699687c307ce08243a385b30bc72e742b58a7a841319fc2c3894b265a0e8419c91030f861cac1f3827b05fe0c9c36e86e3064a4244872803d0c2608243d287a9245e217c88190e50c260a7c13982a104f6177c33c84bb0bc619a49a79105002e010c9958f7321e2017c1164e4b9e422f6a415c5c5105530c630386790cba217c42a4bb19c9630a24a5c67f0f861c9472b932d1296297c7988e1a9297395c5d8932d0cfe1f0c3928c291c96386c349894b154630c42798ebea65b19fc33e932c9763395c2068409263a2ec2996c67f18514c7633f8ef18cfa2de20b4c1692a31395e33f85871cae4ff487d867d1de10c6e1e2831b053d395e33f858721f6395c798cef11851395e33f858721f6395c205867d19222f6c06c8f309caf30a433e8e4a8b0f395c61443158e4a0f9c723829f0b0e0c943a3429787ce0c5414b467f8cfe282c3e1467fa63a1f0c1df84230d260f9c33f8740a63b546c3e14f058b92100417883631846268e379814526391f0e78287c3134610142068bdb0812331c790c6f91e4236522acc0730ab1495e35190589347495c3e18403080e268c985c39307222ec24d1c7c3077e0f9c4d1820b053e1af405549a38f86100c5b587c3080e268a3e1cf0516f23a543e152fb8dee33624a6c4012659252e4a6894b279d1f0ea1b87c298470bc41b04bb197622a8c6918c228f871f0c92bcf0516f14366857818721b10a5e14b83d08bbb177414e504583b201dc90e47c38f863a561c88b209d1b484c6314e63a1e2413415b91049b234dac0ea4ce380860282624c6610c05303697d93690545268e6068bb10df236523e1cf0507ce109c4d289a31922398c9fe820b18920bc411b82391b1a0cb467182690c3a1f0c5ed8e9501b23d4c6c8904d1b26041c92b83d11f7e180c02586c72682045c1b24ce39e0a4ff41f38c491cc608dc2138c9104aa1f0c5ed8e9501b2415482787171b291f0e10583e705e20cb47828427134a553467887c30ac62b623e1c1bf05e204b491a858d0f8531269fe820b1cc60f9c2138c91252a3124134864b254e01e403e81d517b603647a9904d20a6041c7df833d0cca41442428ce29893) (ReplayFast.packedGroup 6 0x2eaaaeec10101fa3d02aedc3d707b22ce2a3cc1ad035651e2aecc0752baf011c05255d581822c0277ac3f31de9390e023924c863f0c7c7214a9b83620c8c0db4a9995320ddc54d4d9b8ba2366c3a289d8aba70bcc096811eab8f059c2a554558c425152ae2c07700f2308aadfd52f13b207a44e64ba785be2e9a5f0c5a30b422f825fad5bf17e93aee9328ebb07a143d615782ab21e9300641085d497eb3004ae38bf4ab7f5714adf55d18be6179c3744ef980de01e477c4a918ade159c54855cf80ee01bc0da55cd8ace2faa878c3d921e22f0a77cc20b1df1572e4f48bad05ba2ea292cc80d07b249624f5d5cb17660b744f555cb85b20b7c4f655c98b7a0fcc968c5d50f3207325ddc3f125a20ae45dd4cdf8ada159c66f55c785b628124f9c5d11512571c0f181ef13e5571e4d981e9137d56feadf8a00ab8b0b7c16e8beeab870ddc4de55c185ba0b7c55255bf85b227fa39cd213242e09bc2048738ab7b006c0078140ab770fd442594f2ab7317fc2f686eea64b4c9417695870fbd56de27f8d36ab6b0f441a982ccab6708e4133558b87f2562a684c62b0dd532f665e8d09197d32f636b8cbc8f4f02343d3930cab4b0e2c1c882fcab4755dcad186028fbb56943ee55b19fc63dcc07c904cab5f010c9a3546f802251baad6c1ab03b156ae008800f01dd56a6110801b0bd60bf2ad3c04701415696010801b01d9568e0a6802501d9568636782fca9bf171406e94deab3f16cc94754f181ae55222bdc57b29e15676a4187a498ef057c63b559b96f2079458455999096318a911c3d906de537491f88708577488c15d5597871a02aaacac16b00de06da742c3ff1d09564e2e7939c857f102415f4cbd8daa32f2ac8c2b722dd17961ea83d718a107d60fa85e50451563e1ec87328af70f74159d213056615eca5c558da7d61b1c33e558589fe4a72988c65326214a8eac292a2ab171e743f09324ab130e5ca8d55858f3a1f84ac2558784da0f6c3b355858df24c9617683712649537e35194deab07179c313944aa74717cc9d153cf88024f3ca7949a3881208c420085c918ce268c1b1478987d61e22a2bc023003a515aac0c69f2ab555fe1f583d0aafb08c41c78956aaf7083c1505579841e0982624c663189155de011801d01d955d6010801b01e155ce2ba94c8aae3020c0d8556d86e20d32ab5c5010e11133e2d8859b099e14a2684c6d91a11559e0258138aacb1a4c1048740aac74824a8152f3aac64bcc657556386fa0dcc663556185f20d8aaaec23108122532187c2ed061d556e118840924f549861fa9260aab314440735557aa8a1c1aaaad10b20be04047c155538e4e0bec1e8553d8042004c066552380420332a86d21724261ce2a7fc5c10b8a340aa7ec3d5267553e6201950c85670bb415954ad85ba442aa50c123173951f6106809904d1518e0fb81f904c1518610680c9054150ce02180cca4d7101c93553bb82962aca9bec63704594db6203934587c610b2159c6f905650eae1d587f2a6770fd467653378d221cfa994c7f3242653ca135c6f904d51e3e3c7841e994310ec21f8ca11b2d09ae1fd837305da06f42e48d171b2a1fbc44680d704d61f84a7f82cca647100c1c58428a617192430152fb876a0d92979c377194d3c862058f20a57f1b1caa58704a557101c5054f318b661bba786c23124cd3bc6204823107163bc43d088911a2e4884379869f28653bc61c584010b921f140e580d7028a33de4b183c518cd33b61be841a98ef0bdc6334c71859e0edc2134c4380964dea56cc16527b92ace1fd86fd26ae318a468d54902ca23444ab4a93853e01344a5c62104410eae90b87c4857f485c90992ff078a1ce215dc2bf07560aea49bd27129e518be22b862e90ef1f6418747f987de106a39cc40125551b8e176888b111a1f643f0831103120d3236ec045027119f62f386ea8bc7532ca814319a68e0a7210dc05504350c56009801b01410826151829f02df0134670412b893e152a072c023002a033205ec87701ca19f4104842b017a0db41c394f916f20fd420f87f3242e484ca7983151e1902f633e953d10ee039420482f107d21c94104812b017a4f7c36e86e302de319c118815306c6499418c954d02ea511c9be82670422252a18cc23108120bc449b8dcd295a4afa0b7c67d2a7a21dc215820929f23bc205ec20910ee19f4072953d063204ac215840905e20fa4392936d15263564798926526460f44633823104ea3f8c1b194fd0ff255340ba816f09721ce41978211017a178c4d247398e4a1b9439c9419023a074ca8e47f9870233da095c42b08120bc41f4872501a24f7c37286dd0dc604ac63b9345001e504c93e896282573cc470d812a8633082433e83e908624db4088c0d11fe5039667680e50cfa0fa4104811127be4db47f192f316f10446676953d06320444072867d04121b9439b832515b231c47f1910321ca0a34559431999da54f4784867d07d2082454993df16f231c487d411181ca518c33e40e599da54f478482091942034405f88771886103433e83e90e4a06fc93293df0dca1b743718ad91b9a31c420f87f90f1a4bec1d083190222039297dd53d19da3c2487d52318df24bea621d53d19da3c2410494a124623a846218b0928fa4eec3f9523196f233b633e8877085710145054235880a1d54215412b8256))) (q (ReplayFast.packedGroup 6 0xd041678f0b055a32027eec7290b2e0f3c2c6858503ee3f7421e90270c5a4c448005027a04e39bc75a863727dd409e21e87290b2e1c9c1e7858d0b0a07dc81393110c06193c9f8966d8e2e3b9a9f8d4050e2e3cba943cf19280a3b6a813c6270c56409c31b902b8e3a3a1a813d2cb0e3a3c727eecfdd204e40aa8b2cef30d7a3c0a815d02b206f18d431b8e76a0574b2c9f78edb0d5e3baa813c7290e4e07dc21d862d0c06193480050099cde401638b8e8aa0031c847fec7151d953f767ee8ff98e423ae27eec6351fba4b2c78c86bd1e653f7631a94050cba181c7ee8edb0d7a3baa7eec72111ba3b027ecd30f245e502474193f11ced182630586091dc5104e27a86b70d6a034420990369faf01cc12880a48cdf4a1c3614413882613d406886b70cde3d426bac06d00c519be27a80d10d6a1ac435b84f728523f5c337903d01a23fe40378d750c0e40cc804902b0c6a01b4031865d0552214c42880f1251a4c3c00880a3112a1b247ec81a71fb93fe60378d751ff1286650c82e29fa70a1c9864d75a57a012422f845d2946028c31485ab04c206b48b285248cdf3f5c27b942909ea034433786b10d6e35d47e94ff9a066120c8154d75a85235d27e9c4f501a213dc7e9860d20023fe47fe8fcca003401c7fec28716593f4e27a84f71fa6401c7e68ffd1ff24af430590269fa7181c7e990051f923fe60328ff89fa73f4c303806720123fe615580629faf13dca1484f501a219bc35886b7149e35d480080d1165a0a1c81e4d75890e40ca527c073008e0934052466f8d6e4062209c4f501a21adc80c841309ea034435a86b10d6e13dc3378061149e35d44ed810b1fda3f84303806305b62cb26bac4f50d6e1ad40689036949f122c81b466f89ea034435a86b709ee293c819864f284e11d400c800f0b9619bc2498d771aea123c812845d08be1464529c6292435293e27a80d109ee276c0858101149e503c7df4a4f82163fa2209c4f501a21adc27b939f206613d435b80d1203213dc27a86b70d621ad406890370916104c080810b149e2cb416f82db1f7e13dc16493b11911293e0858fed021604042458b2d149e092c15a8fbe949f0b7c14382db1f82512416482b507163222209c48b0826281c50b8a4f2cda092c7fe87950cee00d40188a531ff23f5c2d789c70e7d59b60418269257a40f43ca8035205559ae322865104c5018e31b8062a89b17241ff92ef0d461e84a26566987e616f4974566781b65722b32c1d90fc51fe61bb87f8acc7173420381d8acc300d4308844cacbb093467147a7850e1e9a0b7c32502dd14ae03880450a55596eb2d965d1f59597e8cf8481232d597624791d4acb712042448fa4acb301b415681290f631ec41715657867248bc9db5403805e500a9fbc03301154cc602f808aa387190c9984861898600ec43093f6a37b470c24091bca3d3477c24091e8992f0fd42e08c97271945e66009510a2eb45e42409174acab172ca715653ab7a54e2b1ed63d1e7158de2dd9636aca316c429051658b12176a8afd1650902457ab27c3e50e81486e2d5921aa7770bb49dd43ab8756107ab26c2f10712536ab25c3e328f558961f28755086153fe3248474a91b58942b684f313b547c61be95ba8d0f1a1ca464ced87aa33b2121c401039d090612182410bce47c256cc38d15b138261c78e0886a301841a84db9806636e20a4c1e1029131de1c78c76a3bb16eca7f4ec3825e47723e4c5a31d851d3e1ff874e879716ac6934185807a06121dcc3cb000619cc1dc82a2816701b40594303807a0c0a19dc7c906751d7603b875c90df52f443747ef87f61fbaa45c145291559261fd8c7eaaa70704aa9564791b2078c45c5645865e271c196564387be1cc24adc5d112b559069758b2aabd757ac478563f8ace2c12179c12d05e5256e4ad88d888c718a4231414987e60522796c0d91e5958f600c800f019558ee32b8602ab6356c4aee8f53020e3efa72fc4db1cbd3e6613c86709f2f3e5c2418f98ac7346e424291be98033004448563792fa1752b1ac5bb2a2158ce1de83b3065d58c62dd83f525d12eb60fb8bac9e2f0f9c14f8f17054558be1fa92e0ac5b02dc1e8562baa122db2b14c5a3170d589e1e282f11d3958162e89604ac4b16844ee4df1837e37c2b11c6931451583622085ff0bea1c142a44f25855a583218dc3e7042a3c9418d832c975b07ec14f4ba7974e2eb29c6c3d927192e9e5d389e8ac43189c34e42f38a0e0bcab0fd61f16560b74592561f85be0b6c59f561d8ada23eab0dc56d16815806b0089ceac3315b458b5617a40e577c20f561582da308ab09d5091755584630e8621065d583e0f68a64ac1b18f43e6560ba4320ae2b04c403080a4a52b03c5a10b3e2e2ab02d3532c0a17449a989ccac0b07cc4d856038df22da2606d5c518190c6e1f3831aac03079c57955ff87d2553c3a355fd872a04d490255e783ee579a453d5fd114e0b6445155fd85be0b744a948138bde17f434e43478c4e0d1a179c2f310252fde2f38bf6abf357e40f495fb8ab62ddaafcc55b160d57de024845eabeb1b9c19755f38b4616845c855f18b46168452b55ef96de07c44ed55ed962a07c44e74803900636f2af5c1e911a957a62d1859f173d579e0fc825eabcb2dc40f48b00abc7439c1469112abc3577c6e04e5f8c4a397aaefcbad06ee) (q (ReplayFast.packedGroup 6 0x3b3a804c7290e4e07dc21e90051d7a188498550058002196c1334deb805e181c6f544c38986112a006c49100193b2e9468d688c0b000413386610c0937d637b8c84934f3bac2428d508c0b07dc1e483c306c20004133862105ce1ca43938ab70c06099c2c68593087a154c1e483c306c2199430289a71bea353477f84851dcd37d64ca8341069237d24d3cd291cee121473949958dee2652302c58d0b2610f42a983c907860d844c989a70dfa3b2c745833f1c150b9e39393e88003093412b800108fe181417394af07920f0c1b0858d0b263f762a587069fb3121c75c42e7acf60b9a640c54d28812b3eadf959b13c927ce4f98a7b161207845bc4a4b9d9e1c5c79d4a23882a3882302c605000211fc12b886520020b9a302c25700021814173475d890e389231fc487091a3b4a302c4871ff111a643e82a285cf000412b824d04b60f341e18ebd1cf63a7c1738eef08d20d0478986050bce19341678f0b055a3a7c23f84811dae21f451144698c7e3c5435b8e9f1cf60f341e182cf1e160ab4234463f9cf63bbc1e683c307920d8c30287010c9a0b3c7858e9f055a3af41dd83c3084e38a420a855f191d181655b84811dad0b9e12d8e9f049a39ec000847f04ae0b9c30282ad05563c2ca078daa8c0b39ec75e8e01067e0f241e1836108fe0f34302940f059e11a2302ce7b1d7a380419f83c907860d841e6863e85cf096c1268e7b04ae3af4000847f079a0f0c1e488651e260d8c1a082e70c0a18fe16684699d3e3af41dd83c308d11816173825b049a39ec12b8ebd000211fc4328f1306820f241e183631d3e0f341dd9677059e11a62138e29082a31fa173c25b1d3e093473d82ad05563c2cb3b8daa8003096c00082e708d23bba173c00104b6181491782571d7a093473d8e9f05ce3804987806d0c8635b49db91c3025235f415483390eba14b49d28f0a88d3000412d8605245e095c75e824d1cf63a7c1738e010e4e11a46d582ab00ca35f411380910c620ce48028f1288d3096c126825700023a7c302922f1d7a39ec1738e01008e0f341e19677059e59e2173c72900d2491419f81290c62089c6408f0a800318149178257049a1ca41e183c92cde00041b082e70c6e502423487270b1a164c6fa8d8f00de18fc7058a4b1bfa152c036870d025219347034a4b8ca6127c19b463f8b1a164c37983410c7e15341148dfd055a51a4703446980d249149c7822b02523b1476582a927e10b9e12683c90786095c00083610c0a59bc98783cd0e4e16346f782e7206e39dc035884708da3a2c296870d0c9a0b3c7ec8d9903b203ca173c001049a37bc12b8e6f07920f0c1b0858d0b260b9c3298e8b0a9a14cc1a18acf013e332a173c43d0e521c9c0fb86030c5640aa000c24d04ae3f74429928d000218c431b8469206d000612b86052cde48bc393800105ce502411683390eba292c32990058a8e1c32525d30f245e04a4116833904560aa438387290a5a11b4525475d8c0a48bc094930f04ae1d747658d9f1d8a59dc75c8a478dfa470a3aec605245e04a412b83bb078602446db8f2f2cee109c71c8eff082a1d7404f8b6e8ebb4c3c8e1852d0eb90b9e000824d04ae1814b37930f008e0b9c73b846d0a5a4014b398a46a00b39bc03883cd077616341e182cf1fb236642138e15082a03cc78896871ac6366c051810909ee2932523c24d04ae4022173c24d04ae39bc173900488d3093421e80470e521c9c2c2859303ee2adc3018e730c56084c743944f1b8e069c08b947485cf127c4324001acf611f4b3d8001049a095cb378fdd10a64a3439482e700da11a452382ad14974fc477b4a47acfa0eec1e184272cfe10540d1968288d30f341e182cf0c9a2adc769860b089a142c41193131bae3bec0d392b085cf093412b967d2cf60004b378fdd10aa1f44429928d079a0f0c73b80671b3211a415482cf0c9a2adc7398da9097659fc20a82e705c6042413d93951ac511a6b428e772cfa0eec1e184272cfe019c6cc80f3082a55342c683c31e22358c0848a4b08d2291ab42ce7700ce3664b3e83bb0b1a0f0c213967f082a068cb4387dd2d0a26fab43c58d0786027c3f18a452d0b04247888d62ad07322404f8ab8ad031c5c77f567f9c4a01b470a567d9d7201b4737567b84ae4002396c6d30ce61cb2b3cc071093e03cc0519545294d59de24f940eaceb193c355460584ae096c3028e9f2cdf1c84749460590a2200412b824d04b63f7475e8e7b0c0a3bbc31f825b049a095c4288fdd1cf620043028eef0c8601b4789966f04561ee440a91c30a5a59d4b39c64d2ce559d673d83cd07860b3c78587771b5601bc07880b5144735dc75e83bb0786109c7148109082a288ab39c7270e0559c62f38702acdf096c789824d1cf61ca415482ad1e164fc632686aa956f1ca439381f7087618b4301460584b6093473d82570e520f342cb83cf0b1a0f0c2c2859303ee10f49f88ed7156e3c4c98886050c56083c2908f0f0a1e4c4c223803b097635dc9ca849f059a36ac1558c94956f096c1268257087a3af4394872707860f240fb86f306c62adc301862b0e263c3a640c2a90d552ade73d8341079a0f0c32782cf1e160ab46408471013e321455b8533033a38042358ddaa7e310f473d8ebd0e520f342cb8727079e16341e18585079207dc316849b2622180c78983630c9e) (ReplayFast.packedGroup 6 0x1ca4393843d2c75182638e8ee288930664115824b049e0004394872703ee34f46988d39087a195c3bd86028333066400086091a6a1124115824f1a7a18d41258d310e4e1c9440a871d1a923424374832b0a1650e468c48158456093c00081991a7a092c698877b8c564912304c22b049e00040cc8d3d049634c455b865520111126115824f000206642438d3c833312240cc42118d6e3c520ccc22b049e092c1088ebd033218ac18ec71f1e1d0666115824f0496084475e806108ca1c9c2c68593063a3b5c0cc8f0f0e264d347894199806a08ac127824b1d7a1ca439387251a121ba4105832b0a16376c0cc808d0eea4a34b3084491e0e12ec34e431d8456093c1258ebd156e195438c8f1284231c841158211156e19541258ffc8423122c31a80610456092c304831d1d263ad4764877b0422082c9f7803510a6215c94687791b52022c25d8107020235ac9b38d9e863b0d4418e477b8e4e1c94684431d834a1824771848b0c6a018418e884711950c7640b88150ef6215c046850d259600c46b78edb1ba60cac18e48478a5a08ac24588471bf259b4386c7270caa0d7c38648478a5a1c9c42394011dcd1826115824b06a21c7475a46058e4e5002115c6090456000469486051ce621b41a88e7682ab01440aa486d887a1ca42cb83cf0b1a16140fb87151d164c4431588748c0b1824302822b10da39dc2c6843b03ee18b42c287290b2e0f3c9888e8b1b021c3c743486d8c1208ac0008d2910da00bc0188d631b8e134c2ca88758e363a1a436c6091cda0004694886d02163852436c6090c0a08ac0008d29156e096439387250f2a39fc268871b17ee3a1c74c8d088f7b1c9c75f46098002182411587bd0e3635223decd810c0918263028d81045621b4917885110ea122c304822b10ea122c436922f10a218dc3028d81148e1ef47554a478c0a08ac43687b90ef248bc42888750916360402f94031b8a1c6c6c18a47063a3c7243ac86d245e2144115860510ea360431b933109224fba998c71b1dc5382e3058491277d21d6393872510ea382c73e8e6b8e363bea705ce0b08fe125c6e28ef29c1718b41e683bb0b0a164c78f887d0a4a0a8cb3d486d8456124c30287270e4a21d4302822b10da062c30488570ef239ac01a8e0b266251d60858e329cd7017c302822b10da062c42b87792806214409494090e160aa476f8da31ade02d4735938f1bf201dc9b294831da54d9639496749cd73b7c39493f11dcd382e38d822a8c13182431b865c831718dc02f8e971b023aac3de860b10a6215c9468779277e513c006850b1b96060c0288323027e045c6f9818b1c313606393872510e921b6115860510da360431b87270e4a1ef443a8eaa9b032adc428930f1b023a9c327864d1d364f2c7574d819b02367442b877910a218dc7058e6b1ace041470c4e6ba61e18b49d080b51d361b24a4180771be5382e04781a11c31379e03d80f09b631dcc98793ad2385291e31687290e4a0c941058f1d1b06136c34e4875864a3422436c05f025208aca048ab70e160aa431b886d10a2215c3bc940310ea193c3268a471b4e3bfc6b9938f016a39ac6fe4a47956e08ac31b940900be04a4436885110ae1de4a0188750c9a4c3c11683390c0a470c29686370d92362c9e58e0b1bce36dc03b92ce90eb4c3c3168db11afe4e8405a8ef729061b2403b8e0690db017c0948ab70c5a08ac302825900021ca439387251b8a21b43268f1909a21a7438d8e991a123caa436cdc500be04a455b88750c9e21b243acab70cb239f478c486d956e196435b86b11b8a3c9a115c60504b200040fb8e9f1a7a39ecb37967d148e10ec02a8ab70c62193c3268eef1e2621b470094750f7221d46d59365045551d640a93ca948f181412c80011a7a3b5c01a967d2cde39ec74f822b0f721de4a3a422b80be1ca4b3f8f130c8208ac11682a90d56193c7778a47102e1deca3a567f8e521c9c32692730d560ce41548226acfb59bc3028259000234f473d805f1d3e3c2c09487b90ef24dac76b803528e94dae73d805f1d3e3c2c09487b90ef2500c6bb88150c7a18b49d08eef0d924dac700567b8646350a9b2c077005e00c46bb93651bb559be3028259000234f4b37848f1dad59e635e8f06acef1ca41e683c30c9e503c16686aaacdf181412c80011a7a59bcb39c4891ddd59be55b860504b239ec0008d3d1d3e40143278d431e160c8ca348ddb006203dc0ca8e28a8eb51a4998536b9cf6017c74f83cd07860b3c78581290eee1ee46d5877900ee500c9b58d76a8d3042c71450058c5a40149d08d76a00b0f341dd80bf1cfa0a8a4bdc7270e061c14296833927c11816302800104cd18163308604918f1bdc79d460583ee1884985900512f618143948727156e180c46389938d7e3c0a463c3c3079251a401a8485118e0d8ca3a83c907860d8c33286f9132551d67578e8b0c8619944c9837925f23cec15686b31e5d231ea3484850e4e1c0c382816d034a199446353e1a7c2470aa34c6bf1dd5401680280011a7a4e9635f8d50a6171ca4393843d26154ac63948597079e16342c28ee71da610f498852458e3a3522815c64d1a89402638b8d4c92f725ec75a8ab7200a198475e497b8002099c0008d3120123ae424281f70c4219847498e6f0e520f3439383c30c0640ac1678ec5055a19944bd502b8d66)))) (q (q (ReplayFast.packedGroup 6 0x4e7c1678c0289871c9427b84fd0b8a13ac261876d1876210c2ea44fd90c6251c3528c330ebe0aa415685bb0baa13f46ae88411a161f52261c5c509d6209c3b6887b108653742ea86208433283c33b8a090d460b9209fc03b0c0e02b410b8ed310c235cca028853251a04fc69c8219000205bc735421980020eec1e18eb91c4a109c20a810b140904fe0568ed3000204fc10c882322f6375a10cceb91da60eec1e185850b263bec2908e25084e143c20a8c26827f02b476982170b0a164c2178efb289e375c290813e807702b48b2821700021ca439381f7087a067c10c8ed71e0e25a43138d770ef6180c74f803b1cf618c43278f0b055a0f3c1a18d3c879f041c02f9450843310f4394872703ee086432786030c4e1adc7934347a73e59da1a1c49f2bb108661e7821906863a8c30a927f0e1d0d0e10b800109863c644b48347068635fc6a284f3020e281a261c217280a214c94684c30e1f085c00087cb068600b470143cf815a07dc76d86270e1e4ac210cc43d042e1ca42cb83cf0b1a16140fb8219250e5014313877b2622409c7978d811029185610b94051d4d086610c8ea30d7a3ac210cc853251a085c00082191e3225a46bf803b10464c4c64144c38002208c38d880a843310f439485970e4e0f3c2c6858503ee086432993112a2e18ac38d8f1c8433214491784c3087a00041e68727077616341e1859303ee357432b93e501021deca8b821925360a8c43781730a99130e00083cd07760f0c16784c30d7a0a8c73f86a1055a1c2c6a044c3842e000474782ad0e16300c24f8d5086871ca43929620845700ec26140ad845602b499885930b0a1484056834308ca085c00083510c2a1e4c61684ab027e1c6c31a94391bc91e4e28785111a9204fc6f2461590ea02b61a18465042e00042c685850b263b5c11585211e1e143c61684ab0c2a1e4c056854b1c0214c461a47939d7a3c3c1dd83c91bb60cc41848c14815b011c05646158a1e185423282170b1a1c942c9813f1bb6225440387931b3e152c700853127e61b5c6834d9f808e0004a4e413f800204fa6cec3390a5a11aa6c1d6651c7935beb328e1892931c9c32a93e2827f011c19181ad062a04fa310c0bd182d08ae315822a81630144058434392921c441a189490de6188411587192796203c94682171dc63b246b782930a2237926b7d6610d7635ba4a4c2171292360a6c7c6bb000d360e23287270b1a164c7738647269a25ec73949498b261614310822b0a42119410b80010e521c9c2c681f71b06191c9a68603129225ec74349498a1e25226c1c6bf1e7535be78e8711000d08ae00087270e4a45ec1154c839e5645ec6f1480b9bbe45ec78e467f8002085c58b44dd855a300a1a1d3a50c4211940008729079a1c9c2c683c30792164c02384a912961ad472180a9014a01c452782d7029a1afc323855306d6360c1a18eb0845719fc374421788fe085c64184dd257a202c1158993190513766418d6f067a13726b7cc830456264c10b8c8310171afc4d344dd8002165c2c2880b1aa61aec26e480b879a0eec4054c839906085c1158d6bace634f2641c22b042e124c60fc4871a7113869a9960513c908763a28d9b13c9085e1158001008e085c4a5821b043a18fc777421d8002085c10d83c31ad601bc2c6807103ba01cc2408df907860f341668e731b463a5c71082ab0439085e10b800108fe02a210bc3c31ad601bc2c6807103ba01cc00f822b0e520f3439383c903ee085c6d38e771bfa138477786210c060b3474d864705560dac77f83491906288406d8bbc89c335ac038822b1bfa01cc73b806f1b4e00042c683c3079213840ee836d067e0d845018bab01b6307a10bc487042d1386115847f0b0a164c31f8fd91e3e10bc75642179ad60f0c037858d00e20774039822b00020f341e48593059a085c6b786470c8a0dac2a98d8306863a9c6ce8e6d09c237ca1a1c3c307920dac2c681dd068637bc7038d8f0556139c6034343868636646cf8dd31b6d0d0e70f8e6f1d163a0c29d8343055e321270fc4e11d8a3cbc6e9c53b2915360e1e1858d03ba16141c986bf0bb62b3c70a8d931c5e13846f44d6f87860f34166858d03ba36ac74f8e7b1c020aac6b783931c52071cae54d6f9c0239ec1e183c91c3e3af210bc3c3079a35ac0378073059a007c00087290e4e07dc3018621042e3a7c9348bf49ad711fc00095d68c130cfc20a8c1a845711fc115860900025762115c22b033e124c76b819f000240146a9470f8e2e1c3c75a8d811dc520563878f2a8c1308ac69a847f0002354c31683cd077639f4234444980ca0b82115c48d0002067c2478d3d08fe57620cfc1f70c424c2a0ccc2ad17fd002e0e38e28800308ac005847f273e002c0cc822b049e000469c84931ddd002e40a86090456093c0cc800b1dde092c75c844917ee3bdc0cf940497ef1adc78148158016066474d88150891002e224822b0496093c0fb877b0c56002c5fb94691d3d2fde5fb810b1c661c7470e4bf79d261c74755400b8456093c125844903ee1dec315800b0c11291eb328e28801721d401a8ebd1e1e0694005931290eb1c84423c71b1d91182642381990456092c12781f71da63ad476b877b0c561822423c1990456092c12781f70c5a2adc3bd86551d725a047774815821638920cfc8570ef2023c0cf8e248ef7) (q (ReplayFast.packedGroup 6 0x10f421d86bf23a90096260843b087a31140128ed302e615b44d2843f23a905ce012843d0876005c23f801f09fa028c05291cf072e1c8433f402589fa11fc00f8017014610f4246817322c2123426084fd08fe17b400b8a4f089e088c47a843d233245dc00b801f014a0f84935953b087a007c01280ed21020aac454892901b625fa227c43d091a46648bb8017003e11fc27e80a505d20f8c935844f21020aac38788a90206449a387c405262d113e00f8eec85d3130447a4173887a1234777843b188a130400b80250c3201048cc82e9115e1d7c816817304f61b0c3d68809224e033425d84d5089e21649248565125e17344d24173887a005c012817312c10ba621e848d0e6e46fc3879177002e466430c843b188a009417487a904f605ce1438173019d1ea600b80410c3210f42468eef004a1b0c3d68809015610fc3d4896f019e159425d844e8f5317d400f94372c964a9a174c43d23321304816828526421ea43e882e90ebf10f48cc8109224d1cde24684fd08fe10f400f8017035a42f428880a509fa06b42608397133e1cdc2b689a48e1f08940ff84fd08fe007c00b836d04c20292260c7c3090e13043af843d087620146228ed7087e1c3c3e5867e900b1afc3af47cba23e10548c847c389821d7c23f843d08763b4c768843f2c3a2462387c4fd08fe007c00b80a3035606b42af856d0ad21c3a260c481091a130420888050f86005c23f801f09fa028c24684810ebe10f435f867f1dde06ac0d6843f217a157c288856d0e1d1f0e3af8481091a130421e84150d7e4662260c43d0982449a3d3c4fd04ba1e9a3afc75f0f4f11fc27e801f002e02923afc4fd0ebe09743c9c43b0f4d1d7e21e843b0ebe1e4c20a965e8f4f1e9c240848723b51e9e21e843b23aa12348f24793887a44b421d848122491d7e21e843b23791cde21d844128cd1c3e21e843b1356085c4d746a58c263f4a33fc43b0cfe120424391b88cff10f421d91bf091a46da318c2870d85189e20695448c43591c48c40c3815e0a1406144fd887610f427e85d70d7e596a2ebc4890926123c8e744fd89fa1afc21e843b0bae185624084871f3d175e7ce850f891a3e9a27ec43d0876596a261c40d243910fe21f84410bae17642cd44c1887a130435f912c8983130423f84850d7e3e0c2f685f52216199c35d825b04aa1ad489c90ef21f244f4308804100da3a447e944c188761afc89244bd87125852234d2130e9d111e1f0842c86af0fd420d43438c261e9a18ec341055a08a2043c0f9010d0b5e917930f28be08b2115c60d0cb90866309885d257619e4101872b05fe1baa10bc4ff0f86538a108c6e52c99067ea6a95568317188c39b937882e7135c8f0415b8c2208aa092c125219614cc89541258a6214bc86741138226425428790988227144c288912081c3148ca7d852481030104226403b80aa00046aa91c88003000401d862d1aa60f341dd80e10076044c000821b064a45ec55b8217094a128c24b80810076128c2528ab7042e049438c87210d6e3c4c69e865526d502066e78ebd1a623ae480086551cde02046c5413f9d9e04963908f148227000401d862d0b0a164c08980b10a4a3c7c27990e0822700ec33f84a30226211c75e4113807619fc2518875063903866ee8468815b1c8476040818ee6595c6d8406385524d9201dc0ad00c600ec0408eef043234f2040c19f1a7212a435a82d71ded00ee03180ad00763bbc05689928077067c03180e11e163b5c01a803b0c2210f410b8001079a0f0c0fb8e9f10c235dc0268125027e357432b93e501021dec169886f25360ce43159343022614b40b98f0f038a380402e815b27b635a209fcebd1d3e3c2c73d863d055a069497c412580c6067c74f80e11e163b5c6c083571e1e39ec02f81291d961eca070c063033e0842031c0e100c63b7c35b8eea80c7038403180ad024a04fc7fc4125824a04fe10c8d450d6e3542092cd81015a39aa031c0e100c602b45fb8ef680c7038401d8607024a3604031871b1e55018e394864f0d560aa41ab821710da017c0314125887a0384394872703ee049431886030c5621d2092c03b0c0e085c092803b0c0e085c09f865d10ae1de410b80351ad2208c25e81a51b7a023c2609474827f10f4394872703ee3a9c3278d690c0618ac75540e18076181c10b8633027e0d0c223818b1d2e34b4749803501c2197494688570ef21c6c4118dbd1d56130600081f70c5645ec30a44bd80023ad4764882322f6373a070c6330c0e085c070418b888e0d0c10b8d2d06ae062c7364447815a3a6a1a1c0ad04323a6a16bc0470d3e085c00083cd0b1a0f0c527924d014a39dc6d382d700e20adc6498a2503ba036c5e0421980020d0a09fc001027e0d0c09f86330076181c10b81f7043234d432e8851245e111c739877b0c564cc2223c2ad0e150d5e000858d0b26195c9f280811e460d5c9e042198432085c32d940510aa1f44429928d027e18cc01d869f0c0e00042c287250b26111cb309439097a34648bd85210ce630dc61686770d8213dc17184110eb5086610b940510a64a3400082191046143c68c917b1a9112f615482ad1aba34a210cc7250002085c01d940510aa1f44429928d006a36a409f82190216040426084bd10a210cc31986690c0e02b426184fc8c2b1dec6e344fd879a0f0c615869f0d46) (ReplayFast.packedGroup 6 0x1dec76780011cd2018c6a880330c3a187c79b8eeb00121eb44048d6886cb005c21481f900c63b3c0008e690e520f3439383bb07920d9478a864b0c06187430f861b2c223cdc4d38f271d620a7c1838287189d0d9623284290e4e16341e183c90b2614ec9a683648a7710a41af8a4a88530ce476780011cd2018c6a883c307923a3c1b1836110ca3c0c9db87b90ef236e2031cecf079a16341e183c90b263ac4031806f00e601d40388dbb059a3a3c7818e0d06c20aac19f89191e76154c29d8c8480c7018c747939f0e4e16342c98429269a1522214cf03063a10a4767870d0c8110a62c683c31b050c7600b81f90e521c9c24384811e2a3bac325861f0c05018e76780631c1a0c747818845249e1ecc95d891e863b0f0c1e4822506c21ef4706822500023b3c2c685931e761534299938304c2522a031cecf00c6219432040639d9e3ac403187b3257608941dd83c308520f347818913063a3ccc16782ad123e322420a8e3c923f0004734848709023c54775833d11ba36241028f26923300043938bff27d24ed2489cecf0c831c6479d431d8c9a25ec24380918d6a3c52031c72900c63c0c0368d6d025202441548f3327e23cea031c8651e7619041a0831d0452018c7994909808a01c40d380a2920719344bd48f589fe1482475ce3f24323a123d1c01705460a7c05a87a284330a1c10c48e7850a343a45cc8b9166d08ee00b823b00ad233e6728cb5100a33fa45ccaf503d22caa33fcaf503c6299a00bc67f1232005cb0e48b38e9e4854977443d8712309221dc36d057d005e33f8919002e10ec49988cf117210f427989030baa20fc90996350de622cc2a7875f02da23d2459c0170cfe2464b1a88cf11ce23ac45996671351240e33f8947123123d621d86f9125923ae00b867f123210ec499951291cf10ec37b893488830b7c15c443b887622e421e84410ab61f0c48948d9881605941c49488919f005c33f89931231005e00b88f4913f103494f45ff87aa17fa3afd2172426481c3af95108bff0dec20d45fb81ae240a2fac40311b117b68399591235d0ade202927a804b0adc838401fa3fe45fc15691b0802f227c1f185f5003e17fc45c80171282254438292a7004a101c69f926b24d2265447588cf123d0ade8b682b7235900962fa85fb128217fc2f695a3003e2544953889f04f619fc48c8411004a10f44d788e71cc62424829904b2cb241624a8c8b92c96227a4a0c8b9113e0f8c01285f5003e101493d894128f64f1a4a0c89f117224be1f1953a923f227c13d8411004a10f48f691ff22fe59648d8490981ae00944738903a1ea398a470c5bb0ba922e633f88b91231005e44f80170d2658943aa964f134a0f8c9a783250155227e33f8919113e22e246cc3852911233e4a086d712a1227e467867f123226bc44f88e111b216f4481891f0b46175441f921727fa2422481c67f123216f42158755133e239c6e48902919f34fc33f89190ab6244a1d8c1bd08020ec2466c6bf296523260d5854e918b4beca3d48b98ade22e2457c3ff0d460374415484789064e1a3d4c3cd141114d61c693b089db49c49754025804a10ee33f8918875b0e34a1b402983ce3a12012c029004a251c34f83ad08024b840f381e9115d0eb6014843d075a10ec4ad954d0b9e583221dc029132625ba1d6c5bb005200944a3869f2c5e4b842ea899b125e0eb41fd883f1082264490988250e92267425784ed09d21f5406b85351e422682014c02907c210ea3d3c3e1108d00a634f80250d6e1ad401489470b76175441f92130e92188638a91348053009434f87a900521e9c46488c480531ea435b85ed0bfe02ac310839f08760f94375802888771adc2fd85f529821aaa014c0ab0052005c21d83b3267e149c46646218ba21884aa688ce8f531ac435a86b717821ea4b2795350b6656e2616d35926891ea62f685ff0dd602ac1c68c2d0f52247a616c5f50bfe1c145fbd1f50e2a48025e0c8f5132707c444f48c9919216841fa899325c12ade1fd92e0941f3e945078fac944b0f8c9354a198c1601049c3402589e60092507c4831f65265637c89949413000414f4a0580020f341dd829e935f227c0f388d89357052490c89649087207442149a587d61d04349959f2b71267e3c48ca0932707bc45c48cd8ade159c466497fa99221024b7c55b134124ce2dc85bd126525862d88528928f168448148cf8ade156c46748b1800222c2494c40b02ca52223a0c3eb0d261d0240ac3eb24751f6e40a96391f350ea61be86d707b2221c3ed8885075237ea47dc26d01be3aca475c5ed0bfe1bac37788a98b6621b63aa86932a692186938922090b31a4c6e84855872202aa402c3f51009211e1c29470902b3e5c2458491236d202e8878f7509164442403c4851ef520161ea932926751f2e1ec92548f87173cae347a98dae23aa3d3c1ef11e91e4e38188c68ebf0514379854e8e6f100c9a2467f89ee0092082c67f020a042c809467f9f2604247a544fd81f603fc7a544c19ec204147e6443f8b96152a174c3f92545009647d84c105d200943d393b0804b0094240843b090e130476b843d188a10fc3c944c18ada2462227c40723f105ce8cd914b051a403a012c4fd004a11fc2f685f50cce095412d86b50d761afc0b984c1087a10ec8af965f23d247ac8ba82870c620ab450c4173804a))) (q (ReplayFast.packedGroup 6 0x152c7148ddb0fc604542408ed70c22528c73d838f24ea1c1c78941f580de000472a80a9263e028c1288d770022012473d82851dae190c036866e80173a7c0fa8dab1dde03dc69e858d0786164c00581ab2b5a38042a589f91c51002e74f81f51b5603dc69e80011caa0f341dd83c30152094473d82cd0556002c038931f1aee0a74770400b9b5616341e18e0103ba002c4f641f583ea36aa061c08100c6002407b8d3d05ce36ac0618e9f03eb040c71440c38102018c00480f71a7a0b9c6d583471e160f341e18e9f273e0b3c2a98e7b018607d451087bd0df23c4a061ce9f0c7a35f43d98781000239546bb803901850b9e2c68593066e194ca20854d03560b9c23d40f79d3e03dc4a48f13273e3bbc0008e55006651a46d9414d9aee0c8478340f79cf6020c00082631caa00cc1e683c31c52042c35b82cf1e160ab407b857118050206031800900020c0c040814d0106098c24986b7079a0f0c1678c0306d614ec741436b855a38bc0858a068507017c9fb414d829a0024031830301020d1c14183cd07860b3c00083bb1a52098c6a282ad0d7a0a7c1b58bee8507002404083030b1a164ca57828303563202141c3cd07860d1c167847b00ea4c7c00082831c2a356c7088d9309ba04fa141c07500020f341dd858d07864c7c14e847b243a0a0c3ac93490d7a01ac4e84283879a0eec000829d05061af4035447b80ea4e2a141c67f166d07d603a86a1071e4c7a0a6c0090606053423d808103ea121c69c8eff0d6e165c7128e77079a16341e18593059e3bdc1568bef05061c1c2b88aa50356152a141c58d07860d641c5838f03b2310455281e1176507d60048303029a11ec040903700020f341e18283090e394430685970d6e1af41678ef71de619a415689550df21bd40fa45978002394414386bd1de511ee1dd86bd0f510a0e2438e76829b0c0c040800900020f341dd858d0786053423d86050506390470a966500e206ac98f829d0b2e358a302c001079a0eec2c683c31ca23894b32807103564c7c14e8d730b2f0a140848a1688f734a469c82838dee1be49f0414d800205346948d251a9a34e4306897b1a8e40aa0a6c001029a11ec141860d0c16181c72688dd1cb111ee00087270b1a0f0c7208e152cca01c40d58359263e49cc6b190c51d050a0e00085970b1a16142c98283287625ec6a3864d1cb90a0e393858d07860a0c712966500e206ac1ac931f24e635cc8628ef6850716341e1897b1a8e17dc3268e2f2cca249403881ab0506028c6bf80112b3a4c820a6c0011d16399477f806d0c1a4b7435b8f2e81030c0c23d939f0c0a307c4a48d4d000234942c683c31a4259944928355289235148628d11029a02041908d34829b00041e683bb053e0dac0a6460589261814181810b13b518164a4870c88f725242c683c30c22181423d863f2cca1c3638a8e388c8b1adc169460584a21902181c063060618147364641835602a2308c25100e6528a302c9490e2a3aba181c001044a190413186110c8234b4019805f0c6e3434302836d0b1a0f0c70c8493034259940468a9d0e2a05140d483031b95190632084870e2a3a6ca578eae8c8319042c683c31c32249403780a3008a372c0cb8a708c8316341e181ab1add18460008e448c0b00043068e448aa70abc26e8d9888f716342c994230a9a11ea26ec5970b1a16142c982ab2add10a631a822a86d7000469282871a8101ae000836b00d639621b5c287050a35ea1b2c02f079d0c7600083cd07760a7419087a885cf0f341e1940f059e195c9a84283802e010c1e48593016a51e405140819a8a000469280410c161ca43928633280a286442984bb251a4aec04086c3040e09ec34e86230db23522048c61100820a1cab4406b8516357a031c6bf00130a0c78a8063001216342c9806b05ce4d2c048406b80c616342c985491e760d9403582831e2a018c78180090852383479d83c30792122418e8d511d1e0dac12e8349184110a603582831e2a018c781800921fe3a3c37c93b70f664aec244891f1aa10d961418f150a5a231c048c7270c8e1c0a035c06b0a5a02447478605118d02461418f1500d6024479986450a5a1c9c3c9409181221a7c11283cd07863ac416784dc8123005c34f822505063c5439483cd0e4e0f0c75882cf055a25e4624406b85063c540318f0300120d940488f330c7601ac40b87bb08523a3c03681291d6114ee3518c2a885316342c9842880d7470c2368e8f00d643fc706409185060242214d0ff1292154a1b2c2831e2a018c7818009185e094c7478eb100da470c40b87bb02521ad4799428386ca00244a48e8f00c63c0c2148f33090e0004734860d050510a60318f030e4e16342c984291d1e4d341b2442986ca121c48142839a8e3ac20a6c6f918ad04fe07e88e680c7018c79d858d07860f242c9813f1dd60534706854d0a6611ec747836b0692332c246848f1e2a0a0c6a8414d80c63cec38a94931e2904fe031813f0c9205321b2c7151e7505360a68f3a827f018c79d813f029b1c5478a413f8e521c9c30f814d255d018e2c683c310ca360c0318f150ca650b4394872700ea05346a8861f091e3baa031c65300c611e46a8406390ca383400480011cd200cc02e8191092602343b9922f12921ef4747833926f900260048ecf027e0b9c3204009827e10a40fc83651e06) (q (ReplayFast.packedGroup 6 0x499410087a5257648bc42993b7221e219423f866501ee4442100c039040a0804986911305fe185c39e9116844f07dc0e590e703f243cc49d81fd06720aa42048c6706c6089c3d992bb040a24cc8894227a76e08a4113910f0c6e431c432911109423dd2499c1f903f6518c35682ce8397072c46f4787876243ac142910287630a3414590e484bf1a4447f41cb83960db412f430191aa036c482425f83f2005400e81f711b6097c3c3946283970db40fc81fd12ae235418081cb26e60d9c47186f3282d072e46d81f903fa255c46a81f7028a05b448785c303960cb40d395e683970f8447883f305be582c0e5430191b60db40fc81fd12ae23a4499809f11ee0c040b6855f121d0c061ed88d506da07e40fe81f726e655dc47180d904da412418083b09267236c1b695e6925b263436c89ac924b1b544c5491f9ca6259a48cc2ed2ad9244e04c820d04bd21a6372886892071be45204515800619cc28a48eb8c2a3e72473c2d3297a164a3d4c001079a1ea414e86af0aa5231e00c800f01992286203953290eb361c0e5486f826a486a404d1190e2a44423dec3f305ba3c0479647ab881a4e6a343c2770d0d1c3633b870c8f2734dc3f9478387aa47c23bdc2d910e1187630e92908ebb4ff43cc84208e1b0f64a80841c8deb149445085208d3b173426c46838d465332340c1e511d519fe0f089aa8cdf485c977466b8136025401540c585160312326c0b50096005a31fc48f2885050e326928f0cd6050a29dc53b0cd61b6c34e4611807a1974a1c885302465252158c05b0561002e0c3800a8c1301ec23b427da8124c9c13e408780b600bc04346058b9650ba00bc017243d180e00b95fe8b33005c75d4597802e52120b1c01702c5164e00b8edc8b1b005c75b4585802e3b922a9c01710dd153600b8a508a77005c3c144dd802e545a25fc0171b9911ee00b955088df005c95043c9802e1a021b5c0170d050d1e00b954e863b005c9a0430b802e4caa184c01725d9050e00b814285cf005c301402b802e00aa103c25928a907d631b805f006607d4116820706f20232103c60d292e1dd20fac05f0c1a00cc3d987b925761de4103837f0119053695785f1097103de31b822a80d748f45b7406380921172005c03300ba0232004c00900c6002c03587270b1a164c9a69000815b045c0d380450b3101ae9cf800980c6196c005800900020f341dd83c900d60994056814d03ea03dc2498d251a92123469a8629138e1af443e832d1a32350468882a5060a0a345f841f5892634c20a6c4931a5103de00083c907761b4c197865b04ca0f0c2498d25060e121c0a68d3910ca0d8468e833f181d02b6031800b000201ac392800907760f24800887501ee02b20ccd2711a2d03de4e3832d26ed02b639080011c923a4c6988e6f1d6a18dc02f846f01223b1435780ac80d7002c00080630cb60984004830900d614ac03883c30776109c17380f70e42066207bc00107920eec19683c30b0a1c942c98c1b18220d8c0fa80f685cf0eec00083c900160cb41e1842700c60c2c1738c1086170ddc0ccce93091a528c0cc406b87860eec21380010cb609842c683c906c20764035830b063a0d1c749431d863a0d1e00083cd07760f0c35b86bd059e0a7c5fa431d9cda0cfc6f9430b98362eac0f28a0280d70f0c1e483610002196c13083cd07761d746f48e191c2a387435086bd067e0a740358bf286130f0c005800100c6196c130858d07920c2429583612cca30746f48e15067e3872184c00b00020eec1e4832d18260b9e17380f6860716342c987bd1fb90b9e39385850e4a164c37586ed0c52148a0fac6ed26ee148a0a6cd4d1a620f0c1e4814d1a51020600b95e71891018e03180808333288c75a40f7800203dc7248e610612370a07bd315060e0c2c6e740c3800201ac7228d67051a3a8a053c64b04aa4f52040c00b0012029c040800107920eec1968e9f1d7a0f0c7148427082a2d3a040c0c3000202041308e551d7a3a7c1dd858d07860114714842701ee069cb328199050e59e20ccce291d3e10540fa82e7063a066476b42e79c522854081937b1b5507d674f80011caa0f341dd8d77053a0a140848a1481ef3a7c75e8e29082a0f0c1dd842700e6000472a83cd263e35dc14e82851655029e0008e551d7a030c040826105fe0c146ed80a71dae03dc0ccc481273e3bba07bc0450b1a0f0c7149665034e1bc2040c0c30002395475e858d078603dc76b808103ea304c18281991bb507d607b8ed70102030c00083bb0b1a0f0c1e4832d033314ac52340f780023af41dd83c9014e591407b40a78002395418383051e1e271c6ed40818102120477740818186000472a8ebd1d3e0eec1e183c9014e02041828ddb0a5638049cf8e29084e39ec1b08608814f01d40008ebd1d3e0eec1e183c9065a011429580a71c0249a49cf8e291cf6308c30440818e4e0f0c1e4939f010239ec75e83c307923c4c0a6c363097d03de74f80011caa0c745f88287050a0532061c0c3000209a475e8e9f07760f0c6b58e29084e1eaa061c3c3079203dc9cf80c306c503de00082691d7a4f940618e7b1e260d0400082691d3e0f341e182250d6e3c2c167819881871c9c1e183c90103219432983610e09002e00480630102030c77780f71a7a16341e185931d3e002c03781f5030606ac0d695ad1c02) (ReplayFast.packedGroup 6 0x1acca31414f8b46590a076c057080e2352012c057080e235402b8425004a009c02b8403003a101c0bd8405004603b41f685f70c021c140a7895d115a230416d80d903be41320a7c1f9029e036439e82db12b222f40ef92a28e7b418c8388349208d053e0de88ab1146225c37c9324804b015c20188ed0c02015c20185f70e0a06f42e4873d080a0074011840701da0fb420881f9102622ac45186f906e60bb4ac3888b0fbe1d441a6834b0d3e053c79280249027180402b84030bee1c1439e8405003a008c20380ed019e0364409884705b6562449d48478df241c2409c5ef0c0225c437586f905b646c239ec057080a260c20295891279109620288e2820b1a8c06f952681a71a7c2f682af055a4192067c0cf00ae1b4c1d987550e8616cc47486d91215033e02b88d3080e100c20280cf0dae23a2067c98d127226644c183db037a1724061c26d0fdd015e00a802300ae034c0048105018613cc067410580ae0eec71640f78eb210b2069c0d30bde180402b87250dd6234c79b875901a6015c392893b12e200244ac896d0b4616ec332888728c621e41c5921329722572069d21111b5025e1c8946280af025c00a8023003a07ec0fe83e507a2015cb1280d2812f17bc3008105012e109446f884707c22494375801503ee008c07b873d002a007440980a3094a149a492c097084a211c1f0873d11be04142f786010dd6249c40989250a4d249e2f786010dd600540fb802301ef032c07b4925884a0e5c04b801d2945211e0fd81fd123e0f4239ec015004e06b409c4425924e236a07bc0f7051a0a2c8a940f79ffe0a1c80a4097820a109449280ab07c2025c07b85ef0c0207dc375893b032b46cc1439168812f17bc00a80270c0207dc04b933f0dd6211c469873d032a428c14390ae832b24ac14390ef032a3e22495d10b032a3e52423c1f72366211c8b44925885a109608281fb03fa10941e888db084a109c49281bf002a0074013809707164cfc0bd9303116924960fb8e0f1c2e211e14388de884b1094af388da902724b436b8924820b041444d4247a2b2461c142901c820b041446d8247002a008c06581f903ee098c35d8812812f07e40fb8096848f236c00a80230196091c409c1f71fda18463c388de848f005400e88130d7613cc051839728c5041600a8023019607e400e802703ee091c42381052026453c8b580fb20de24ac8c986191262468431b88db28c60e5c99f80a3116a42b423f861092630054254924d04ba1afc055492b802a007425294a301460e5c493c0ab0d7e518a423c0150046032c409884701f612ec2fb81f903f600740fb80230d761ac426884f3059e4abc078906b20d24184831906d0c86120c50c4847897617dc0fc801d03ee3fd480186bb09a213cc808900d255e183431b8041108e403a123c0150046032c0848103048e204c2fb81f903f600740fb80230d761ac426884f3059e4abc0788fc31f963f247e08fc71f9e1834aaf42478212249c0fc8109200e07ec16782472071249e35b903c92471b5c48d491f802a007401180cb00ad230e34d83eb1759068e0cb81a103463db245fc197034206347b445dd87c600540fd81f7004617745d648a78fe6172cadb480383d623c227ec1cb11a9130627e84c08fcb17dc00e84f7255d1ede2fb801d25991e2e1fa94dd247e17fa20bc8df018223fa1c1c14515e1072e47881e5113507262d284af0bc10436086837106de230a086c8bf06ea262207ac1f9002a00740fe81f7004603d40e5891f07061b4c20b87b706c2043419980cb034e3f940e480a28a3f0a1c7f141c98cca1c747f5410d923e147c3db81fd03f20d8c07a841701062564086954d28390436a2b892b03fa25cc491826d07fa0b6c08681c90f151ede28f841701060e0c369891f01ea07dc201840b081258cc4c4892b124625cc4ac82df27f63a1228fc383123e03d400a81f70046032c7ef83071fc9105e0e5891f2bcd0e0e07a83830806102c204957703f2005401180cb1fc23efc4538fe2870703d400a8023124e032c6ac81fb0c0217bc6ad83390396247c0fe81f906c60d841e894131fca3f840fb8fdf0a3e3f54182819d116a05b490281b906d23fa49db87b30f6e4aec3f28d85082e0e0a28fc50b0652147c3788fe7034e010430c8f41091e200c9df492781ea005401180cb1fdd248e49580d912e5229e45382ab12ed247e00a802301ea072c1c580cb0755234e4ac86d712e11cf645f86d711a50eae46f841711e1072e49d80f503f607f40e58d5b1ab21cf44a2840307a20f941f083aa8e7b03d40e5841785be3f8a1d5c93f129e17bc30086eb0dae3fba0e5c0150046032a07bc93f0dae253a07ac41703960714abb80f711c60b6c07a43018bfa17dc3559577120a0c0492b88e28397105c07b81cb003a008c078873d2a9a241447183ab01ba413a39ec9271b4224c220bc40901ee07e40fd81f70f0e1ac416743ab91b6243c1c5838711e2089e40288e884033bd420f40f7839624ec07b8387071625644af8201044e0eaca2b4227839624ec07b838b12be0e1c4ac83d512a6229c1f884170fe6485c11383abaa9a20144b5422792be254c1f8891f1245080620584091246254c45380d9075503de0e5822712a603dc20589232aee036482740f783f2072c87981f721ce386c70e893b0bde07f419c836306c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14dc9178d790e16417415480b501e201dc86782d70166023229bc60d0a6d14e6306864309ca14de428865c89cb48bc9c2940920b9064e272819321351396321806d015a1ecc407822d1b3a470a0e4d12b039209742a78125185d072686786191c6a44644229335067e1ecc9f0928d257614dc29c84e51ae218c499081c885070a0c99383c68f6f1c7488c47878e4244623b5c19b0322426c32690ce8e7b0e34383472f864a3382391cb0b29ba2c122c2c2d90b091c262dd95128df706fc920461589121852374c6070cf51b8e02f94028d130dc49dd466f80e6597230dc0012391184600093968c0300046d642ef80020bba28ac0bf0a2917f61f1946a8bf716ac47a421187d208420aac1a902a9090e2e4824286030efc18045f78d1237fa2f7c49f2851177e1b986e28b7f411476c454d9baa153219dc7fb0675166620495b48a7b16fc29e458587e21f0228fc22529150c6e098831a8a070ef4b1344fd83d25722212c61b2b05105e1bb922c852f000414b440f8b7e3eda148c3df052100e601c949a863f000418f43cd820657721d8d52f2b350eae1ca8bec86030f342c242a58806282a146c5a11632097e2799618844f0fcc22041fd8b462c8a0fdc5030a450476337883e81970dcc06540f58eb24db2069c0d321120aac8be40158e4a55fa002c0150009033e1ea80cf12c9032e1768ab2812f00e4754930c804b17ec07a401d80d204a489d938f225d005644d8227004a007400a40238b724ba200ec91503e223c200ac227002a07dc011811d0396032c00e84170755007608e81f70396005401180cb05521cac2fb81f9003a12ec34881fb1fc23fb404b85df10b613cc91792af1ada3fa20fdc1f70c21072e1f58858823b005401181cb023a241406e88e2823b047400e802303f6105c0788fbe83f704742fe85f7003a07dc011869101e2415c8248fbf051a1aac4a9925712cd04760fd81f707d61a4c15240f5a0964164156904c804b16bc3a98227004a349c27e4025844e53d40fe81f701ea047418083b1004a0e747f288df2bc6030412f4301a9ea03d43a985af07664a3c0fc8015003a07dc27b86bb0146098c45d8945074238aa08ec2270ea616bc08e840f0e861cfc0fc81fb003a008c35882cf01e2076c180440f844e04741d887530bde180437783cb28ae0c021d8d4f50e4a00540fd801d00460fa448f8598823b53d407a87530b5e1c942fe81f9003a008c1d9928f0e8610c425c811d081a03bc1b1c6b105a104761e0801d004603c420794452a8e17341e5811c844f07f40fd81f707ca0a7400f41fd802a008c0e5c0cb118603320cad50b0fe50436909963481db05e4ac940e58d6a098a002c005116a03942b1890e81cb0fd4072891b000a22d41c083d90822172c07684ff021a106c3f992131a6e23540ca81792b261bcc3a685c512090656208891b000a22d408683d907ea0e0420d87f3242623b4a5d8904821b200c44d40ed800a22d42b5890a81cb001445a856f1229033e3f992172426009a002c0ed11da033c37c8004819f03b42fb86010e090016072810d01da23b41bb891b07de060c20881fd03ee456c0ca82ff019e142c27f813506660cb485b86d307ce001446f87911066072c62985a32bd6370414387ca8397142c29685f7003a24542b9886b0c09033e48d85ef0c02242c37480ce81cb03b44768377021a17dc3008709121e1bec8e684110eb6039488c41958bde180437588e91246472a086c91b01da23b41ec8195121e04343fc8e8d0fe504360ca890f021a039607688ed121e1bec2fb86010e120ddc48d83d9113656ec3f284f709ea042447b80e5120a119c818419581da23b41bb891b07de0f642088195028a059c46a82270aea072c43a432faa0a20320cac91b032a24542d18226832b246c2fb85ef003a18042e582270b4e16a40ca890b11fe1bac09a84ff29c6539c9574227844e0e5446d422781da23b41bb891b07de0f6420888e91246221c3e588850ffa1fe40e5889b11aa0b74aa2840d11c503b6076838f11b506562e5859d0b4e242ca7187b711e903b648d819511aa03b4487816d03f207f49b988e30d02226a0cac0ed2a9a243a076c0ed11aa535408640ed8822072c0768389044d04362ad891481db14b42fb85ef003a180407686eb11d20df4491929b238214bc38191ca81db14b40768555121503b62fb81f90c0207f40fb8135065a0ecc3818362819f1b548e540c38f0e3fb404bc3b10a3e3f7a02bc5a31785009e3e294ed244100960868987131e0dec460401f8c02015c20185f70e0a009400f8405080e0fb40fc801d004e025c1c8839302f6030c49085c9127a22ec37c814721aa0aac15695248187248445d86f9028e435a04bc8db03ee015c1d9801f03fa0cb419786d3004a101c1f685ef0c02025c32d951b0dd204d446a85c90df21d34446876b0e460de445a402580ae100c476401f80ae100c00f8943004a015c00f8405080e24f4490893b127e06f42e483df0185007e02b8403080a007c4ba895d01da009439580cf0bde180437581950eb2265c0a78879242e00a4456419587be07e40fb91b32302065415688610e5d007e012872b019e015c20284030bee17bc30087050dd6007c4b983730df2472c2119200803f17bc30080250e561bac06780570c02100c2fb870503f21be4900801f0846) (ReplayFast.packedGroup 6 0xf6005803b226600cc8768293223212644e3871f227d00ce01d9133006644ac07180ae806700ec899848900c200cc01e90cf032202343ba877325764c3c364863b2276442435686a5000d00f610190f7001600ec89990ff223200f489f84a3138d00f630b80331b720c1c8fe403b80160154062847f0016134c2688ff1000e00ec8768aad0306064409f90ce807700f401d90f6807b031423f800b0c6e00f408a87750ee64aec98780b308a2125c26984d122563fc400386c9040a433c0aa90ec830b080c876413f80a6114497b4115818a11fc88486e31fe2134c059c00b00ab165402a403da212031423f91190cb6020c005813f1fe202cc062847f022a44ac0309425007902ce87b826703ea43b48bd80b2827f446400584d30b2a02ca058c24b0161045624b80c58016271c02a40af840643da005c00b2211025e9cf90f680cf03c40e8962c806f025c3c3400b822a44cc01b800b21da019c04bc42f00a9019e3c3913280ab1c6c89f4037801643b401b905d022a44cc84d8f810062019c057912b092643dc7c09133012e0154327913a815f3e0408a91330916019c87b805f213600c400590ed006e417402a913b0d62001c0578dc480ab18dc02f8055055a4b741e786071fe2001c26d829b26cd02be42b87792819025e24b833680cf0454899800b007b43b401dc0550e361c8489f911904961cba005c03720ba0454899909b007a00ec005800700ce214c95d913710763fc413d804f09b64d9a033cf812266019c04b912a80cf007487b91330cae02bc358806680173e0400e90f7226600f40ff86a50f5a4aec3bc8853012e44ac32b80af0456002c31990cf22760ad46da9448815f11fc19b4097891610a201dc01d21ee44cc01d92bb10a6025c057912a812f01e4153403ba26e20ec3528ff104f6001c26d9394806f00ec01b84a51f0100de01d847f006e43b400e90f7022a44cc84d803d00b60ac4a1280970eea1de47f880072576215c31284db1cbe20ec0c2827b227e14ec033d13b0c6608aa01dc03721da007487b909b007a00ec00386a52576214c08a913300ce02be31a84870455025e08a9133006e43b484d803d0d4a1eb43bc8493056100ee01b90ed003a43dc08a9133213600f401d82af22761944154860d0c4a0c847f880fd015e44dc14280970f5a12ec3bc845f001e012412292a71f0209a43e98355219d00ee01d8f81020203140038321027e3fc2062c6a5050e2fe201dc13f00763fc2033d39f225500ee024801d21ee21f47eb8629039100de84d862d007600dc0188ff11f02129443e403b8c5a015408a91331c6e063c7c080c5049a01cc01d88b122561944033913b09ce293c23f94351a5e20447f893f912d2355c00340c5831e3e043168115226643dca0487b30f02129446e92bd10fa001c25d8ff101fa02bc062418f822a44cc84d819b1c6e09f487b818f2256186c1258786831f063c23f81010f2a4e4c170418f84fa43dc08092bd273e44ac3ca84d1000d045684d825520ba442410c912b0932163c7c080310202038c87b801d21da01549628f1f00fe142c8678187022a063c3e991190eea09643c8940b12950866884825520ba426c19e84a31fe200dc16b8d4b257a3e0410c90ec85af0cf47f880af01fa12ec2688007018a1dfc43186b51aae44ea12ad09b04aa01dc037807b00f2433c7c0912b21ee00c422a4255a58a44ac884825521da0b8c7c08e370c2243dc84d819b0062017c244808d0ee648bc1e382d685c7015412d84a72499095684d820321ee0cf4a0f84a31fe244ac10c8f8104aa01249264219833612245568d8e8407007488441c9a23202ce38e913e8073069c84d401d81663e0401c912b0392448c2c791330c1a17bc46e913b000e0ab41438669003a4174a0487b30f6a217495d87d10cf619e4352820305c616a401e83a8803b02cc7c08039225617bc89d81c92246237400386690b1e012424d807503fe0894926833704c2028ca2085f30bce06b40d5855108be433c27f801d10ce08643d941c98392417402080b31f0200e4895941f0bde44cc89d844910764aec429848d2809112613d8287050a001c7f884d72729072602080b31f0207247f88065007244ac2f7913b02521ecc95d86a50d86001c13d84d701a1072603280b31f0200e489593050f4a48bc09481938bde44ea059c449226602cc8918033007244ac0c981c8889302cc891861900be18dc248809125ba0b8600382838d6244ea059c05f007244ac05991330c6e0a0c0949409227651cc82e428380661ecc91792bb0a6e44dc352847f1fe20c8400341c9a83e41720c9c2ab03261a9400381c90d7644ca0e4c63709221c2c91785368327017c3d2922f0252502489d86b5226502ce01c912b283e41742c7833d2b623fc4142844905ad00e603680b30072064c7c0848522460cf47f88285020e1ad4170913a832700e40c984812245064e059806d039100e6059806d00723e040c991230393237419e80071fe2081429c87a4832702cc01c8f81095211940e48193223209743204039816601b43b48ff10072041c3098283000e1ab489d4769806602cc19e91230c321da43d28801261a35c413d84bb01a11da60368539a45e04a416bc6b5227502ce89982d70c861da405942d7890e44ca059d133090e3fc4306864300da38d429c8f810066)) (q (ReplayFast.packedGroup 6 0x7521a8c40d031e07521a4c91706a213dc25f88f882af0d240ab435186a223cc27b88f90eb2548422944d18b5e1d5c2ed435189ea0d4448044c58b964e7223dc0090b35115623a84770bce003c22f44538ad22432219c45f0bf50d46219835108931734217435191ae22741fa81e506a2241a219c44911ae24740de8437087216a42e4857f103a1f543cd87e90ff610cc44e845308a9112627b88f90ae213dc22485cd116e23e423d84bf8abe244223dd54702ce4e7427f846f8a9611a63298336885f16bc21744498892243222ac7c5098a03f49c6445383ca2272224c4f70ad223e21a8c0db06a110be3a985da885317a425c440f809201d405143cf8022117a1e4c7f329f90aae1a6834f074e0aac20c43c788a61a2a1d4c2dd10e10dae3ac934486a310d421b85c7245607321a3d2170f421fcc44889650e3254421a1c3d917861c4c4b24309824206c2173c5cf29c50b8e107866304d10b860c781dc85af15bc56b42bda1b23e5215ac26f076a0bdc14f9263009a00aa158c2b123b612148f242b18922122c8ea42a78e462be214dc2490aee22ba149c5a911c10a4621b84390fa90a0e25781cd0f361e7c3f6878d0eda1314087848509d509f61bb837906e62b0a12dd10d2222120c88742558b9a064c0ec424f8b46532ca84424d87ea0f642d1841b0e321c7ca62963484930ffc35192e0848b1a5494242198b422382101c0c104da0b6c2be829083f30f5cb1841f784da0b6c15e41f58ff620842dd85a30ba9048e5a88a7102462e02002c0050c99074e002866a828700140a141d1800a1e8a0e4c005261506960028602832700142cb4163800a058a0c7c0050b250616002854c82b7001426e4155800a12fa09fc00508f5045e002846e822b00141e440e7800a0daa071c005068d031600288728167001418440b1800a0b9a015c005005502be257840e815b1a8c47d40978b6a4cda00fc3ff244d001600288f10bba007a047c2d904da0fc4047409188d21fca047c74f0d464892045c5a30841019e37c800a80b7485c01440558dee002a020c80d10f2484ca8a403fa98a536201ec37d0f9500e62068014806f083c6e8401d8b6a1d1a00bc64900fe4a6a005c0172266002c891848d221200dc7c0800b224600d401c88570ef20ac482e80172266214c9468da909764aec00e815b0c623fc4876803b809a4d1a00ec01d21ee00dc7c0800b224600d401c88570ef20ac482e8079002e44cc429928d1b52382c428930f03f2182c71a80070d6244ec319803b225635a444a913f2136188c01e81071fe24d0c3268248807b00e4429928d0016448c00b91330c16225484d80371f0200d442b87790562417495d801d21ee07e4047863f0ed644647f880b1260a43b201dc5a5006a01846d288cb0116138c26f84fb020e178201cc0172266002c89194052276007487b80371f021ac40038721223200e402d805d20ba433c1aa94488073005c899871b227e1c8488c801d21ee00dc7c0800b224636bc84d803921da18ac0584039806a0a1c1a1856b01cd00760059123002e44cc31b93ef006e3e040059123002e44cc00e90ed03ee017c4288857245e1de4a04800d0dc641743b58ff0806f005c8999109007243dc00e803721d900e601c8017226600ec31a849f225500ee01d800b2246005c899860b0cba002c89180172266182c429928d089a142c428930f0072127c895871b112a1b2489f909b219e069c05681170f5e43b201dc0172266002c891803f0082426c876824d22f644fc3db842f227e005c38d91328073005c899878700aa44ac033800b2246005c899803d000e00e48768091221100e602a912b00ce002c89180172266182c01c8f81015e44fc01d928d0cba215c3bc8e0b0a1600d4192954b012d02be01c8f810016448c765803a812f0cdc88482b120b9019e00b91330c6e025a02ac0172266002c891803906a23e0201dd10910a61dd4005912300723e0401a801722665014158913b20ba503c1a8912a80732c5c01c90f7007644ac8848017226618d40059123049a43b40488007007b1af48a1403b812e00e60059123002e44cc305803b000e442401c912b1a8e0a0a01cd109007a00e482e403d8016448c00b91330c16019496e8192807301d410190ed2212011c00b91330016448c305940f22764b74a02806910a6433c94688950072028a01dc20321da07dc00b91330c6e002c891860b0cba214c428928d245e056c7f8803b22561a8412b9109223250249e8905d219e1934411909a8077002c8918017226618dc305865d10a64a340ad8ff110a21394884403380ee019c3ee40178d7e450a005c0171f0200ec899800b278643da005d1090066002c01d9133002e3e04253803d0a5604942a790cf003a43b4149851f223100f601d9133002e3e0412d81848077005c7c084a5018900ce00b8f810b1e126c0629132802f00ec899803d219e005c895807f2589005e005803b226600cc8768293223238dc029803d219e180487b8117034a07dc71c848900aa417403b864d002e3fc405c802f0a1a4dc43b9852d245e4edc19c818103a614642518f1e80ab00cc876803b226638dc0058053007a433c30090f709120a4c88c81a5221235e4080948f0f7100f6005803b226600cc8768293223206940418145036e00f4895854f024a261487b824f1541) (q (ReplayFast.packedGroup 6 0x2c1c5a49603282d18660cf936d0c2f016c3aa819f93c6185c0cf864d16ed067e30b805b033e278c30d861929aa1d4c27a80d10ca2188e38396032081186e0cf94f500b518665bb81eb14f1185e0cf84f5033e278c02d94f50ca203443a98ff287930f24729419f9742278c311819e85df0bbc168419f833e15b42798b828bef497c0e5862b07d61a44931804d04de06fc19a840d19c2005451686cb02aa17dc058419f96ee278c30b819f0c49185e5bb83f50c36016c4f183eb0d26067c470962f107e1a7c90b8617039609bc931804d268e0b4c20686748c2f067c30b87130b761754b18883f1092186490987fd2c6a107c379960306da24a230bc19f0c2d188e0f88b768c330f545ac461796922c1c06c84fc833f16845c6405b9746016c31189e30c2e067c30c87228dc71be466246858812547a318c40506d5067e30b8623033e18663ac94b3163d067e4f1861916ee067c318864d83ca2c1a318cb1f160e55742e4853716d1067e30c861700b6278c31185cd29aa10340cf87ab0d3a076407481630c6204240858b1f2c0628b404c929b1f563d3c7dd84f70d7e013c30a8b828c63188c30b8619081a067ca6a86848c33278c389805a8c2f2e844f1862300b61c7430c86310c9a1cfc30b464d880a1b8a318cb3505b62d2230ccba10e3a188c30c952d07c618c230cc71d0c46278c3b4873f0c7e168c30c87c50f4222443268b488ed3289458f473f83ce2c1a397c6f918411c7602d89e30e261c74391cb7705be2cd238ecb770e3a2e842d18b95163e16e404583f525c220fc34f92132ab6580c3a6471d83e22e82389cb7705ba2d221e4d21707911c2e9ec888c80b7016c5d146a5918e4d0a316c6ed207d016e02d86230c5a1d649d8838d0e7a580c8da462d96ee188c02d89e30d4a0fd45ca8b070b8a036c0f2862d03991a961ec94d507ea2da45ca8377109652ea316d2192719016e5d0862d08221a94202805b0c46278c0f38b070dc749a45ac824f16d205941c6947b2a92159c1da80eb01d22e6c761802b0da304cc0d946c990421082346c663086e1a32316cba116ee278c0f8938d03e218b2362d5c51ce91a9602d8b771742278c0f38b490d4a2c1c203862307c649a4318d47b16b2093c5b4405b80b64bf45d086230c2f168c202926911c2185c420461384de1adc35e8e9d053e179c110429392fe1082033c4210f3251fa02dc623052618c40338ba10c46184c1c6839313c61cf4005805b0d15184e4f1861316921a9659a8da11729184e5a486950c25016e2d186a5110e093c43c805b17a51a965e6942b1949184e1f185a313c62c1c06c80291b2a1e6cb01871910f6100c8338c0d0c25019e4f186a5193e1b141c680668d8b101c6818da124de31d2352c6a513c51b0e37c8c588d4b2d2414d8b948d0b580c005463199e2168c3188c8e8c7f18fc5e380dd17c90a4e5bb82931742278c3428b8c8d171be46fa42938c461f245d089e3052603443288fe28527101c1f1947b24d21c1c00582930df2334a149c61710820a4a342c293107e485c5a48029160d19465c680c1166919062de8771005118ee06d863a8c472e8c53c862309ea194414b89e303d6190233dc5c524c119e639392d28ceb2c1c7298b948cd7082c906428381b60a0a328c651052e278c0f583d9172a2c7c2e283810a6e4984ac08b688ca3194414b4091812238fa328cb4913c607ac71f87f3242619363a78b948c832e344408b34852f29e45bb862309ea188c3ac89e3171a190458381df08022e5406d84df095e1fc45a4882b166a101434f83e30bfa09bc4a6935d1d2a01e493e80ef24c60a74008868f052e421a320c759080e4d145ca87f116690cd620681bf0d2a0f9c1378dd511323a2450280c902aa3ca4473413787ce0cd41058137269d18fe06c80db1935043e3e2943f021d18ee3b787c48b1f163c04545858182161231cc5a103f118b62d1862c830b0f9c0c2820b0d0a3742318c24919d118b63fd882108422e52312cb3503f30b7c0fc406780ce3362311c61b1741137e26f94de8c3715bc53c460f87221e12148c29107be10042d185d525c220fc4209217242621ec9fe8d172c861ccc36286390c1e19d44264619978e09245f2461790f6184e4438b588c23302c16d8bfa807b1b5c01e46038fae345a300c40d0f5607640ae818e8bdf056c15a45e181ae1c3a2eed58b25e1165e1fa83d70e9e0b6490545518b4615422c9c6a32c5d163e973824c8aff21242bec7fd29f9015e3f9887908361c7c02b4551a5324baa2a6c0f320bd14ee1788387134514e60aa8e948a6f0f64a5c92090ff114ae41f8d2a80cf1c1c03341f583ea4e3228fc62908b51266324849908e913a62d980b30e7d13761c29542897f14143684439816652421a4c7110e610a461488348886f026463b8093005510d62e7813f03b90a46148856d11f2168427989008523241c2ad89110b720a442ea883f104a137406b921309d210e421b874f0fd623940de92c911ad0a4614888f303e22272148c5b909d210d414881bd0a3d10d6274888b104e1d3c26e843511ca035c34f840505a60edca3d84be8a3f235c69f855b122114361ea87f889d315bc45b44e58baa210c97a44e3816a06c496080430055137e3b6888f0e9d10d621a84370b7213a226ec435086e136e2dc84ea897f5424477445382c6) (ReplayFast.packedGroup 6 0x275401ec03d061204341048b7315fa1d742d084f316e108262be85b90b9e06fc01e851309fe043418483c90e4a16cc2cd84ad09e62dc42d085d5107e484c412950904122d7a2bec10d16e5144e086827d8ace2dd2104cf2102f2035c41d82e6821b00f4184810d041209f4a7e87f30ff6485c4108e79084216842798b0084fb0f541be8b030b7a25943fd882110661752104cb5515f2599c2d084f316a504360df803d08fe0c2413d876b0412163c086872b07d616cc13e81670d26144c3d2874684fb201caa686bd0d7e1adc13e839d222a444488986690c6630c2086c4ff0b7217443ad88070f86314c23286530de6209c79080d7021a15dc275857d1059209e37993eb292257cc086c10d0841163e104876b0612163c2cf88268b1f0c242c7829b0ade2d1c2898a76821b043441f458fabd2209a104c76b0612163c5ae83eb0ace2d5c2d9829b167609bc34981cb0e8e082410687229077119426d476b807a1dac419c5a109e62e223b5c3090ed62d52415d54d137900f601e856d13b500f601e878f8ada2dba1e4cb4f16f61e3c5b9403d861200f41f9856d16fe0f245a8403d807a206a413c57f0841206e2b68afe8f5f15b45ee478fa96e4a24045462b8b462dea245c59f16e90b8606c8c8a807b00f427f85cf037e002418485d10f1e0b840b3846f18a60b9c79080d50de6194c20693eb0c56122a3c7c4ff0b9e06fc2d9859b07d61a4c2e784f9099617dc25a82a3077e39c2315c5b12ca213242cd42e18eb6201a01ec03d19bd0b563c8829b0f5d00f601e82e105aa144e1f5840d0bee072c3c2803b01a90b562e8803d05c20fac349830909f2497caa58513257e1bfc40d86ef01ae11bcaba946f0c56209c0a0935b05aa02fcae7836d0f1e202616e8b0e8a27552c0b38c530a9e141419b86ef01aa18ac9ac42e1807a0c242e888072a9a13e435f839d04fa497c95f8808807b337c18485130ba213e4170803c8ec71bcc3d64513aa9a144a170c1670d2a173c20680d508de1d8c41380c905c1209e96f82a088df059c2e7846f18a500e61378038903b15b4522403d8ada0fd401e8567196500f6af4856719f2325416e803c900f55341ce827d2235144e376813d073a09f484991170ade144c56386d715d9122eaf988070b76122a403d5f30f5b16ec8bc448b8baa1eb44be4483891620742418806903b449c2488f788917447488f848b1eed206e79087049027070476348118092014c0d8480b9016012412d479b8f36031c015480f82464272401c3f319d91fb62de92d08fd702e425c427d8fda09f43f547ed84fa1fb2400c39d22351fb61c0837d15811fae565837f19451fa66778cb10daa32b23f2c37918351f762b38a59116628aa3eac7d30ace28fa3e9c5bb180254223e8c3f5107e49dc42447c58f8a27f2272d5f114ae139452e47c5946222cc52e47c18b0622923dcc567149119c633880b08f6f0e1ca4447b58ace27da3d9c5670ade27123cdc79b00551aae35586c08f5f542463f47ad87fe5922170c40d05c11e9639285cf09fe564c17386db0b36194c38280b31e4212dc6f342b18562283a3d1c4572ca11e6e18e943c843358d4445889110f620845e18219084233f23ccd39f281e49ea3c8d509198110f60b6843c8f1b20fc90996128acb05ac2b247878ace339a3c2c69324c51e062b7856715c9005617b80148eff159c67d477188ca153a3b7c29b151d1dae2bf88e08ed312e42fc85f10e091cfe3328e988e6f0efc822831c8e47173c206921d03b205c40c746758ace2f62312c3932a350c26312867513ce17441848acf09c25624b004713a8f6275a33ac625061219d44ea85d1159e13841c9948d07c651ec93489d7077a0efca84888b10f6580410587131b191c76a6d89e08e271cb490646758c4a0c242e884e10cea2b3a365c16b29dd19d61f1947b0c9b093c4eb46258612079c2e884e1159e18941d68afb2a5a2be4215824f1615189618485d1159e13840f3862515ed17d60b685f48c4b079c1f186251616282c34987550e820efc14f94b301560c94104462583ce0f8ca3d8afb2a12222c43d85a3110e2be493483bf0c4a2c0434a829f04162bca312c1e709be2c0a30cc9ef049e27c22b2c1610055131e2b789b287ef0ff406f868286270c741e8430d80f600aa184d54d0b9e06fc184840d09b2551490e81d901d205c409f85d1043a50dc1f1826f062607b45368a7507ee0e7c18f830d24190fde1f1826f03a20834186c673053a02fc0648a730b420c3426343138ade26c2186d50b10350c26aa685cf0c320c2469f83e3080e07649088427028a0db418981ed14d229b41868a6a8627274c4eb89d5061b0bb41fb86f926ae5422184c619061207c46cd954d16be542444587d92a8a0efc1d9954702ce0c340d881b702420db41ca8b4f049e0bb45bd869305460a7c02581ff268e1934189430d83e2366c04f95ef0c4a15945ba43099b3655141df83b302ce1864aa689d72a12222c3ec89d906ee366c33a839513aa093c1ea82ed13ce1a4c14f81ff04ae0c2418646759b3606dc04f856d2bdd193636993de8c4b059c2e794e30c3752bc9ce42bb8d460aec3a74619abda34fcb0789ce82df185c02d819f07ca1a4c3a086250e6e1864931946b02de072a30cc6190c36278a312c61900b6067c30b83e513c64c8c9a284050c37)))) (q (q (ReplayFast.packedGroup 6 0x13e4a30811904ae028c150801b00e201d4269933f042d046627f95b109a6594494e81190de251b409c83d100360a5416a826284bf095c12f82a0841300a43aa838b072e0f8c18495e90d7a1afc31084f3013a082494a847304c608342bf80f32aea173c334457f889e15fa04ec09d04ae4d3a310c02908461af41f185d109f2518431080f30d5755d42e790450cd31cdc0e8462180520e5c184844f0c1915669c488c70ab1043e548878101b6043a306c57f0f02167c3c6457f952216f42ea883f242e15fa01dd28500760a7a21ac021002655d421a458d95260a8a2acd52302f5140e9b6802889cb06e42ca84aa88c7012423144b5a9261522238c07900de099a177c26f07c621fc94242e5a7023dac0ce8f7485c3070495942d5a52a4d842a742cb8b46168457142c781ba2f8a117c0d901ba2a3a10cca970c8229fa09fc6632af104a61ee8b7a807b1a3c2f485e7006e1aaa014c12913b20b1c27f822f025200f41f3830900521a5410c813f04de498c14f84d32ca20cac94e4219805212d41634029845e00f4163883702520c24af982190b7600a42ea4219858e13fc117803d07ce06fc2e782cb04de37542068e8902aa0bbc10c927a859704a4117803d058e20dcaf983092a9a0b2a014ce3d1c7620fc90b92132a1200a452f8b5e80532cfc0148afc859716ec60082d4858f04a413e413f81e604fc82f422f807a174433481290f7204a411784f319bd08be117826f025200f41f383090ba2581c9b1875b03961e14349820b118e4aa478b8a5f28ee0fb420685bb0baa20fc90b92130f22394c57e422f807a174433481290f7204a4184878705362cfa08ec11d084108562d98868827f04fc1708bd6827f036c06e8bbe825300f41f383090252523409f826f0f4638ec71e8a5f042a1a548858899227219ac14f87a5018e15642b282f321a200ac54d806f00ea074c527905f225a43e4117962e842b00f409f83090f4638f471d8a5f055204a4885876b058e0b942ac8215118e189c35282d12356195432f862100150856165803d061204a409f87a31c7a38ec52f82a922160f9c3b582e50ab204d416382ef0d2619cca4692c31fe6085439184e507e611c40ad85030dbe0cc41b68dc113cd11c689e847f221611c48968d2f09f913964fe83f52bc10b9617f827b0416199417290ef226a1f3c3068e5a859704fc3d1803d061238ec0948e3d14be52343ea42c78f460c2409f910b007a375471e8e3b055204a413d86a70d52163416582c720be43e427286ad226a4fd4a0444e5825204fc18487a31c7a00f471d8dd50b76055452f826f291a226433580bf0ab21f5409a86df0a4e110c4eb8537106e1392177c26f07ce226414f8f170d82231c10a82ee8f4b0f9c92347a3825200f42e8875b2c460f223b2c83f242e277c4e992ef13991d8e9a3873705451d2e09a94e88e7f191c9f547178fba1ed2334d6230eb515661d093072235144e2b78760827f0c24094813e84bf010c9a7420989561af487082a1009e4d3a09fd48d0412277a094c03d07ce04a434a813f04de0a7c105825e827f0c2401e813f025212d4b1184f30ada58a42dd851289cf1b9c3d1407f89fe152403f939c896b1744184803d0e961a542d884ff07ce06fc2e783350b3612d473883bf09960a8a094c03d027e588c285830904f61744094874b09ce0aa43ad8e3b0ed6442c52f847f0cd23e0c24f84a5095244b489291350c161d946ba90ef0e2a43e41058559001519a6080810720be1a947f944e7861200f409f96232be61d8c09480f30612174401e813f2c4657cc005875b0b7658bc3b5905f0baa20fc42487fd0cd244b43af84e7049a2fa2334c49d0c4104a601e813f09fe0f9c0df85cf025209bc6ea840d1d12055416982cf1e2e08660ad86550cae1522094c03d027e0c243b596232a9a57cc27f8129026a314c33487c282531744b11875b08fe55342e784ff0a5a1c5c379873f05ce44b49af90f900da470c40b87bb025244d438d821882531ad489e812922151cfe329849d27d644d438d91408e2f002c2a49295093e127439f913507421c5c88d476b8ba213e2334c65327d6125c29345138baa144c57b96671689163e5f1880d17d104fe01e83e7061213ac3b5813f0d2a163c137829f04162bcc14696668b1f1e342cf96670f4904fe3b584eb007a0c2434a83350cd21c943c6859f084220fc42492130ffa163c20f82dd161e082c9d594612c6a542490680c70de62cf41df813f0f6d1e3614d8b468cd357a42108841109221ec3fe86688ed713ac01e83e706121744b0384212cce210443d876b160a1d2c4068b0b0d261e940e5878504164aa452f878c8f4b092457b476b89d60c24b038421108221ec41f9213007a0f9c0df876b04de10346ea8e8902aa0b3c1698f170ce61a4c0ad958f047e58aa3b5c4eb0612581c21088490ffa210443d883f242600f41f386690e4a1a4c2c7841f05ba2c3c1059509269e2cf4a378f208b1f0f9c184836d0b1e0a6cb1a86f9167919a633486c58ace2e7a334ce3f17861b545a3458f9be2102c3628f208aff159c5828029168d15f62b38b468a2721243fe883f242e00a471f8b0a89d7159c5c9410d8ada2e1a01ec03d021a2762256c5b9095e13aa086c10d095a00f4184857f0b7252342ea44ad807a277a1e4c56713c108262c989d2821b) (q (ReplayFast.packedGroup 6 0x4a1414f804d2a76140a0ddc029055e1014137823d048a17bc01482af047a1a545028245080a09bc154803308220c2415b82e12a860cd47238e952686385c0dd851b1c26388c02c86430f990b86184802900660abc11e82b707c609bc34a829f140a09140648755080a1ecc1708e9508460b244a6861885c313fc0df85cf031e0f4417d82e11a12133a15bc3e304de1a5414f8a05048a0324202935d0e1e1acc306866f27ca50dc1cf8e470646000c7138d1f1c4636fc0188794847b00a4157803306120c7415b831f2a9a137420295ab098e2534778823d26860bba18fc353286d0ade01482af063a101413783e3056e550c18f86bd053d0ade01482af286e0c240148033055e10d401d86af056e0f8c272839e886b1d549ae869f0869140ead49476886b57c455b89d6863b000c28383b885c7274c45989de855f00a41578309006634fc2dd948d0eca175216ac09f0cca08ea157c2af0a0600a4019830905aa0b8c90781dd83ba131c4598a3d1a46270a171c2d50052101c21a85cf037e0f8c2279045084e3c44a37831d05c510b6420887b085a15344598a5d296e28d216ac2d5055f0abc1848033005222a42f684c70802144c3f645ed8b461f122a6ca31296e287a216c9ef296e27f2211c9fd1396348c52142d580520f8c16a8029080e1af421142af80520abc0198d3f06121c5a189d5d10d72512a157c0330f65097e09e909c83bb27b45108d23137105de203842280fb1bfcab0403da57a346c14f4033805200cca72803d09e6077412f803d006600a41f180a9294a1a5403e817683bb0774079803306125552069c0d30bd9097e01e869503ba03cc01483e300660c2405587ff053e095caaa41dd8066140a01ec02900660f8c2168403080e00f4184910b227a0774a5980f30ed6417c23f80fd02024a5c7f98f8321f21a843bb912c83bb00cc184910b00520f8c216840703ba03cc82f80fd02023fcc42f8f8283bb00f40198309227a442c01483e3085a101c055841104f6153415781011f060974128913521f218cc3d88d7c82f71dbc2a7403d805200cc01e936d01e5046633180b0807b00a4019803d296604620bbc0ab07c605ec616403d8d6a00cc01483e32a1e00a4019803d02331a7c184934507da0a34970403d806600a41f180ab007a1ac412f403d805200cc1f188550156156434f8309007a4e8c08c861310da3cc43a0411987c6173c203843503ba56940bb81190002083418946138ade0b2c97083ff156e10045de43adaa122b320b8d06d1f2203e48084033805200cc137840502e234fc1d68539048908ee1cb826683fb08f40fe823b07a11836137869904660554aa9879a875b00cc3068029075a05c2306c029006615640b8952d1a7e101413783e32a761834ad5931905de3a542bf82fd0bd6088611086af053d18361f1953b2a5a09bc2029477001e184a2f7d54d0a7105c60b8802900661a5494280c904de1014391853882e300a4019840504de15640b894372a9a483c1c583532b560bbc29cc6b71d290d4e9ae870f06a615fa26cc23f0f1905c601480330ab2101413783e3286e05c426c831f1d12375429c92c289b350dc20283e3073e136412586b7056d136613792c31ba21abc74a4171806600a4137844f02e21af478b41718b9e10140ec8171089e1364a1b826f07c60e7c0e886af09ca0ada01dc26f07c600ea2bfc40504de0f8c1e886af1409156600181530a0f19cc95444e584961af46e841fd85f208fc2f7410f8db22faa019c029061200cc0fe8d3f0eaa043a26ac0dd175d086608b81b883fb00cc01483e30d7a28140fe80f32aea51bc0df85cf080e0b5439b8e47084d07f6184803300521d5422781fd04310b8e18f829c843315bc10c42d5880e34fcaa6839f084d05ee0238393119208840b0c5eb24f1043e0fe810f0c822bca087cc070eba2ea203ec6a12bb20a82019c02907c60c240198427077e101c201807d0cca1af427982a30cd60a7c05f820d02c2020c04f84a5093e1564a19810f004204e20b0c02907c6109c18482672c120584272888882c300a41f18427080e100c2ac88c705a901f601483e30066109c1df807d04161af4906407d80fa00a4019830907c6109c1de83bf080e546c2e8816101061e4435e86bf09f20a8c06384d3017e05ec00d809300ea04e4087c217021d05ee079830901461e6ca9881170dda22220b0c07d005200cc18483e3084e101c201951b01e61744ad882e30d7e13e443e826701925824241962905aa53bc2bf801b0272561203ec02900660f8c21383bf080e100c07985d100fa1e44038930902c21e6c27c407d861200a401983e3084e101c20180f30ba256c417186bf09f221f426a82670192031c03e856502f64a9430685070a451e4610693d68f1b1c041b3476f8a0a1c12375c6eb0be6512a356c049008a148a355c07100ea538a334c56f0edd18869cf94af06cd11ce359826688470f8c2e7844f208a07640b8946f04130c740e8411984c659ac953409da0b6441c0808f7e806700a421183e30612174410486bd0d7e00cc279809d023203cca3786aa8233281427f839107160e5c1f1844f2b624aa4463855905aa098c1068295019a0f44010883d2b42479c3e0852480670e2c1cb83e3023203cc50281bf0b9e41140ec817103a20f140194119940a0f8c1c8838b072e) (ReplayFast.packedGroup 6 0xe449088a110e5a58ca013ca7b004e0444318875926da4d14201868315062a3c54386a30df244f4a0d800a8223009c53d8a730eb20442013ca7b004e07bc5378a7314ca07dc0ee83f504de556c4b1869f097d07dea7a8a7c83df19a453941dd94ea07bc536402794f607dc5398027155618240ee4027804e299a0f7c5c50a6d009e30483f507ae1c34a79819f03de0b7c4e589b525d6009c44289b30ffa1fe441541ef87ea0ae43fa887b25d6272c060870f03de2a52387d54d15d2105c56941ef83de272a386c88b112621ec3fe92eb05720b7c4e546098ea60442013c0270fe653f43fc89bb0a7626f2013d2172426345c01386f9046226f223ac60908e91abe08a928e83ef29ec35781f715722a944dc95c111021c3455f41f794ce07dc4d8470d8ea6442a357cad5155e2aec2cb8ae08d2f0acc3f9468394d222cc53a444f8b52113a19dd2ef01be1e8419d4677aac653f2093c1272a2119be37c9040822314ac088466994d229d426f89b08cc7002c38887152261193e1f58697006d18263048612802b09bc20480148c831444848463b8bae23aa309c64f273e0b42295c9b10182299a25fca7501ae5332227c2d907e21c321d6c5c90a6d0d5e1c38c2286a70f9c6f84349ac822dea0d2c27503490b861258dd0857f1c1c02a424d87b20fd412680570fea484c43d83492c6906560ca87f8856f038c1a941dd857e2b5a071c1dd01c600a42b782b714cd0afe4df87f115b50ade2e8821d085629f453a87f11361038e071856f0b420afc15b83ad0b7234ac42487fd07ae07e4ae18356856f0afc07180290ade168415b8aa8857f038c2b785a1057e2b2c1fd82e12c6d0afe0ee856f0052038c2278a750b7210ac15f444f8b421f4c55443ad83f2270a1a1c3d707aa284a071d54d01c509263f88a8e81c715bc531960501c507be31d8ae881c707742b781ef049210042de85a10baa4b84b1b87ed107e1a7c06b921715e2051437980e30df229b2124c5bd0ade0afc0f7856f0b4210042de81dd0baa58dc41f8841109221ec3fe83ad0e7209241a18ab4875b10042de85d510921ff4420887b2c6e0b841a186f915a507be0ee856f085616f40f782bf8aa229f20f7ca67080a16f413781ee84cb1aa4a4f41fd846209920d2c409265d000600081fc81c70afc78683a32426485c204950d15e2345c0138277028a1bcc11f80e3097e04543e081a483df543429541dd875a2d0c0f781dd255607740f783ad17222e243a7888b10f6101ca5b8b5324222c620eec1dd075a29ca0eec3ad03ba078c58043ad861207bc1d692ab0cc50eb601481ef0ade1904309844f01ae0b945588ae909da0eb2331c56f0c27184c531464183de553490785a10c262a1454a888710f2484c3a78a8e8c270fdc53a460d8c2621e2211ca6703ef07dc53a41dd83ba2d0c21181dd03de1834955856f15c518365c488b31601108e0ee842303ba1834aa685a307fe16ec2ea92e1107e1a8c909950919a118360ee860d0ade2a32306c8b30ade2b821c2c56f14cd07760ee80290c1a16840f785bb0baa20fc420887b070a15442b78abe870b484ca848c4b187e52dc2018c3d070a0bc497f954d1765131e0608af4840715bc53a41dd83ba00a430681ef089e035c172856f15622ba410189c283bb18340f781dd085b19a426341dd8b4216f42c985d503ba483c21646198ada15bc5454613a4261d3c581460d8c1a07bc1f285a10b76175441f92130c262c3ca8493231679184e2d085bb0baa20fc909802901a21d3c4ef861316620b6c80c461381822cc2306c75503dd0f1e2d983c68bdf16e469545ed8ade15b42b38adc8b27079c320457f83ce1d72172c3ff0d05068e0d182e484ab102c12a412987aa04a22a6c1e51cf114e61f5878482df00a40b7440f8936103a28dc06f19c5144e13789628a0f0e44376433b87ae0cea281c3f310e913962dd875e89bb07a4b3444d9881a239a267c1e50f7912de0f49666886b0fac3498746863f0f645c842fd8b422c02165c27104e612e2124cad515b6154455541ef863e09240f782fd0596108e2b78aba859715bc57082cb0b250d6e16c802285fb09240f783090ade0bf453a432387e20c8a18fc31f06a715bc539431f849207bc18f85a106a62d142dc85d510921ff45348b2507ae0fd46f043538b420bf459883d705b258c2191c2d905710c7e2d0824903de0c7c1fa8a750b76175442487fd0bfe2d54b118780863f09240f782fd061315bc53442fd8b42164a124c56f15ae2ae456a81ef0b420922177c3772a124824155c3d70ef507be17781ef0ba227cc53a8a7314d2173caa68a6d06ee0fc437c86830e9e035c446889303ae1f843fe814505550bbe01482ef03da2b5455c8aab03ee2b5a177c56f137d0b8637c8aca856f1be43d642af94aa19dc50d4245896e3e6211ec1071ee9088638a91008437576c0948c4c8377350c255403384c2099c02380a2805300a415794e500520abc0dd821b006507f613781fc843734fc122826f080a14e2019c029055e06eca968755080a09bc01983e3063a08841c6816d0cf213640ad8a0500760a7c1e8870f12c634241ad821b079213fc519422180520abc18e81bb1a7e54b4202826f07c608f498c95ab0f520f4417e85eb0be654ec13782211d3908f601482af03760c74a96840504de0f8c9ae86af0afe))) (q (ReplayFast.packedGroup 6 0xfdc5b841dd803e56fc011801f03ba0cec16b8be104990cee58582d7856e0854b1f41dd803e2bf2011c023033d037e0de874f1116223c44887c70f420772011c01f2b7e0b5c011857d078e05bc19d80df07e204d49cc433b870a4bbc10140df87fa0cec2c784ff0b6204d43a585250da6037c30690f105b215b4632460d8ada33d206fc0df09f9163e2c792ef09d5163eaed83fd242e1fcc19180570ace31ca19dc1bd0b462e645b6833b16710e1690b87f306460e121e3c3c707e322cc27542d7804615f4306858f05ae1d2c31583f085af15f445982d68c1b0f1c2c7c5671166339a1f8c11d0ada3372011c57d003e2c1c2e8868b15fa008c4f98b0b0d2e0fc427f813510ce1b4c3068bc287e32c14306880c8047163c57e868b0c321d2c0b7869707e2576c3d7802305b215b45da46978b462c2a30cc4f30c31163e3458afd005227ac5dd87f50ff621ec41095cd0116163a345c691145258fa341c4eb042a080a2dcc2d7042a1e1a2bec29b16750c262bf8b448537007c2dc8507003e0c2414d8b250afa2bdc2de872b0aa22d0c2ad805b0e96586a2dccaf703ce274a14dc309169a16e410a857c803f0a6c00f86831676395c59f468385360c2233ec5f30cf918261f2926a887300a42ad89e2853710e414d8609003e2d3c5128b10887310e430489d4887318245938da116a90a6e304829b0ade26ea14dc66f08720a6c5aa466f94d607b44ea466d80f254fa21cc439137519a610995f48c631bdc37146098c12007c72b8631005257ea318c9d9165618b66d08b728c1315bc177802914ce26c46d08a748abb157402d4603a9722d922dfc5a317310a6e0f6829a8b73156c5a445a58e0e1a2c00542ef8ade0bba2cfc56f26dd0d6eaf995db07e22e641ad8b388b0b156c2b38b9a884715bc15b82ef8ab629e2147c3d705b20a3a00fc01f05de287c0f883f5084611042838c3c8847007c17784110fe6484c38496352a12159c0cf86f318f203b463d42ef803e274c00f81f105de141c1848b2503e20b7c5a2841703f22cf42cf8211168d0bbe00f81f108462d3200fc01f13aa007c177443985362b12177c1f105362d5200fc43905de007c208857b805214aa00fc57b13be007c4e8457b8f6651941e382b6887307c421c85078ab605ba21cc2ef0872141c20882150a57156c0cf450783e20a6c27544fb80864dea21cc2ef09f615bc0f88439145219cc533858514e513ee1e3843985ba07c427d843910921ff4191841f0702299a27dc59f0ade29da21cc1f108421e021e3c3e90dca4f7a177c3c708720bbc4e884af805210f62ad805a85df277c2088d9b003f09b416c85b90d460bbc00f94f113ad10e64f3948d0499108e2d1824c878f10442e8875b03e252b2187c2ed07b61fd41e387d9061d0f1e3f987f50fce21eca9543bb876a51620c8d08f03223daa1b0c05308bd0d560c19252868b0efc1e2838f06c10c960db832703610b061ea86f9061e1f5ca88408181620204ad941dd880209b435180df0ece077416043118c264aba17bc2f7025e53da165c6f90c060c42155c3db0d2e0aaa15ccc9117b622cc67542978bbe1d32124c7072462002a117c6f3087907de3439267047e10e49cf41db88de551a0a1c02b022e0f1a09bc40b11a104b61fa9598820b0dbc18740f5825a04c40154027804e29ec09b8a73028603d406881050eb25484aa684070a56076c53e822f0eb207dca6093b120320edca18810b1ea2094420982ce83ef07dc55e8ccf156108be29589c50daa08bca2d903e845f19bc4de41db8b9613420a1ca731362076c53e81050eb2548453b86d5045e5304a7283e1028508be4d881db14fa04143ac952114ee1b540798423045e0f8c1b5908b276241cc1df86ed064a141c085829d10be3d9a0edc42b29ea108a0a1c0d10a5618b209dc3730af504165398759059616ac2088143052e041420385cd1ac2598c07a84f7294e034429584130276076ca6080e927620edc1dd82cf21fe0d54360866d0b7d076e0ed81f789be1fc455241db957a0ae4558413b9386076c4e041058822050c14b8759020a04ec1b594e5080603cc1a2413b820a10440a182970eb2108ca6083e103ee10041248a80820b10440a182970eb226cc4e1813b06d6539420189b9020a26f209dc9b3080210440a18297027626da0a1c759059616ac6938759059616ac53e842b07ca53d407980d10a56108c4f189c30ec226e437b86a31fa2050c7e74345845e1c1c37b908c845f08bc55e80db15050b2e53982cb08220a5c2aa8a76859729f421594f511420b2c53b8423068a278a211c42314d10d164d989c3137206f420084af0d460d1225fc6d707ba00fa1a2c5a50dee13eca618750859717042e28ae685730ffc09d41f7926e07da0edc467206504de09b8a6e827713b4a79413794f6009c53983450b520ae42d5813b0b9a06fc09b819f2a9a548427f8a6d09ee1af453a80092976166c445887b25d62f0c53386d30596486c2fd92bd007a014c150934703b504de1fa85a929e6222c43d92eb110e2f0cac786d30ce6299c535813714c90d1615c8a7d0ea653d427b952101a214ac53a806b033e119c37b9033299e410215cc13b057229dc4068879242601040cf954d14da52ec53a42b994fa112409d41f78b524bac4438aa683df09b416c954083bb0d1412141118416) (q (ReplayFast.packedGroup 6 0x38e52e8a3105ca295a06ac56701c62ccc4f085851a7e2dd41fa84410fe61fec9098825104258d4379814f02ce103406a8b9301ae10842bb81af8ee2136a0d2c9d113be165c4e94195871a23120a7cb471b422e4a088c9d9165618b459f40e793ce2d346d08b9881c7159c4f080e31a7e156c5cd40678c9a279a011cb7b03e2279a00fc0670ba6008c00f8d9b00cd038e0f88b74803f008c03382ff2b7e007c20695450a55037e0d793b909b2011c19940298e16318a011c0df05de0bfc06f80290222019c06f80230ab6038a011c02301be186415b40df87c20bfc1c9814f0046037c39582ff0ba2039c14d89cd15ea3684581414fa672007a06fce5700461894585403f89da52e2011c02305fe00a42e881c500ce22e40f480df16f60f7c4f9803f111621ec1a494c7029e57945ba86d31c9e077201fd50329b2345c5af822f16ed008e03381c52c0a0f8406f806703ce0bfc2e8839301ce0a6c01183fd037a279c4e894f307be09b44458767007e0bac36986d50e39039e1c9833b0155037e06f8067038a17444f980e7042a57e2073c0df00ce07a413e40df8c4a0c02033c2ff0052019c06f830b01ce2bd41eb81950d2e09345854195860208440ca8afa81cf019c180830b2a5a2bf2033c06701be080407381a50b7a576c1a341a586020e5409a8ded240d039e10080e700b6019c10f85a30a7605445b640e78602019c10080df01ce57f4216881c81cf0c0403381a501be13fc1ca8201026a0f84202946b043e16742d195f30a4a2db437c86df1b2a035c073421f843e16f42ea421f907e485c033830101be0e5409a83830365080606f8301042a20dc2ad861681bf037c185963f046a0f5c2de820107d21c941808567068e06549038b67028a0e240b4853b043d08d61008301046a09f210fc21f0369069620481a4840357a418086c52a5a093413e41a5846212f2033c301034a019c39283e9043e080410a8277106d08061e4830100ce0fa418f830108460694033872507d2087c2b38b6707f20804245838519cd080618081a500ce1c941f4821f0846159c5b380df0a5616f416f83770402036c341431f87260c7a10fc2f10712087a033c35b083a107c1ad806707e210b61808135087a4e64227406780ce0c0420f813506b60c2c57e83931dfa1b4c34b8b0b2c86220c3648b0280cf0c0420f813506b610b41f883010c56156c02d939900cd10b61858af4883f0fc420f95e906b615fc3c3441f86b60c2c180952d0ce910764ec83f1aa5a0c0210fc169043d0f1e36a8b7486b7273caed835b07e60c8c20e87f3242e15342df95db09b90d6e208830b06022e9c295963f026a4e64aef841f0ff620841f8432385be2c32146c4c72baa2eda0d2c30106460e4c1e381a5042a0a343dc842d06020c8c1c98389078e069410a828d06b60fe424583850b710a3618083c7034a08541e4828d078e069421684b70d0510b618083c7034a0854211c30b2c7d0696180832307120e4c1b681a50b7a108c09a81b1028a10b44ec844f8c562d7c1fc838516e5019e62a806718b910b6aed850288470694180832307120e4caf4842306b60fe43dc83850f0d108eaf483c9096e13aa0d2c30106460e4c1858afd06020c2c19183932c7e04d40d88145174e0e240d283f19616022c58143c786020c8c1c9852a870b036c3f6435b8ace330a191c301246e0c8a19dd5430eb50c8e2b38b1c863f1d54a3541a590921ff441f92172c2d05a6178816901ea070c0d2430b881a0c0418582f102ca23641c4816926e608fcaa292352a92162407480f5035e047c1a8804727720cca185c30b081a0c04aa282bf857e067a185c40d24d20c06211856f0ada13cc538405580aa016a16bc53b161905ee0bd805a84ef05ec30b42038c76175c30a850e83c71034a4081d482f714b415f40a180e60282073c3e104ca05ec07381e3059a0b4c353830b0dce084c31741e3878a19a4180417b87c21acca5f82d1078a09dc3259611016100ce9cf8032823b05ec2a54111856e1c8c2cf805789fe1162014c55b0047007c011802900ae038c312805a81c72c1c0f18a7880af00a400f857d160e22cc5ca4029804615f402b84bb0b42038c01485bd0c4a40ec08e83f70c062e64445887b02222c6a08ec3f717322cc42de92eb10f2484c30140298afa007c01440df8ace2cca014c11d0052037a08ec4bb0c4a038a06fc9cd15ea333c5854057804615f402b811d0406079c4ee81e72c4a0f8401489d113ce0f7c4ef80df0e25080e08e857d00ae008c2de82e31e5a1e84448874f1a2e180c37985f4823b015c15b80230afa00a4b12811d03c6079c4db89cb07be270c06f920f137904762be82e3056e589408e85a311662e6208ec5bd1e5a485c41f84210405015e011801f023a015a0eec56d0fc50476580839301e658fc27f85b1026a1d2c91b84e7253a06cc356816b0aca029490883bf10fa50f202bc01f0ba213842be801f0859008e02b857d003e008c0ee8b0703d2168408e8b9483bb015c5bb402380ae008c5c6416f91662e2202bc1dd05ae07a42be802300ae0c7c0b781e90b420474191824d18dd0c8e227835a863f07a42d0811d0d05015e0ee82d703d215f4011833b02de0c7c0f4857d07fa015c90b92ef1711015e3f9832300ae31aa19dc2b7042a07a4459877e85af0774011857d16e6) (ReplayFast.packedGroup 6 0x8ec9b082ae85fb52cc35f80c7072e2222063d4b3072e031c144c6bd0511031e512964b125e52cc1cb951b05de1afc06342ef803e016c1368b6b161253ac5ad426d803e2d2a063c3972a361bb41f1964b296624bc93683bf05de342428085f3041e4de410686cb254e099c16a826d03661594063845f0a46167417bc01f16962dac5d2813b16b509b6484826c85df0a7c21286b90dd50b8e1f382e3077a0eac1df83b12a8e0b963358ee924a10b8e93695450761091e123828705163fda163c01f16f10ae600f8b5a856f17246fb42b3a34612348ca410f821e2f2c36a8bd0821f1b5c08742af855e20d48e2871923e50abe3698711106a1c7c8e342ab80163a0438a81011ef50a6e00f8c6129ae33ca149c4d322cd0a46319856084fb007c7524277803e392a136c4790a9d093e00f85e4849b007c614423f847e30dc36b8c14847f1b5436c8c18846b007c51789fb289a296a117c71b0e3e4612113c01f03ca033c65c94d3194d033e0f280ce843f007c15c421b803e043433b8c8684231c1c0fec75b1f76042c8da41f98b9a18020f8c3ef03e107de00f8bb917be1fc45f341f187ba10643e58579061d07b61b982b283cf007c66b84df19a9023623f808c8383007c8fd4067803e48c2011cceb003f0c040f3801f03e210e4011401f83ee07e439581e700ce19bc257801e80cf079cb0282ff00ce079cb02872b0ab6093c0e0406783ce07b439580672a9a15720e0c1c114d9019e03389d483f3008c0fb872b095d07de0f381f703da07e453e8b7b043e07f20fcc1f703ce17440fc874525564b920fcc02303f2022e3aa808a83f315ec01141f793ce27643aa856f1362008c045c6250115079e0f3830083bb1b440ee400184de102433c815504de102433c927b047e00040ad829e83cf141c01141d78f422244a7941af835e27da045d34529660efc04541c1aa9a016a0ddc6f72c0506be1638bc4834b058c0eb41918df22d82014c6fd005105a61c4816882df22fc0c8414386fa0aaa082c3d5020904562f68ade802b070400a4039837e00e2086c57d18f9039e2e4834681170facab240238116008c0868af50b7a04540738b3902861754420887b110e089a0a1c21b15e904562d08b2e81cf022c0738b31034a022c0868b2f07ee10ac59240e780462bd4045c08b022a0694011801f01ce04342d185bd028605bc2a888fd03ed05be2de855113b9050e2d1872b03ce07e403384bf071a016c0b681b7013e273a086c4f30115039e08a81a50046007c086814316ba07f40734143834a045400f8143035e10ac0b785a10b260c220d7c75507ca275417183db080a09aca5289d68287079c21589dd13be0fdc4e9410d822a0694011801f2c4a07f4b128b5d01cf0f6c4f38b9901ce4ff42ad840504d6485c02d8b6d107e05b40d7408b8046007c086856d0fc62d44a5b88831042022c5bf410d834a5864a598755021904560a18023022a13cc58589cd16061fc458041158422050c0d2801f07ca1d542d987432a6a1b6c08a865f045e0e5c16a809f0cae06ec134422f80462bca113c01f164d086e0f389d08423159c0d28023003e2c141e481e7042257a45ab8b9f05262e4a108d6252c0e1d541f281e7080258dc37c94a516cd07f658581e713cd07e657c81e713a906665ab8199298d07de2de81e70b260a420fac16d247106be20080db1ca610846ca879f0aee1bcc3b681ae839b0e3c0fe41a5834a008c108821a82bf057c17b41a5834a035c011801f03ea56fc0fc85bd07e6073490b87f3044e2cbc2d084fc83eb069406b8023003e56fc0fa85bd07e6073490b87f303ee089e1eb822712ca0df44ea41f799da2c9a0d2c1f70046069410dc9d915fa2dcc5b885a10afd06960fb80232b7e007c0fc81a504362e2431c8b30843715342bf92170b421fcca7e8b52834b0fcc00f948d034a0d0c4ef89dd0bde1f4497089d70d3e54744e741f9939a2bd417e81f883ef07dc108c4f30f1d07de01195bf003e16ec0fb89d115ea2c9c59883d5068e4ff20fbc0232b7e07d40fb82270ff61e842a684f30ada2dfa0fbc0232b7e07d41eb85bb003e52340d289d50ace27840f4819f0cee09341be94fd09fe275c4f392610fe634dc0b6869f09ca15140fb41f5804613cc40d41d391662dfa0b7c16f1685050e011881a823720145a841118282070408d40e3a6f257dc29340d581d2074a011c55b0422008c69f80d113c6016c30b865107ca5294311402381aa156c0cf85cf02ce4e74108814301c60444af986f30b76007c2ea87ad108221ec59581f5296e008a088c0e30ab6067c0f886270221038e10880d50ab6067c0a195f3003e086c2e78167273a1bcc27f854b08ca16ecaa380d72a8a189c1f680e30e9a222c447887b0eda1ccc15784ef0d4612b4513414381aa156c0cf81430423084410fc4070ab634fc30b929300b5084606a855b033e551c27f84f308dd007627f85cf02ce152c9ce8653037e1c9496384b301665244b28846f099a4c741d9801c8287173c0b3939d09fe152c0df87250b66213c1088f2105ee11bc03d80b9028508462e78167273a06fc27f854b0b661c9442786530e0a17e425c80b92a8d07d60fa8ca919561fc465841f583e20b7c0fc81f50b4232da100c2ed06de2aca011cb7b004607e20f4c9d5100a27620eec351025e06ca0a7c4ff03b5))))) (q (q (q (ReplayFast.packedGroup 6 0xa24136818f03de099a06fc2f1026e23640b292352a9255344ab81750b1203a416486550586574c07a80de868b0e1411d80e5052a368401142f9881208c40b2957d19ee0d1417c80e92a3e1a340aa421f959e087a22cc7450179114e1c082c6889f1c1c3ad806721c510761e4841d083511063e4813a887b129c024846088730944050442d891a208c9418382803f007ca504027803e009a212c01f1871092600f82488847007c4814421803e233a20fc01f1979107600f92f287fb007c78443f1803e2ec205ec01f01790fb600f85868793007c75043bb803e29021dcc01f145d0ed600f8bc8870b007c5264383803e15ca1b3c01f190d0d9600f8ca686b7007c66a4351803e33321a4c01f198d0d1e00f8cda8687007c575433b803e2e8218fc01f16110c6e00f8bd48627007c5e7430f803e2f6a185c01f13f50c2600f8cf28603007c67242fd803e314217dc01f14710bd600f8ac885df007c65742e5803e32fa171c01f15a10b0600f8a7a8563007c50e42a7803e316a151c01f17710a7e00f8c6c8533007c6344295803e318213fc01f154509ce00f8c1684e3007c5fe4267803e2cda12ac01f1709090e00f8b8e847b007c5ce420f803e27920f6c01f1641066e00f8a0c8327007c682418f803e2e5a0c3c01f19ad05f600f8c3282df007c52d4163803e27220adc01f14c104fe00f8c988253007c64e40e5803e3242071c01f17cd01f600f8cb8809b1e4c401402193ae22345b2804d16be00845b6874f167a1714a8883f507b21e743fb854d15f6103437b805b2a8a29b40f58de0809b2d944eb801f16d61d640108b6d103e20a40268b631c0a537c59494e51679013600f84f516d500865b2804d16be10ac0108b3c809b1e74208804d003e11245b5404d96be2bec2a689d680432d94446874e800707649a44001aab61ac400f840900020ee4137955b009a055433c83e324a2144c150820d01ca0084074807d071e095c013813901c613dc567875b0005038e28980e501d2556c000807d0542095c35a940f257a080c09f407d81ca008400c851301d21024aad8001009a0554118807d05f24dcc0be8e0904de494435a82670efa5584071814500b61bcc34f80d70b821d24445889110f61e8412182a681cb556c35a800105420834aad804d02aa0be42898231025203949b9413f8fc6557457f412980020a841068409077209bcaad804d02aa19e41f18a2d24a2144c118838f04ae0aa435b812903260eec12a86ff043a13e4a038ff3225a442c87c8f8308fe190c1b241298d6e007c01380e501de4c641dd807b02721b1c3668129159e427486881871f0504a600f802709ee4af4158812900d614a440741298b56080c091816e81cb064c92d404d8d1e55ea001cf8303364272000d55b00020a6428980b5046250cc07240018a2602d41378001053e013406640018ce61a3c0018000823f231c79c40818e4e1ca40584079961a030458c4037a1f608f47f2401d876609fa009c01f018e08ec15c8081056600dc00986730d261a5411781290f921b5c39a8879242652ec0f68c9c8027007c063823b04e2004c01b957501020acc97986f9003a006405a820905420ecc1f595450eb6047c38382572399007600f80c7002609c411d80372aea020415992f30572058c015809300f201ec08f83eb027e063c9a3925f0da6056c14f81ff041e09cc00e92bf0dde14149ff4273a3ba0b04163415b818e0efc14a82732a8a098c0cf866102b5063e08f83eb05460efc13987370d7e1adcaa28581033e1c1c21a865902b702cc171413f87d620543c485810ec5047e15986f905721d6c11781fd0dae05849bc82e5236500de040801304e2031c1378627081a03a40c78a2d0e0e019c0b181d90b1204fc08f955302b600da08fc3b507d6047c0d681fc806f09bcaa98dd1006e055412582ce827f007c206801304e203a40b181d90b16031c040862700ce1c1c0cf8a2d031e09bc11d92f32316042417190211d864d1c1da82fb0d2a1a640aa86708103004c138808118ee063a040c1652a9a0e3c00982712aea0bbc4ab813f06ce0ed417c87030be219840408471013e3cd410442ef803e031caa6819f081605941c7823b057208943368d9105ea0bbc1be8b7885eb007c37b878324063242177c10902163d1404f8a4f272213e2009c27100260e3c489823128dd0ace00f8b6a8027083404c801304e2031c159954502ce0ecc1df829d0096138a172c10b1f710ace00f820d24621c1c0fe81cb28dd09c600f823b018e551caa4819f04e20834124870700ce0b9415983bf0d26487415085890b02012c027852305c509c600f95472a92092413880c72a8e552411d82e5803e067c2e092f30e0e019c159869307d60a7c0ff82e30b6610d436982c716d60b045ad42e3803e15545ce423b803e031c05e82e3076208ec14495490e0e48c4138866b0d260ace3ad91b502064232138c3bf04e2114a144c23b05ca09bc13895751df200aa11dc3e7072a51f418d83ab0cc20bd40ad422f803e2e920f3c01f03ce321a063c3e3072e49b4b2594b3125e0ef41df80c704164dfcb19832d241a04d418940c7a9660e5c1448a2505fa592c49783972a360bbc46686cb018e4da411d809f0fc60abc0b082b3045e040c842887d20f2123483a42b38602040c43e82b28603421483d423b872e) (q (ReplayFast.packedGroup 6 0x706107822f0182589417d80bd01e60374826827705ba086c1da40dd83820ed406e80e28183083c11780c105f6562410f81e70a720ba412cc2c705be010210fc20f045e0304ac482fb04b2079e0f3821e84b3083c068822f0d260fac46380c126860bfc17d8dd10c9e092c12b825905a21adc0aa87410d8e002c155822085ff562417d82ff118e4d0c07a904f21f604049998f7485ff0bec17f853901e64cccad842ff85f6562407a80ec85f756241d840ed81a20a647f240c1845e083c30480c105fe0bec009830101da0b7c20d81428603182416342fb858e03d415983d52a32063a0f3c18f03ce105c16e826c8183030405e82b88183562400980f505720e5406082b301a20c0414183450df2189c3839020818303d4009839501da034416f80c12015058e00e82cc82b7083c0ad8163058e060c3a280bd05f60d9420b807c85f7060c3a280bd06f60d520adc22f02c6056c0c1874505f60b1c16e8347063e07b4136820d0e4609221a3c1cb04d90bee0c18745017a0bec1a38371058e02f416f824f2a320a7a1a3c2ef05be0bf205dc0bb07a1039601180dd01c90bee1a482df054d09f613e824c85d303447f1829985060ffc14c42358b9e130a0b1c163045d077e05e820e82c7056c955831e82b7060c0e2816302b613840ef85c9046a0eec17d84230bb908d621581df2c4a08d417486f9021a513403e423586b60d9c742879f0eda537c0c341df8856071405e84230469056e1a3815b03be02f417482e482c712b41e48349030607140b183bb017a0d941bd8800879307140c184a702c612b41a483bb079202f41b285ff0fe6485c2a68186895b060c0e281631a45129e3aa822e89170f14a4c4471876e1adc16744618c2611e2224c6f70d8510ee95692ae886717acb38442d8cfa4ee21bfc27306fe09fa123c2472955064e34f867b0325106e3138783033d0ffe10780c18182090a1f6c05308650f2e31e941480a717ec029921a870b2e1c5b7878b17010cb61c8832c86a31be45b341198cc20462197d4210bb50c561ba837b06c90b5e1fa83ff01c90b0e37c8350827f0c0416e813e8507030402042158a2210b20a1c20f057209b41598013028603b20cdc3ed03350786971845d009206d20ebc3810fc905261c48ecc824f0fd4093413b893e11e2057c18f08ce0cea026c5430ed2166a020c04104ce013457a85cd01da2cac2688b3907ba598c0a280af14ce1b5c2b18b352a9a2ca41fd86f91232177c3a695730fbd03b61fa80af14ce0104133804d15ea173421784f516722cbc2d48887110a1ff42ff81eb13a102be0208267009a2bd4a6a8b29015e189c59280ed167213d459785a9027503b60268af50892099a057cb350082013457a826729aa2ca417685cd015e2acc0a2966303b22cac20687832c3e2742020c9d101da2ce459885c502922cac0268af50082587c0eb8b352a9a189c5948a6703d614da0ebc04d15ea099c2e681490082587c20681d9028a1eac06b8b3116560fd4a7986f7111a223c417876d09ee1182020c267008213d4597404181da2ce4133804d15ea16a40208b3309ee2cb42b88a67029e157c59a40ed81da1d4c13340ed93a205245958267009a2bd42e68b310b8a03b40f58a6729aa0f2c5948b330df25444445887b101a2ce42d785da81db2cc42e2814916560fd40268af504ce075c59c95db0a6e2ca4a6a8a670702106c92c87f31666484ca8a9511166a1bcc07641d784ce2c9c41b83148083052459583f5009a2bd402086d5166a1f2c1bb954d165105260268af5164e11c459a84070ac649a453340e78eb25482057c04d15ea099c1bf837314ce5354594404d809a2ccc20089d10506099c057875316562ce40f2832f101a1a0492c8b2910f210ec592404d83ae0b0c59a804d13a2576c0f280e703c1013627f82670b96052453389d105061d5c10a8b2b164e079402642c3880253cc44887a103ae07860f089d085070a0c59380af1656122c40182c313a10a0e0578b2b07e6052453381c504ce0b5c27a8b2f091627441c285ab09ee20dc09a84ff10de2cb459c85230da61b9c59885a921e2117c2e380db0506041cad580491ecd0c5627b83151665122e0578b2b03ca274216bcb3513a202bc59581e50dee05446ca8b2901b20b5c59242c38fe6485c0f0c54d1661075e0578b2a8293075c59980af165607841f9826707020524aed867f0836229c59a41498306099c3a9814883af02bc59581e103060fcc13381d70b960e0492c842f1671075e5338557166905261338a6702922cd4a9082c2829302bc59583f303ae0522057c26708e22cd427b8b2d09ea2cc44e88b2f01b602bc3b6888f29b111c613387592a420e12230c53d16590e16599826709ee0c562b48b2c85930e4c9d842c3966615ac53342bba1263dd418a86dc81f313047be8fed01f2415a11cc1df295107be3ac94c082c72a241c281e102c5079e0f383ba82eb1d6c376841f228104de22982c081eb0b1c07a8377056503d6163845301ea058c1be845905e903d616380f506fa0ae207ac2c701ea066c1b6813702ea0c2c29d83b9116605ba0bac2f111b248d4aa4954d12ae3c142db80d704720ee40b781ef27723634158413785e20db420a8acf2a92255c78280d7044a0ee415d816e81eb0bc4163836d017a0ec40b292352a92037c63385b701ae) (ReplayFast.packedGroup 6 0x173c17385492b1a1bd2019c247046a03ac23f840d08ea551401981d709ea550c1bf4033a56a00ca123c23501d611fc20684f501661cac13386bf0d7a09ac3ad9543286e4ce41db843b0fb6134c6a18269048e09c2135c2670d7a1adc27a823508fe02cc395840d0eb650dc99c84fb076e0b3c52782470081099e27a820f04ce189c88d80ab0e8902be03387070eb602bc8f74235881a4e6c11a826b033e11fc23a80b30e56019c383875b23de119c0c7426b846a11fc23a826b1ac2083cb1281cb00b6019c383818f08ce420c081919c84d708d4135962504ef157c02d426b881a09ac9cd820e84d71034135839d27361162135c4f5046a02cc395826a83af075c54c427385c60dbc17a426b8eb60ff4133c0671ccd09961c782f884bf0ae440282c68407080c035416f8e5602cc0b7820f017a483c10e416f87d21c940b782330712102c6f8954902ca02dcae2848b01e108ce39580b282df083c05e8acf02de0e4c12c823284b705bc12ccda1031d095610780bd0552189c56783930465093e222806a849b02e41864233aa8609b2047c26d031e023c020422b8ae201aa114c3fb052d089ea9e9566843f0e647ba421ba8de4932104cbf70e361c448fb41c193aa0a0c5a94191851a2732096cf4f0a663cfa091c283171503de7e485311f79032e126837b04e50246160801f803e0ae2035c25500d62e1c3a9809115fe1f8c12a806b170e032c5b781232a6e29c407b93cf170503de0658b6f04aa01ac5c381232a6e1e9c04887e301ed048e048806b170e09542d787e30259032e04887e304aa01ac5c385af0246032c096d4b50381048e04887e304aa01ac5c385af16a22014a5a8b8281ef5484091825e819702443f180cb22360e1c58b40cb81222bfc3f1837706fa2d8458b8b510a7604b2048c25500d62e1c2d78d2704aa01ac3a98b8680d701ac5b7819115fe101c12a809116a20f8407b409180d62dbc12a819115fe598c0a280911706082453894d501962d82104c0910ac62e0a0c8c091170607143f1819102a22d820c8c1c50fc602445c1806b16de1caca6c93cf0dee224453887a1071a2bc4005814503222e040db81b306d204d45a8842d0dae074e2989128832302442aa8b82825b074c5a0411b9e3e5912048c25509ea2df44ed809100d62dbc12a875915fe1f8c5bf88b30fe22d04a728b2c812301ac5b782551a7e29c42b580e7170101ae39584112486276c08d80910fc601acaa695470c4e55145b083f516fe11bc5a083bd1b421d3c27f82dd165a222c4498b8110f61ff42d39223178610645a88b170da60db46c6409193b602440c8820916c204b457f811b0e56490c206954514e20dd409385c516fd02460488b4083230644104c12d15fe046c395821b1682082458b421b93b602460488b7e84130954a6a8a7102f2102c921841104622dfc1ab85c507022d4409383850de6564a096c9db0d022d040968b17075a0b7c5b0955d165904b69c687f3242e082208dc9db0e56490c5c1812d0b82086c08d8aff099e05445a08b612aba2c5a08dc11b16fa086c0048b830b8204b44ed8b7f09be2d0413788050a6e2d441a98b608237086c5c1812d13b62dfc0488b41066a046a10dcb83025a276c02082df0dee325a096c41100d609543f185cd246a2d84395924306ee104403582550fc6173491a8b6118c6224c3fe89db075204b45a082df081a1eac5968b172cca0a240a2820116a108264ed854d16fd079e22f8a5308b9070638394e1001503169198629018a145c259845e82df099c27080c7841e031c0f640c18566083c05e81c101ea0304059816f0dae0bbca8c807c82df070410780b30e561d6c0f380bd02de1d6c12481752282173c0b3958d2739079e07a820f017a20020e0c16f0382083a0e5cd3f0491070605e82b902860fec0e082491a7e063c16085c50e9a177c36b80b2838302f415c83dd016505be10780bd063e0acc15c8143080219dc17683731a2e3654163888d01b21f84136834b080a09ac11283db129a01020adc339055211fc33282311fd63f8431b8229245e214411593ef1fbe350c7f340ad81a21384079815b02de0ac41dc80ad0615056e06e82991f7d04160c1904f20a241540d682152085033e2a6818e8167056c05982c081830ae41ea82c6816707b4117820f0182589405980f5019e17dc08283950566189c37c870704b2462a082c0cf081a0414aa2806682871be41594105ac4a033c2fb8143008203d40e083f505be04120e0d625058d050e12782c6820b10643f992130e9a17140c740e38de6019c0b3854e819f589406782c70476038c1ea82b881c703d40c782b302865462067c26d0187063c6d080408167083c11780c12c4a0bec05e8691038202cc06b95ab01c6033c3c480c2819f1b4cad5931901ea02f439d82770186072c10481ff0466079c08280cf0635079e1138312820b0414925850c81874deca8380c3054e079c17e40e3817a16d4b1293df086a0f4c13b841d0fe6485c15b831b0546038c16f8416816702cc9ef809707660edc32240b384ca589407a82fb27d6002c10f86bf09e61adc16182d10d0e4e7c059821b04a256c42698482843f0994b1280f50d2210c41d983b705a61a9c27486b5059a08cc13293eb001613cc21d82c304360944ad882930905086e12d880b2465079e14a86770545))) (q (ReplayFast.packedGroup 6 0x3e120fec1fd09523e12155c2830ac6085a116c1e90ac60a0c2aa852d045a0d0c01384510b62005c32382c521a60aac8a3871f288e454a162c1e9050614c424e914a85574b541ac956b0a41005e296915528ba14bc8698017229508b60f48f850a5a08820f4cf850ac60a0c2aa852d229a1c5438d872122aa454c8a38509228a098c02f8069004e2a7c0f48451229101a615590d30a62452c329914d0a5a1c6c8ab872122a650648a392b90a12454419c8389228a18cc0c58069229e08b4303922f10a20ac2155d14d058a0aac329914b00623e1404f808b06290b16432827322950aae296914d0e361c848a992d5228d06860d090e4844300c48a5822109324522110c0312296127414a41fd806211f48a5403184ee0b148a482ab058a45240fe8031061a020c99e81b683fb55c4018c30d058a452403084650106060c251914d05fa18d418d81fd213e00c40468773245e4c3c11093ad052d0c6e16282ab2291088619c835f04410bf68a682fd062b1c848a342fd85fa14c4869852d28220c3217ec18300c20b148a4830d02de0aae8a9871b05f905be314816f0a160aac418930f052e18d417e416f8d8e05bc948430d858a45248aa871505fb128c8a642c588ca020c22181ad095505be0b786ee856f182c31a82c484ff215c15841e9806a182c00680270eea12ec0f44221a76e451210bc4f1004d07a694682a2835b1afc8ab4191810a09fa092c3df0081045635b85da811707b427b8025804a07b40d596630eb2497427a811f0602044c045842b0506278c31f86110ca23f12089c28300b500960f681ad05fa009408984f503d1044e17e80250092029403a821703da06ac0cf812509ea0882012c1ad03da085c17e8191056e009408a8112832316aca33858909fe176ca2086bf0625045621794f50b1658f45d38d9703223f8a089c2fd056e009410b81ed035606b40c1811307120c6c18a852d296a045427a811f0d7e1af444c830c863706b410b8025056e044c1c482fd03da06ac17d8315833e5104383812482271bb40898b04835f1f04a5a411581e6572c8268115035d0c360c880d10619074e0e990cc86270414893826b223d0c367ea8feb042a3f9a185d125051244d2110c43308bd07a602481e6804b2c5417e81c524ba0092082c27305124472012c2fd004a5104082821704421c1c1c481e9033d088610b81ab024a067a012c10505fa085c0f681ab09ea047c17d94b50d6e1afc35e80250a9e002c03a95d906220884093c2a117e90096a11802505a2274a082c2fd038a085c0f681ab035a0db4093925d020a0c06a5a82fb8b061f04a57843e820b172c21784f50a5a0fcc35f80090ab20314031810501b60bea17fd05304d64142093c19f05fa085c1b685c30356510409286f30e0e3654093838901b60f545aa42fd89ee07b217dcb9324b22e6210bc1ed09ee085c03a80a503da0bec2d586ad09fe510217dc2b705e9085e15b821705e907965ba8b0503ca278217ac2f505f30a1c58242f5850e27840f28b7485c72bcc4e781e51629085e0d581ad05c6085c17a42e383da0b8c0d6804903ce0bd6141819e85cf0b9c0f283c716f50b9e4f086d513cd03862d580e0818b172c06294e285c713d40f642cda32209ac8cc42c384e6463a15bc2b7035607b4a2284f724990ade0d581ed0b9a0764206946f2889033e067831e856311fc32e42ab88fe0e0a153c47f08990a8e23f844a852f11fc236406b892a01aa14ac48f00d50a36248806a8513123403542878ad201aa141c55f00d509de244806a84e7121c0354271890a01aa135c48100d5099e249806a81c74ab4071406580ca0f2a12ac61f087906562048194818b16ac2e584c509fe486c3298523255e003c0624247862a09ca11ad39d09fe12d2119c20f13e602f2111c617033e54d402d421184661d6a0fec4ab09e216520e5c1cb09aa2ea20e5c0d901b6301a0d1c5cb065d0216042806a81ff03fc7a14173808205bc11782430fe2063a0acc1b90346009a08ac64121f9038e28e9407059902be2048c70806700cc279806a814718c416f8448806713d4019405782e6015c7fd8287205d015e142828b22c500ce059872b006608d4075847f081a028c02b92b5273e1e6423a8337015e34fc071839103d9038e2f3867d073e045413185b109fe088c6a180510a5102be02b847f08ea1034019954502b1015e05180b30e56083c019840d00ae02bc1ce80e3039607f400541cbaaae0e72057c20f017a1d1407182550421015e05180b3006611fc20680af24d22bbc3918057022902be395820f015e038c0e58d3f0e7a016c0c78467233a042c7d540af88fe04542d8826b08fe1cac1338114814702cc3958033046a03ac23f840d04e202bc38381610b9e56b405480a327da05640248391022a4de4123427181d6103423a83370876173c1e283b72b5a52c405493ed081e0564196867d022a091e27f896082b3083c22c839c815f02cc3958033081a05643ad80af073a06ac07188c9089e47bc298805a815f083c05e8745119202ba0acc47f048e49a40ac42478e5611fc12381150b62099c135c72b04ed091e39588c904ed00ce11a840d048e00cc135954509ea083c05980f50e56031c0e5805b0e0e019c0c78467233a042c0848fab09f640c2135c24709ea04dcaa182b306e60de417a426789fe) (q (ReplayFast.packedGroup 6 0xf8c0f780f2812f332400a40819f8e0a247e5406584d6409202ac2730512408a01cd5d1055d002e00a8cc9002a0194005803900624ec43ac8393011603cc07594f50102548402a40818dda1c4404e40658072005401893b10eb20e4c04580f301d653d438381612a424de411f809c807300549d88015080a0dac00a84050072039c00a953302f500e6032839701160054202953324d21bb401c80311efe027408392c126863fba032c39701160054202953324d206a403280810dda3dfc04e810718863fba040c1a9072e022c00a84052a6649a4097813302f6172c262816106064de47188081013901961cb808b002a1014a9986d3007205ec2e584c50bf6538c24b81610ca64e8419b95b080730e5c00a953324d208fa00ac015018e00d403280390242005401881ed080a49a4059953b07a60ae415982ed06e61b5c165831e80cb00e400a80c7071a00d40f6953b015608c41db93dd0d0a069c239403980620c7c00a803900ca0e34a3d80ab04da07b41db812c80cb0054063803503da0acc1cb879707f206cc15c814505da0dcc02fc143069a4d54a814039802a031c03240158072017c060801501ea057c0f69229071e260408b80ed012e04b413a8437043104b635b8684812f10c404b83b70db61b840aa8684822f09bc08b8512802b03d401882c7047a0c7c16f83f3008207b492c826f016608bc4b19229002a045e1f5869303a1044e9a283e3077e1632075c4f501a203ccad8404f809e521a074d5ab2b6102e627a88c6810f13d408f4039876200c60438039006202e46b084f71992086a05cc08701d2027c01c85cd085e02e408940e98062038e4048b14817300e404380312a8e51bc03780b909ee029206acc2705ba302205cc039010e059c0189547037e1734aba9545078651bc0408d3f013e01b414380b905be0b7462340b998be0b6c64640a3872a022a043c0390b9a00c40df80b9010e0e54051954502ce551c1e181b128de55d404081408147021c01c8cc90145021e05c803929aa00c427a80d50eb22fd41cd808707ce55140b39547077e2a6ca37831881ab00e42e6842f09ee349c2c181db022502e601c93b12502028ea6a8031010f1c1c043810b020604240dd8f4f1eca02d427a946f0199021e38385a500160b74318406d8b9a06fcaa281672a8e51bcaba83b3077e0f0c0368395010205040d884e3147502062d584ff29c609342cd406daa8a0f0c1df954702ce1734aca93b3036e00ac078809f0172494417d814f0221019616d8040807300c401c80c700bf09b416e82c6807300c401ac04105b609b2018c40d006200d4aa28039276210ac39e8054807300d4206954529aa00c415f40358c4e00c401a8265049100d63138031049200c40b2954901d603a401c803503ba045c04581b080730594313803103be10ac1c6819515b210940ee842d0a3a107c0e9403583be09f40ba8693056a00e2018c0310c4e0424081810b081a00d406392690856016c02f81d500ca09941c68195036e07740d98433252213ec20f9653203e12a481a40658066019c38380d11fb604b427c8531093e40c202fc15d02ca00cc033870701a23d3c7e880d509f100d601882c705be00a400980408063189c084810b081a53540fc803504de038c38381bb0062010c0278fab1f4613dc135403589ea03442e6840d03b2189c34e94d50212042c217805b006a01740d593b10145017629784f708ee3d2201ac0d103f214b4a6a810902161c1c018cf4f09ee0124a20902904d640c2014c2df05ba10540f682e300822c3c2e694d5081a189c58981d9033e05140148ab3040208941758b1124f61bec6ea86a90101005e00b803504ba00c201ac031011602a2018c03104ee1afc8cf40178c92005c9e2847900620a5435f9196802f005c12e80318d7e3e5200bc2530d7e0a541158017232e45bc19e941f0d6a1aec80c9073010e1dd43b992bb245e081403291a8802f01b47c2801704ce06b200bc03100da3e140d08016806301b47c2805d00be01848699145229600c48a390ff229a1c540bf403180da3e1402f914500c2452c32b805d21a61c7c38c915325b2455200bd157002e1afc8a640178e36454c38a91550e42451c01892d721a6455c00b806d1f0a125c8a480350c16052c006909f0eea0c9c946818b1c160a8c8a7850b097637ac7fa804b2a7a0502018c71522aa1c6c8a9865b002e01b47c2914b095600c410b816e82ff11f48aa414b83120852078c0b526861c8c078406d83d212a48a6831503d205fc0a584f1004e063484f8045087201b20c6c1e902fe052c2788027032e43920a5c1e902fe07f4013818d04a201b68a281e9093e452c03684a9229a12948a4860b0c6a0ac42b08851213e48bc98793b7052e0ce40a5852d08d6434a0c6c1e902fe07f401384a9229a088438a915506b2434c0c690e4844307a40bf81fd004e12a48a6871b073e454c0ef8327032e427a0fec4f303d307a48a58273035b06b48a641fb8b964b1a0f4c4790c92194c8a6871522a901a62f38478802f0a0c2b18017229a07a4390914700d2085c0bfc09f011501a62968017229a1c548aa8721228e07a42b182830aaa01a41a1802708a216c40bf90d30a62127c8a5417f80e20d640bf92cf03f5005e1418017095208b200bc2830a5a0aac00b81fd21a614c48a584a10442) (ReplayFast.packedGroup 6 0xdc001801b041e13cc0178a890086442c35b955a805f56ac332800309ee083c2798183013e007c9a38f731fc6442c880802f218e1adc35e808d220a440c3bc86330c0e09fa021c20f004e2a240119252806f083c11d82328047091c1a4837105dd007e00983b08037083c07980dd07624132001c01f003613cc27b820f002a009c011874503be010c204805904fa000c065826f24f64a7c74a95ab01420e8c01b405989ee13cc00d801f0046010c10780150e8a077caad80d10532056a021c20f027e00d601a818e8047083c0f680230077063c121803589be09b2011c38b046202ba00fc4f709e6083c00a8027003e114c3a281df010a02ca00fc4f70166006c279801f080e083c121818f0086137c9a2826d0d7a00ec94f401f89ee13cc1078015004e20e4060401b803e006c35b84f709e6083c00a8027107202ac0f6838b0181007e00d86b70d6213cc27b8023041e007c05994e50085007e1078559003e00d4021c18f04861fc40204035845e010c0f640238036101c35b84f309ee083c02c802300690166059872b0f92111c17b404387ca4c8a011c3e3264607b200fc3e3140a17f4137803b0b31006e35b86b109e613dc00d869f041e0054013801f027e0b5c03b81eb05ba077c086812907aa021a00fc20f002a087435386a9041e005401381df003e04dc34f802305ca0c241ea8192803f077c274813d003e4272011c72b00460f640214023802a009c011829b0002000c18780db0471010e16f867b02fa000414f401b8d3e13cc27b820f002a009c059805900360f740218187069207ac043c37b0cf5010e27b84f3016601641078015004e006c0218371010b1cac1ce898080fb0a8400e820d02721bc4aba81d480ef008c07294cc8087083c00a802703d60b1a00dc0b3041e010c00d405989ee083c00a802880871a7c177807d03d60dd41ec867a805308740ef401b841e0d241b281eb03bd000e0188a65000655342b1819e8007000c27b80290e8a006c021802907e201649968037016a000c27980cc80b3077c021827d04f600a41f88003001e01647f28037020e12a425295a705764444886955921cd016628d80c900960562021c19b04fa09bc01480590036010a02cc1e31511010e0cd827d04de00a41f880030552078c827810101fa3dd47f286a109524c6c0218ce3221e444486480a100b218d429890f3052e4e9c6b64029802a13dc001401b802a077c1cc400380360e840014005a83e1ad41684003815202e401480770036027401380851eea021c0818f59000651bc9a340038b9a009c0428f75081a000c0028158817301dc00d809d004e021401493491ee902a627c809d80ee00a400d84f5032208740ef821e810f042c0848f4480ef006c0eb40298152006e005801b0051017602a902c805302e40188015001600a4073808709ea01dc35a86bf01c6027407e805d1eee09ac7d6405da7ca507c1688f631eb63d54156805c813b038c04e93e5283e0b440e58f3c81c7041c080829501da507c7e3407781ce01dc0838097852a099c812407781ce03ac03b80f30396038a03bd3e5012e503c03d80ef016e035416786bd003a01da06acfb305123e9204bc09701a903ae07580ed01ed03ae139826b01d503de7ce82891f4d03b6083829504ee408a075cf9f020e4092074c2891eed038e7ad82891ebd02e6018925d002a002c01480e701c62fd406a84610171038e00a803124ba002c01480e701d21ac407580ed01c503ae35d925d2bb2293c1b181cb00dd03a6018925d05425764527809703960bfa073c0e724ba03aa073c07701ce13d415080e927a503b696183b3253d03ae46e94a300e6035415080e789ea4af206acbf505a213d403c84128173029c189409786c609bc0b14087802a002c01884f5010e025a04ecf4704d63d2204bcb1515e62c645898b2307b216a40a8928b0e62067c36985fa810f53d403bc323162900a601880290d4a13d400a4029802a021c014406f80de41f4144908080df09ac139907e80bb03541278c04805300a400a80310172072c1888101020613d4068805d1ef209ac7bb4029802a00a427a88c700de0a5413b826720fa4ad483f406f867a21f42f392af04ee099c840402980523d4a02ec26f09a600f446383b328ed00a6005801b80522c52005c0150016042c0818109012e006c02e80e7013a03ac0dc839300de1afc03b406f817201ba075c08b00860eba04ecf3d01164ec202ec0e7002a006c960803101de02dc0798405268656ac98c809700160424085925d087606c47a484f5030209ac0f38f468037025c005810902160054018801b013a4d0c073953927621d641c980f3263256ac0a0842b2a421c1c02d805d1e9d039e27b8014813b006c04b800b002a13dc084810302160054a9c8f3d00de4ec435f839300ef13d435d811301a101be7af827305123d747ad8759284e0c84360401b802a006c007806f00ee0b240a0407780160424081810b002a16ac03b80751a263cf468a88c709e2132c26b81fb0506088a03bc0150b56025c00581090206042c04e870700ee039c0388f5d0a5e3d92073c0b901ed02760b5965480ef005402d82230c2e54cc05584050116184479e869b118d01be04b800b0212042c00a803100de01dc03d81b7072656f404e8f3f1e9214c4b2a873d0e5e3d3a04ec00f26f6)))) (q (q (ReplayFast.packedGroup 6 0x1f600185cb010a00240b6808f008616ac27f84c500fa538c37f8701031611a49bc94af273e4abc35b8d090bd213d40fa8019118e0b4425c82a10b362fd40a98d650a2a27fa021c003001205b437683252732271c021408f80061d4c042c0032a42023c1c480850dd9023e9e6816d0601009e01394b5071205b431094d50a6a13d435f81e10119010e0b683890c42153c180832906564ef40b48535008613d435f811f024e006a03ec5cb071205b409a94e30c420522021c7010dfe0e24178816d00860d5c1e083c3011e009c03e8135018901f61d5807d012258cc30e826081230bcc10980b1036e172c049811500561af4122408f82da0e240474043871205b4021808f813e06da021c2f305e20eac11b802b03860d7437f85350b9653541c48009004e4f24021827909fe14fc08c811b011b0bd4189407d8ea601f2043c2a1008102162d794b480f3172c0b6838d2caa4e740db8653027501de000800309ea008c01ec00309ea01dc01e8cc9139e332403c403d80ee02fc00193b11992022c1c683930eb213d40e2800106d60f8ca728087077e00f40798085139e002c0b88f57051a41a2042c00319924ec41c6875929ca0e4c03b80bf07c60dac1df829d0482007435881c501e602140698a00810f1aec0894077800633244e7800327623324045838d09ea002c03b808501a203fc7f1408581b603643ac94e5168901de00193b1071a002c664808b0eb213d40e28001010a0dac1f194e5077e00f4079906900ee3d5c7e2828d118e4adc836408580064ec41c6800b0eb213d4068901880fb16bc35740358daa27f2014c029006a09cc8e840779eae41a4138906a80cf019c13b829523a9019e7d6826b1f49018642794ce80bf176423d405986c214642f3803300324aba02bc05704e6099c7d440579f5e09dc8f0404f809e3e841448fae809f0a5413391d6808702ec2cd403b80763ea41358fa080770a5413b91d0806f54a419995d10ccd00d601491d6806717a422b84b8805f11bc790402d81d23dea013c0030b5a004c011c22b004d004e001816d07120bec0db400d8b02160c9a58548800700340608003058e083c00680bd0572097ca7e833b0fe6485caa680ce801b083c001821d159e0034020801303d9003600182c704f6003415980230572077c10e8acf0712552406b808f04ca037a011c003058e083c16f83f5001a0acc1eb80f50f06106419d87f32a9a485c1078003019e0b1a006c3390166083c00182c705be008c05e800c804707b400182c705be09ec011802d001b0ae41b7800c805b000c5678339006605ca011c003043a0b1c16f83ef07ae09ec13680f508321fcc3fa92130f7e21eca29823d001a0ae41ca80230f961b4c9d781ff051e03ec04740238aea52e2006c6d703e1000e107800d063e101c001826d03da484415c80c3005a083c00182b3018e0b04344833b006a05dc34a8242801b0714001826d005e096c10740038006008c0068879242600b415994bb031d008e0018405005a0acc1d283a707a6049421380c706da0b0401d831f0046017a006c037008250dc1b680c7058200b4159814307f6003418f80232a06172444688910fc21e841a781cf044a1782006c033001900de01b831f007700340168032806f101401682b3037a00dc160926905720bb41b986d7110e4c042ba95030fde222c1408876806f07cc017c0c1005b00b41f194f903d900b6020820f005a0964136402d880607b41c58231015611c499c4029851209ac8f040238566051c18f401f84ee015a00dc2cd05120b0a006c00109f1000e05982a5045d000627b81ed000613dc10784f300020ba427b800d00361cac059820f043a0ec404f802e8037000427984f7041e0a64068800d00061d6c80c400d801a0e2c0008665000613dc10784f301a20a6480887212015003600d80010cca000c27b820f09e6034414c9011003e009c04f839705aa05cc7a18269252a350c807900d00c20adc006401f803613dc0598001000613cc0c180ad080e4844011401b89ee1e5c2798029000213cc27b820f00060a640688405016649a400d8d3f0e0e019c80b401b8f92083c0fb82b90bc60aca000c4f709e60c7400d80c7003e10142158185000200a605980270047050c0c782b305721b5c2e283dd0451007e27b801b09e6007c1f194f9057202cc13684410565007e00d866500060e44307820b04c2483c9d491a4803713dc107801b047600a200dc02309e6007c00d827b0cca000c27b820f0e8a089c885910121221adc35e8091220a440c28586330c0e0ac4429885d251a1ba401a84f32a7a000c137840d113e154c027802d054e43f2011c4f3003e009c00d800309ee00dc10e910b0d6e1af400e82a100fa14e4000927b0046092c87d4037803e13dc10e84f3003e009c332800309ee00dc25280430d6e00ec0ce90ae8087016435e82a104ae04dc0214059a34e42bc8d78291232d010e855918523060a448c4403b8d621adc1508257231900de279801f004e006c00184f7041e00dc0598043057a1adcaad803a808705e4210910b0d6e556c01a40378e56000c27b92fc803f13dc107801f0182027c00d802f871e05940db401b800613dc10784f3003600bc2898037003e084488540378a2600dc137820f004e2a24011910b21f61adc35e82d305a20ecc170402f89ee) (q (ReplayFast.packedGroup 6 0x5e00e80c50069004e00886730516004c05f80070032000401095470082007406282f4802702fc0008007005e0064a0786c1015a0084020801d2a8a0bd2008c0070156006400080b3002611941898017015a1af4014801b05ea059caa395af005a076400e8010805b119401d4017800e000400c809702ce06ac05a8044800f0064000800d0d7e005c9f380970196059c0d381ab0c8e1c1405a80b301864f9c065861d0de61b3c00382f50059005e00086bf00ce000435f86b50d7602ac00c92b7292600cc46380d7036206dc10395bd07260e541508bf5002d006605884ff0a42000400680b300321cfc11a4019800202cc01e80c3003100f607080d9121200ba00cc0e1026a02c427f85210cfa000400680b308f24abc00f801902d601fc055830326f210a4427403b80aa0192016c0912281007e00f8267052a3b5200fcd3b051234ca008c28b0081001e198833307ce12c2002c00500ae001401d80ab000a001c19e92bd003e021a003c0ab000a015c01d833d1e964af47c38f93054200b2002c0070886013c35f80050c920cdc95a80f90156231a002c00729fe02e43248337273e02ac35a89dd000a093c0698a2a800f02ac00380430112003c8eb86bf23bd003e22a80b3007a0324008800f255e05342f3845b0a2e031a021cf071db6187c0e440078112099c7d08d410e363ed44e38f6f00b2014c2648049273e001c7c580430a5a02cc2cd854102ae3dc202cc6290a3e117c008800f08aa053406e404980a6132403040438446529c2998f70807b0164971403980b601e41114037806e3eac1398fb0806f09dc13391e2804f00dc13b8026806f3e3c1398f908063021406a402d850a0102012c04323220a547c84021805a099c14a911e802b0e5c01240138156004c00a809f0132117c22e8069019d004e0108015013e00dca5780ab01b600e405180b3007a027c049809901861bb402487232a8e01b407880310082276451b8013050e0b6451540318062004c06f937480931bb4023c2f50cc500e6059803d013e030c01c404585ea0c2a01ec09f016613fc06681a70c3500de01b84ff019a069c06c4037802a00f405980d10b0602840108015013e006c049809901b61af401b80290e46551c03680f100820a2c02e403d82ce036c01bc021002a027c0464021802a027c06d86bf27ce02e404b816705ea44b200ac0210092005404580712b2a01d404a80732a8e003401b80e7062601bc86f81c705f100de32d810500de00dc14490dd00fa45c201bc289236d008602480150116060c052809b008a00349d981b3004200dc85990b127ce0a2485a40378a5a00dc32d80a90a8e085438a91ba806f00dc2a391b7221e1444582807703c900de01b91b727ce46e201bc03727ce1afc065403781c6471a010c08b014a01140d9809b001a012400a8083006e4f942a393e7007a039439091d900d645cc40c8341004100f60238289217600f48524047a18642a401ec341162500de04580452766026c006804700920054059808301d2029c075803721d242842888b05007a079201bc0b30116012400a809b008a00349d980e9014e03b484b90a7006e0b8c589830701820d0485f861d218103b605980830116012400a809b008e011400693b301d2029c07280ea806f022c02293b3008e026c05982e31622030401b40eb8cb6447485c915d00d645c4182881900420b8c588834101820ccc30e91d281d3011402480150e42473c85e80e58a222c72054d1b7237e085485940a58002029200ac0b3016213fc35586ad019a005405240498166012435594a280fb071c075404981d2110c04580ed00fa012405484630e364702024c0b301d2022c887804901ca49342b281a520ee436c0e38293203603ec4f440ed84aa02cc07480490e42449c252800d01ca49340528565034a420403990df038e45dc075c33f175503a6024807509360292073c54f0c8e02cc08e40e58022006405240e38a220d42070c4ff0199037e09186d9038100d6173803503c903760598516807311e4a578038819f036427f81a7019d000e29a800280bf017c00140db9992000a06cd6550005035e0d7800281a310fc00140cf81c2000a066d467000501b603680028197068c00140c983ce000a063c3ed000503161b58002818710bc00140c189a2000a05ec605000502ee20980028173548400140b5a762000a059c5cb000502c62d58002815f1d4c00140ad8eb2000a055c4f5000502a627880028143176c001409d8bb2000a03cc5af0005014e2d680028087099c1448f8c806719249cf833705a100be2558202804f099c8cc4015834e04aa009d1b10e2a468a006c003001a00240b685cb0bb2005403c862113ea538c21f8045004e004a00ac00d0bb25354004804302da06dc0fa81b107120e3435f80152b7a00bc957870105c6198a017c1b10b9610fc10185911022044200ac16d036207d42e58043098a595402985fb0e024abc27a80190012231c6a7803280271644088400d801a13fc0179521041e0054acb8acf221500360b6809d000652d40d781b1036e003400987012b7a4aba04ec16d012f0c040014091821e1fa451b809107b21b5c0cc4091a9a232ec36c8d00811f025c7a6408584ce0a548ed407da37e09548db4079871e022a019d2e308be00cc28c4043800601f4a9b80790085) (ReplayFast.packedGroup 3 0x36405e8161079e0132002c0b30186006400295d10dda001c000800d0166004400981672a8e0cdc08e40138026006400082f480270e4c05a4011804211e41894005800e000400880250002004400980050d7a00040038030802700040038011005e4e7c00f80ab003202cc3398013002e503c19b807b0d8217c404e80ad0fd60024010881300be15040d881b70036023c00e802b022202dc1ca83171e2e0b8c2068bf4803b04c40288263047d006e02580f0802f19cc0088017000e006400080212a8e00bc05588c7284e1b0405682f4802f004c3398011000e0064000808f01020084aa383cd002e02ec01a80ad0d81))) (q (ReplayFast.packedGroup 2 0x1401780ab257a10cc3838361039a0e3c78d81b4800b02ac000800d000a001c22d8161000a0004003851f25b64b8c03181b102ce08240568046800f02e40028001001a02bc35e8007029e27344ee92bd13be279c4eb85c507ee16a42f1803f13a627546ec8040800f00040048005001a02cc0588559001e) (q (ReplayFast.packedGroup 1 0x1400384552882067c4f1800300160092003c005000e0a0c0cf80150169001e00280070506067c001800b004d001e00289e3000e1bdc01b4007939e) (ReplayFast.packedGroup 0 0x3000202ac01140038002001400186bb050600e2001c2830156)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38614 : (runProg 6 (evenMask 217) (s38614,get4 s38614 0) p38614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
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
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h44 h60 h63 h64 h72 h78 h80 h88 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s38614 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z6958 u64 64),(R u1 Z3 1)⟩,⟨(R Z904 u20 20),(R (R Z4785 u20 20) u72 72),(R Z7852 u64 64),(R Z904 u20 20)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5329 u20 20),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2519 113),Z6272,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3877,Z7139,(R u65 Z130 65)⟩,⟨Z1102,Z4922,Z1102,Z1102⟩,⟨(R u44 Z1820 44),Z5522,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u120 Z2762 120),Z6434,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z359,(R (R Z4155 u14 14) u78 78),(R (R Z7428 u80 80) u88 88),Z359⟩,⟨Z1309,(R (R Z5064 u14 14) u78 78),Z1309,Z1309⟩,⟨(R u109 Z2115 109),(R Z5821 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3045,(R Z6598 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z564,Z4404,(R Z7631 u64 64),Z564⟩,⟨(R u60 Z1432 60),(R (R Z5150 u14 14) u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2313 109),Z6090,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3373,(R Z6791 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,Z6990,(R u65 Z28 65)⟩,⟨Z933,(R Z4814 u72 72),Z933,Z933⟩,⟨(R Z1632 u64 64),(R Z5357 u20 20),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2552 113),(R Z6312 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z3986 u20 20) u72 72),Z7206,(R Z188 u72 72)⟩,⟨(R Z1144 u88 88),(R Z4946 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1854,Z5579,Z1854,Z1854⟩,⟨(R u63 Z2805 63),(R Z6474 u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z459,(R Z4190 u20 20),(R Z7450 u80 80),Z459⟩,⟨Z1345,(R (R (R Z5083 u14 14) u20 20) u78 78),Z1345,Z1345⟩,⟨(R Z2183 u108 108),(R Z5972 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6682,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u44 Z583 44),Z4532,(R Z7673 u88 88),(R u44 Z583 44)⟩,⟨(R Z1464 u124 124),(R (R Z5178 u14 14) u78 78),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2331 45),Z6130,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3465,Z6843,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R Z7036 u64 64),(R u1 Z45 1)⟩,⟨Z983,(R Z4844 u72 72),Z983,Z983⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5420,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),Z6352,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z263,Z4074,Z7263,Z263⟩,⟨Z1174,Z4979,Z1174,Z1174⟩,⟨Z1941,(R Z5655 u103 103),Z1941,Z1941⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6516,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4264 u20 20),(R (R Z7487 u64 64) u80 80),(R Z510 u78 78)⟩,⟨Z1369,(R (R Z5105 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2230,Z6012,Z2230,Z2230⟩,⟨Z3206,(R Z6716 u80 80),Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4741 u72 72),Z7702,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),Z5225,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6178,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3531,Z6887,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R Z7083 u88 88),(R u1 Z92 1)⟩,⟨(R Z1037 u88 88),(R Z4896 u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1762,Z5459,Z1762,Z1762⟩,⟨(R u120 Z2661 120),Z6392,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z321,(R (R Z4132 u14 14) u78 78),Z7390,Z321⟩,⟨(R Z1222 u20 20),(R Z5021 u103 103),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1990,Z5711,Z1990,Z1990⟩,⟨Z2989,Z6558,Z2989,Z2989⟩⟩,⟨⟨Z542,Z4328,Z7533,Z542⟩,⟨Z1407,(R (R Z5128 u14 14) u78 78),Z1407,Z1407⟩,⟨(R u44 Z2251 44),Z6050,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3319,Z6743,Z3319,Z3319⟩⟩,⟨⟨Z783,(R (R (R Z4761 u14 14) u72 72) u78 78),Z7782,Z783⟩,⟨(R u93 Z1527 93),Z5283,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),Z6218,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3575,(R Z6933 u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z6970 u64 64),(R u1 Z12 1)⟩,⟨Z908,(R (R (R Z4791 u20 20) u72 72) u103 103),Z908,Z908⟩,⟨(R u93 Z1590 93),(R Z5333 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z6282,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z163,Z3881,(R Z7169 u64 64),Z163⟩,⟨Z1109,Z4926,Z1109,Z1109⟩,⟨(R u44 Z1827 44),Z5532,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2770,Z6442,Z2770,Z2770⟩⟩,⟨⟨Z367,(R (R (R Z4160 u14 14) u78 78) u103 103),(R (R Z7432 u80 80) u88 88),Z367⟩,⟨Z1323,(R (R Z5068 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2133,Z5845,Z2133,Z2133⟩,⟨(R Z3049 u124 124),Z6658,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u44 Z569 44),Z4426,(R Z7639 u88 88),(R u44 Z569 44)⟩,⟨Z1442,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1442,Z1442⟩,⟨(R u109 Z2318 109),(R Z6100 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3390,(R Z6805 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,Z6999,(R u65 Z32 65)⟩,⟨(R Z958 u20 20),(R (R Z4818 u72 72) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1654 u88 88),(R Z5368 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2556 113),(R Z6328 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z192 u72 72),(R Z3996 u72 72),Z7221,(R Z192 u72 72)⟩,⟨Z1148,Z4954,Z1148,Z1148⟩,⟨(R u104 Z1863 104),Z5599,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2820 120),(R Z6482 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z483,Z4200,(R Z7458 u80 80),Z483⟩,⟨Z1352,(R (R Z5090 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2187,Z5980,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6690,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z594,(R Z4628 u103 103),(R Z7678 u88 88),Z594⟩,⟨(R u29 Z1473 29),(R Z5194 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),Z6146,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3491,Z6851,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R Z7068 u80 80),(R u65 Z65 65)⟩,⟨Z988,(R Z4852 u72 72),Z988,Z988⟩,⟨Z1734,Z5426,Z1734,Z1734⟩,⟨(R u113 Z2604 113),Z6360,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z292,Z4088,(R Z7296 u80 80),Z292⟩,⟨Z1193,Z4986,Z1193,Z1193⟩,⟨(R u104 Z1951 104),(R Z5664 u103 103),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2927 113),Z6524,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z519,(R Z4288 u20 20),(R Z7502 u88 88),Z519⟩,⟨Z1380,(R (R Z5109 u14 14) u78 78),Z1380,Z1380⟩,⟨(R Z2236 u108 108),Z6020,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6722,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z745,(R Z4746 u72 72),Z7725,Z745⟩,⟨(R u93 Z1495 93),Z5230,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6186 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3542,Z6892,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R Z7108 u88 88),(R u1 Z102 1)⟩,⟨(R Z1041 u88 88),(R (R Z4907 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1783,Z5476,Z1783,Z1783⟩,⟨(R u49 Z2682 49),(R Z6400 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z340,(R (R Z4138 u14 14) u78 78),(R Z7402 u80 80),Z340⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z5034 u103 103),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R Z1998 u40 40),(R Z5726 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2993 u124 124),(R Z6566 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z546,(R Z4340 u103 103),(R Z7565 u64 64),Z546⟩,⟨Z1411,(R (R Z5132 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6058,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3328,Z6748,Z3328,Z3328⟩⟩,⟨⟨Z787,(R (R Z4768 u20 20) u72 72),(R Z7790 u64 64),Z787⟩,⟨(R u93 Z1533 93),(R Z5290 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),(R Z6236 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3591,(R Z6937 u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R Z6976 u88 88),(R u65 Z20 65)⟩,⟨Z923,(R Z4799 u72 72),Z923,Z923⟩,⟨Z1606,(R Z5341 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2528 49),(R Z6296 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3885,(R (R Z7190 u80 80) u88 88),(R Z167 u20 20)⟩,⟨Z1119,Z4930,Z1119,Z1119⟩,⟨Z1834,Z5537,Z1834,Z1834⟩,⟨(R u120 Z2774 120),(R Z6450 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4167 u14 14) u78 78),(R Z7438 u80 80),(R Z377 u40 40)⟩,⟨Z1330,(R (R (R Z5075 u14 14) u20 20) u78 78),Z1330,Z1330⟩,⟨(R u44 Z2151 44),Z5956,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6666,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u44 Z574 44),Z4472,(R Z7646 u88 88),(R u44 Z574 44)⟩,⟨Z1450,(R (R Z5163 u14 14) u78 78),Z1450,Z1450⟩,⟨(R u109 Z2322 109),(R Z6110 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3413,(R Z6823 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3725,Z7007,(R u1 Z37 1)⟩,⟨Z967,(R Z4824 u72 72),Z967,Z967⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5377 u20 20),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2575,(R Z6338 u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z206 1),(R Z4025 u72 72),Z7238,(R u1 Z206 1)⟩,⟨Z1160,(R Z4958 u103 103),Z1160,Z1160⟩,⟨(R u45 Z1886 45),Z5606,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (R Z6492 u64 64) u88 88),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z499,(R Z4222 u103 103),(R Z7476 u80 80),Z499⟩,⟨Z1356,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1356,Z1356⟩,⟨(R u44 Z2198 44),Z5988,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6698 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z4733 u14 14) u72 72) u78 78),(R Z7685 u88 88),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5203 u20 20),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2360 109),Z6156,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3498,Z6872,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R Z7072 u80 80),(R u65 Z69 65)⟩,⟨Z1023,(R Z4862 u72 72),Z1023,Z1023⟩,⟨Z1749,Z5438,Z1749,Z1749⟩,⟨(R u113 Z2614 113),Z6368,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4104,(R (R Z7306 u64 64) u80 80),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1197 u88 88),Z4997,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 Z1962 104),(R Z5672 u103 103),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2942,Z6534,Z2942,Z2942⟩⟩,⟨⟨Z531,(R Z4308 u20 20),(R Z7508 u88 88),Z531⟩,⟨Z1385,(R (R Z5117 u14 14) u78 78),Z1385,Z1385⟩,⟨(R Z2240 u108 108),(R Z6028 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6730 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z767,(R (R (R Z4753 u14 14) u72 72) u78 78),Z7736,Z767⟩,⟨(R u93 Z1499 93),Z5245,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z6194,Z2435,Z2435⟩,⟨Z3547,Z6899,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R Z7116 u88 88),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R (R Z4911 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1799,Z5489,Z1799,Z1799⟩,⟨Z2731,Z6410,Z2731,Z2731⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4146 u14 14) u78 78),(R (R Z7411 u80 80) u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),Z5049,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z2067 104),Z5738,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2998 u124 124),Z6582,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z551,Z4362,Z7588,Z551⟩,⟨Z1416,(R (R Z5139 u14 14) u78 78),Z1416,Z1416⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6066,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3339,Z6774,Z3339,Z3339⟩⟩,⟨⟨Z797,(R Z4772 u72 72),Z7835,Z797⟩,⟨(R u29 Z1555 29),(R Z5314 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R Z6246 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,(R Z6944 u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R (R Z6981 u64 64) u88 88),(R u65 Z24 65)⟩,⟨Z928,(R Z4804 u72 72),Z928,Z928⟩,⟨(R Z1628 u64 64),(R Z5350 u20 20),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z6304 u80 80) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z181,(R Z3975 u72 72),(R Z7199 u80 80),Z181⟩,⟨Z1138,(R Z4940 u20 20),Z1138,Z1138⟩,⟨Z1847,Z5554,Z1847,Z1847⟩,⟨Z2779,(R Z6458 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4172 u14 14) u78 78),(R Z7442 u80 80),(R u65 Z440 65)⟩,⟨Z1337,(R (R (R Z5079 u14 14) u20 20) u78 78),Z1337,Z1337⟩,⟨Z2171,Z5964,Z2171,Z2171⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6676,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z579,Z4506,(R Z7654 u88 88),Z579⟩,⟨Z1460,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1460,Z1460⟩,⟨(R u109 Z2326 109),Z6120,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3460,Z6830,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,Z7027,(R u1 Z41 1)⟩,⟨Z971,(R Z4833 u72 72),Z971,Z971⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5403 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),(R Z6344 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4052 u14 14) u78 78),Z7248,(R u65 Z233 65)⟩,⟨Z1169,Z4968,Z1169,Z1169⟩,⟨(R Z1920 u103 103),(R Z5627 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2877 120),Z6500,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z506 u78 78),Z4246,(R (R Z7482 u64 64) u80 80),(R Z506 u78 78)⟩,⟨Z1360,(R (R Z5100 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2207,Z5996,Z2207,Z2207⟩,⟨Z3196,(R Z6710 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4737 u72 72),Z7691,(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),Z5217,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2384 45),(R Z6166 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3505,(R Z6882 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3800,(R Z7078 u80 80),Z88⟩,⟨Z1030,(R (R Z4876 u72 72) u103 103),Z1030,Z1030⟩,⟨Z1756,Z5448,Z1756,Z1756⟩,⟨Z2626,Z6384,Z2626,Z2626⟩⟩,⟨⟨Z308,(R (R Z4124 u14 14) u78 78),(R (R Z7342 u64 64) u88 88),Z308⟩,⟨Z1203,Z5007,Z1203,Z1203⟩,⟨Z1967,Z5693,Z1967,Z1967⟩,⟨(R u60 Z2962 60),Z6550,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z537,Z4318,Z7517,Z537⟩,⟨Z1396,(R (R Z5121 u14 14) u78 78),Z1396,Z1396⟩,⟨(R u44 Z2247 44),(R Z6042 u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u120 Z3310 120),Z6737,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4757 u14 14) u72 72) u78 78),Z7757,(R Z773 u80 80)⟩,⟨(R u29 Z1504 29),Z5261,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u104 Z2475 104),Z6210,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3564,(R Z6916 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,Z7122,(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),(R (R Z4915 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1814 u103 103),Z5509,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2756 u56 56),Z6426,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z354,(R (R Z4151 u14 14) u78 78),(R (R Z7422 u64 64) u80 80),Z354⟩,⟨(R u93 Z1293 93),(R (R Z5060 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),Z5772,(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6590,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z557,Z4382,(R Z7604 u64 64),Z557⟩,⟨(R u60 Z1423 60),(R (R Z5143 u14 14) u78 78),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2301 45),Z6082,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3357,(R Z6784 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4778 u72 72),Z7844,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z5319 u20 20) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z6256,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3617,Z6949,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R Z6959 u88 88),(R u1 Z4 1)⟩,⟨(R Z905 u20 20),(R (R Z4787 u20 20) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1580 93),(R Z5330 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),Z6274,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z141,Z3878,Z7143,Z141⟩,⟨Z1106,Z4923,Z1106,Z1106⟩,⟨Z1821,(R Z5524 u103 103),Z1821,Z1821⟩,⟨(R u120 Z2763 120),Z6436,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z361,(R (R Z4156 u14 14) u78 78),(R (R Z7429 u80 80) u88 88),Z361⟩,⟨Z1315,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1315,Z1315⟩,⟨(R u109 Z2116 109),(R Z5823 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6600 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z565,Z4414,(R Z7633 u88 88),Z565⟩,⟨(R Z1434 u20 20),(R (R Z5151 u14 14) u78 78),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2314 109),Z6092,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3375,(R (R Z6792 u64 64) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,Z6992,(R u65 Z29 65)⟩,⟨Z934,(R Z4815 u72 72),Z934,Z934⟩,⟨Z1639,(R Z5358 u20 20),Z1639,Z1639⟩,⟨(R u113 Z2553 113),(R Z6314 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z189 u72 72),(R Z3990 u72 72),(R Z7214 u64 64),(R Z189 u72 72)⟩,⟨(R Z1145 u88 88),(R Z4947 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1856 104),Z5587,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2807 63),(R Z6476 u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z475,Z4194,(R Z7451 u80 80),Z475⟩,⟨Z1347,(R (R (R Z5086 u14 14) u20 20) u78 78),Z1347,Z1347⟩,⟨(R Z2184 u108 108),Z5974,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6684,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u44 Z584 44),Z4534,(R Z7675 u88 88),(R u44 Z584 44)⟩,⟨(R Z1465 u124 124),(R (R Z5181 u14 14) u78 78),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2332 45),Z6132,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3467,Z6846,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R Z7038 u80 80),(R u65 Z62 65)⟩,⟨Z984,(R Z4847 u72 72),Z984,Z984⟩,⟨Z1712,Z5422,Z1712,Z1712⟩,⟨(R u49 Z2591 49),(R Z6354 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z268 u14 14),Z4078,Z7281,(R Z268 u14 14)⟩,⟨Z1186,Z4980,Z1186,Z1186⟩,⟨Z1943,Z5656,Z1943,Z1943⟩,⟨Z2893,Z6518,Z2893,Z2893⟩⟩,⟨⟨(R Z511 u78 78),(R Z4266 u20 20),(R (R Z7488 u64 64) u80 80),(R Z511 u78 78)⟩,⟨Z1370,(R (R Z5106 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2231,Z6014,Z2231,Z2231⟩,⟨Z3207,(R Z6719 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4743 u72 72) u103 103),(R Z7704 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5227 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),Z6180,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3533,Z6888,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,(R Z7095 u88 88),(R u1 Z99 1)⟩,⟨(R Z1038 u88 88),(R (R Z4904 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1763,Z5464,Z1763,Z1763⟩,⟨(R u120 Z2667 120),Z6394,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z323,(R (R Z4134 u14 14) u78 78),(R Z7397 u64 64),Z323⟩,⟨(R (R Z1223 u20 20) u56 56),Z5027,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1994,Z5712,Z1994,Z1994⟩,⟨Z2990,Z6560,Z2990,Z2990⟩⟩,⟨⟨Z543,Z4334,Z7534,Z543⟩,⟨Z1408,(R (R Z5129 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6052,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3320,Z6744,Z3320,Z3320⟩⟩,⟨⟨Z784,(R (R (R Z4762 u14 14) u72 72) u78 78),Z7785,Z784⟩,⟨(R u93 Z1528 93),(R Z5285 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2495 49),Z6220,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3578,(R (R Z6934 u80 80) u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R Z6971 u88 88),(R u1 Z13 1)⟩,⟨Z920,(R (R Z4793 u20 20) u72 72),Z920,Z920⟩,⟨(R u93 Z1591 93),(R Z5334 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),Z6288,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3882,(R Z7171 u64 64),(R Z164 u20 20)⟩,⟨Z1111,Z4927,Z1111,Z1111⟩,⟨Z1828,(R Z5534 u103 103),Z1828,Z1828⟩,⟨(R u120 Z2771 120),Z6444,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z370,(R (R Z4162 u14 14) u78 78),(R (R (R Z7433 u64 64) u80 80) u88 88),Z370⟩,⟨Z1327,(R (R Z5071 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2136,Z5902,Z2136,Z2136⟩,⟨(R (R Z3050 u124 124) u127 127),Z6660,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z570,Z4442,(R Z7641 u88 88),Z570⟩,⟨Z1444,(R (R Z5158 u14 14) u78 78),Z1444,Z1444⟩,⟨(R u109 Z2319 109),Z6102,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3392,Z6813,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R Z7000 u64 64),(R u65 Z34 65)⟩,⟨(R Z959 u20 20),(R Z4819 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1655 u80 80),(R (R Z5374 u20 20) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2557 113),(R Z6330 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z193 u72 72),(R Z3998 u72 72),(R Z7227 u88 88),(R Z193 u72 72)⟩,⟨Z1154,Z4955,Z1154,Z1154⟩,⟨(R Z1868 u108 108),(R Z5600 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6484 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z485 u14 14),Z4202,(R Z7459 u80 80),(R Z485 u14 14)⟩,⟨Z1353,(R (R Z5091 u14 14) u78 78),Z1353,Z1353⟩,⟨(R Z2188 u108 108),(R Z5982 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3158,Z6692,Z3158,Z3158⟩⟩,⟨⟨Z599,Z4656,(R Z7680 u88 88),Z599⟩,⟨(R u29 Z1474 29),(R Z5196 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),Z6148,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3493,Z6854,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R Z7069 u80 80),(R u65 Z66 65)⟩,⟨Z1017,(R Z4853 u72 72),Z1017,Z1017⟩,⟨Z1735,Z5429,Z1735,Z1735⟩,⟨(R u113 Z2605 113),Z6362,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4094,(R Z7298 u80 80),(R (R Z294 u72 72) u78 78)⟩,⟨Z1194,Z4991,Z1194,Z1194⟩,⟨(R u104 Z1954 104),Z5666,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2928 113),Z6528,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z522,(R Z4294 u20 20),(R Z7503 u88 88),Z522⟩,⟨Z1382,(R (R Z5110 u14 14) u78 78),Z1382,Z1382⟩,⟨(R Z2237 u108 108),Z6022,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6726,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z747,(R Z4749 u72 72),Z7730,Z747⟩,⟨(R u93 Z1496 93),Z5240,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),(R Z6188 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3543,Z6895,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R Z7109 u88 88),(R u1 Z103 1)⟩,⟨Z1042,(R (R Z4908 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1788,Z5479,Z1788,Z1788⟩,⟨(R u113 Z2708 113),(R Z6402 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z343,(R (R Z4140 u14 14) u78 78),(R Z7406 u80 80),Z343⟩,⟨Z1254,Z5037,Z1254,Z1254⟩,⟨(R Z1999 u40 40),(R Z5727 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2994 u124 124),(R Z6568 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z547,Z4346,(R Z7573 u88 88),Z547⟩,⟨Z1412,(R (R Z5133 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6060,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3333,(R Z6749 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z794,(R Z4769 u72 72),(R Z7793 u64 64),Z794⟩,⟨(R u93 Z1535 93),Z5296,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z6238,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3594,(R Z6940 u80 80),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z6977 u88 88),(R u65 Z21 65)⟩,⟨Z924,(R Z4800 u72 72),Z924,Z924⟩,⟨Z1611,(R Z5342 u20 20),Z1611,Z1611⟩,⟨(R u49 Z2529 49),(R Z6298 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z175,Z3886,(R Z7191 u80 80),Z175⟩,⟨Z1120,Z4932,Z1120,Z1120⟩,⟨(R u44 Z1838 44),(R Z5543 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 Z2775 120),(R Z6452 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z406,(R (R Z4168 u14 14) u78 78),(R Z7439 u80 80),Z406⟩,⟨Z1331,(R (R (R Z5076 u14 14) u20 20) u78 78),Z1331,Z1331⟩,⟨(R u44 Z2152 44),Z5958,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 Z3056 60),Z6668,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u44 Z575 44),Z4476,(R Z7647 u88 88),(R u44 Z575 44)⟩,⟨Z1451,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1451,Z1451⟩,⟨(R u109 Z2323 109),(R Z6112 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3417,(R Z6824 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3726,(R Z7008 u64 64),(R u1 Z38 1)⟩,⟨Z968,(R Z4828 u72 72),Z968,Z968⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5392 u20 20) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6340 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z218,(R Z4028 u72 72),Z7239,Z218⟩,⟨Z1161,Z4961,Z1161,Z1161⟩,⟨(R u109 Z1905 109),Z5610,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2871 120),Z6494,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z500,(R Z4224 u103 103),(R Z7477 u80 80),Z500⟩,⟨Z1357,(R (R Z5095 u14 14) u78 78),Z1357,Z1357⟩,⟨(R u44 Z2199 44),Z5990,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6700 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4734 u72 72),(R (R Z7686 u64 64) u88 88),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),Z5208,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2361 109),Z6158,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3500,(R Z6873 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R Z7073 u80 80),(R u65 Z70 65)⟩,⟨Z1024,(R Z4866 u72 72),Z1024,Z1024⟩,⟨Z1753,Z5441,Z1753,Z1753⟩,⟨(R u113 Z2615 113),Z6378,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4114,(R Z7308 u88 88),(R Z298 u78 78)⟩,⟨(R Z1198 u88 88),Z5000,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z1963 104),Z5674,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2946,Z6536,Z2946,Z2946⟩⟩,⟨⟨Z533,Z4314,(R Z7509 u88 88),Z533⟩,⟨Z1388,(R (R Z5118 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2241,Z6030,Z2241,Z2241⟩,⟨(R u120 Z3304 120),(R Z6733 u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z768,(R (R (R Z4754 u14 14) u72 72) u78 78),Z7739,Z768⟩,⟨Z1500,Z5252,Z1500,Z1500⟩,⟨(R u44 Z2448 44),Z6196,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3550,(R Z6900 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R (R Z7117 u64 64) u88 88),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),(R (R Z4912 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1800,Z5492,Z1800,Z1800⟩,⟨Z2734,Z6412,Z2734,Z2734⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4147 u14 14) u78 78),(R Z7412 u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),(R (R (R Z5057 u14 14) u20 20) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5745,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z2999,Z6584,Z2999,Z2999⟩⟩,⟨⟨Z554,Z4370,Z7591,Z554⟩,⟨(R u60 Z1417 60),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u44 Z2264 44),Z6068,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3351,(R (R Z6781 u80 80) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4773 u72 72),Z7840,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5315 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R Z6248 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3614,(R (R Z6945 u64 64) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,Z6983,(R u65 Z25 65)⟩,⟨Z930,(R (R Z4805 u72 72) u103 103),Z930,Z930⟩,⟨(R Z1629 u64 64),(R Z5352 u20 20),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2549 113),(R Z6306 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z182,(R (R (R Z3978 u14 14) u72 72) u78 78),(R Z7200 u80 80),Z182⟩,⟨Z1140,(R Z4941 u20 20),Z1140,Z1140⟩,⟨Z1848,(R Z5560 u103 103),Z1848,Z1848⟩,⟨Z2780,(R Z6460 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4182 u14 14) u78 78),(R (R Z7443 u64 64) u80 80),(R u65 Z441 65)⟩,⟨Z1342,(R (R (R (R Z5080 u14 14) u20 20) u78 78) u103 103),Z1342,Z1342⟩,⟨Z2179,Z5966,Z2179,Z2179⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6678,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u44 Z580 44),Z4520,(R Z7655 u88 88),(R u44 Z580 44)⟩,⟨(R Z1461 u124 124),(R (R Z5172 u14 14) u78 78),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2328 109),(R Z6122 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3462,Z6833,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,Z7029,(R u1 Z42 1)⟩,⟨Z972,(R Z4836 u72 72),Z972,Z972⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5410 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z6346 u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4058 u20 20),Z7255,(R u65 Z239 65)⟩,⟨Z1171,Z4970,Z1171,Z1171⟩,⟨Z1924,(R Z5630 u103 103),Z1924,Z1924⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6510,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4254 u20 20),(R Z7484 u80 80),(R Z507 u78 78)⟩,⟨Z1362,(R (R Z5102 u14 14) u78 78),Z1362,Z1362⟩,⟨Z2209,Z6006,Z2209,Z2209⟩,⟨Z3197,(R Z6712 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z618,(R Z4738 u72 72),Z7695,Z618⟩,⟨(R u93 Z1488 93),Z5220,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6168 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3506,(R Z6883 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R Z7079 u80 80),(R u1 Z89 1)⟩,⟨Z1031,(R (R Z4878 u72 72) u103 103),Z1031,Z1031⟩,⟨Z1759,Z5449,Z1759,Z1759⟩,⟨Z2628,Z6386,Z2628,Z2628⟩⟩,⟨⟨Z309,(R (R (R Z4126 u14 14) u20 20) u78 78),Z7344,Z309⟩,⟨Z1204,Z5010,Z1204,Z1204⟩,⟨Z1969,Z5700,Z1969,Z1969⟩,⟨Z2978,Z6552,Z2978,Z2978⟩⟩,⟨⟨Z538,Z4319,Z7520,Z538⟩,⟨Z1401,(R (R Z5122 u14 14) u78 78),Z1401,Z1401⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z6044 u80 80),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6738,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4758 u14 14) u72 72) u78 78),(R Z7758 u64 64),(R Z774 u80 80)⟩,⟨(R u29 Z1505 29),Z5263,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6212,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3566,Z6930,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,Z7125,(R u65 Z127 65)⟩,⟨Z1095,(R (R Z4916 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1815,Z5514,Z1815,Z1815⟩,⟨(R Z2757 u56 56),Z6428,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z355,(R (R Z4152 u14 14) u78 78),(R (R Z7423 u80 80) u88 88),Z355⟩,⟨(R u93 Z1299 93),(R (R Z5061 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),(R Z5789 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3009 60),Z6592,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z559,Z4384,Z7625,Z559⟩,⟨Z1425,(R (R Z5146 u14 14) u78 78),Z1425,Z1425⟩,⟨(R u45 Z2305 45),Z6084,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3359,(R Z6787 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4779 u72 72),Z7846,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5321 u20 20),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2516 113),Z6258,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3618,Z6950,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,Z6962,(R u1 Z5 1)⟩,⟨(R Z906 u20 20),(R (R Z4788 u20 20) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1581 93),(R Z5331 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z6278,Z2522,Z2522⟩⟩,⟨⟨Z159,Z3879,Z7160,Z159⟩,⟨Z1107,Z4924,Z1107,Z1107⟩,⟨Z1822,Z5526,Z1822,Z1822⟩,⟨(R u120 Z2764 120),Z6438,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z364,(R (R (R Z4158 u14 14) u78 78) u103 103),(R (R Z7430 u80 80) u88 88),Z364⟩,⟨Z1321,(R (R Z5066 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u109 Z2121 109),(R Z5830 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6654,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z566,Z4416,(R Z7637 u88 88),Z566⟩,⟨Z1440,(R (R Z5152 u14 14) u78 78),Z1440,Z1440⟩,⟨(R u109 Z2316 109),Z6094,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3382,(R Z6794 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,Z6995,(R u65 Z30 65)⟩,⟨Z936,(R Z4816 u72 72),Z936,Z936⟩,⟨Z1645,(R Z5363 u20 20),Z1645,Z1645⟩,⟨(R u113 Z2554 113),(R Z6316 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z190 u72 72),(R Z3991 u72 72),Z7217,(R Z190 u72 72)⟩,⟨Z1146,Z4952,Z1146,Z1146⟩,⟨(R u104 Z1857 104),Z5592,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2810 u56 56),(R Z6478 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z481 u14 14),Z4196,(R (R Z7452 u64 64) u80 80),(R Z481 u14 14)⟩,⟨Z1348,(R (R Z5088 u14 14) u78 78),Z1348,Z1348⟩,⟨(R Z2185 u108 108),Z5976,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6686 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u44 Z585 44),Z4536,(R Z7676 u88 88),(R u44 Z585 44)⟩,⟨(R u29 Z1468 29),(R (R Z5185 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),Z6134,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3488,(R Z6847 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R Z7053 u80 80),(R u65 Z63 65)⟩,⟨Z985,(R Z4849 u72 72),Z985,Z985⟩,⟨Z1723,(R Z5423 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2602 113),(R Z6356 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z270,Z4080,Z7285,Z270⟩,⟨Z1187,(R Z4983 u103 103),Z1187,Z1187⟩,⟨(R Z1946 u40 40),Z5657,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2895 49),Z6520,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,(R Z4270 u20 20),(R Z7489 u88 88),Z512⟩,⟨Z1374,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1374,Z1374⟩,⟨Z2232,Z6016,Z2232,Z2232⟩,⟨Z3208,Z6720,Z3208,Z3208⟩⟩,⟨⟨Z724,(R Z4744 u72 72),Z7720,Z724⟩,⟨(R u93 Z1493 93),Z5228,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6182,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3536,(R Z6889 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3820,(R Z7106 u64 64),(R u1 Z100 1)⟩,⟨Z1039,(R (R (R Z4905 u14 14) u20 20) u78 78),Z1039,Z1039⟩,⟨Z1765,(R Z5465 u103 103),Z1765,Z1765⟩,⟨(R u120 Z2673 120),Z6396,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z324,(R (R Z4135 u14 14) u78 78),(R (R Z7399 u80 80) u88 88),Z324⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5029 u103 103),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1995,Z5720,Z1995,Z1995⟩,⟨Z2991,Z6562,Z2991,Z2991⟩⟩,⟨⟨Z544,Z4336,(R Z7538 u64 64),Z544⟩,⟨Z1409,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1409,Z1409⟩,⟨(R u44 Z2253 44),(R Z6054 u88 88),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3321,Z6746,Z3321,Z3321⟩⟩,⟨⟨Z785,(R (R (R Z4763 u14 14) u72 72) u78 78),(R Z7786 u64 64),Z785⟩,⟨(R u93 Z1530 93),(R Z5286 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),Z6224,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3585,(R Z6935 u80 80),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z6972 u88 88),(R u1 Z18 1)⟩,⟨Z921,(R (R Z4794 u20 20) u72 72),Z921,Z921⟩,⟨(R u93 Z1593 93),(R Z5335 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),(R Z6292 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3883,(R Z7172 u64 64),(R Z165 u20 20)⟩,⟨Z1114,Z4928,Z1114,Z1114⟩,⟨(R u44 Z1832 44),Z5535,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2772 120),(R Z6446 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z374,(R (R Z4163 u14 14) u78 78),(R Z7434 u80 80),Z374⟩,⟨Z1328,(R (R (R Z5073 u14 14) u20 20) u78 78),Z1328,Z1328⟩,⟨(R u44 Z2147 44),(R Z5906 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3051 u127 127),Z6662,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u44 Z572 44),Z4462,(R (R Z7642 u64 64) u88 88),(R u44 Z572 44)⟩,⟨Z1445,(R (R Z5159 u14 14) u78 78),Z1445,Z1445⟩,⟨(R u109 Z2320 109),Z6106,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3395,(R Z6819 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3688,Z7003,Z35⟩,⟨(R Z960 u20 20),(R Z4820 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5375 u20 20),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R Z6334 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,(R Z4002 u72 72),(R Z7233 u88 88),Z194⟩,⟨Z1155,Z4956,Z1155,Z1155⟩,⟨Z1871,Z5601,Z1871,Z1871⟩,⟨(R u120 Z2867 120),(R Z6486 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z488,Z4208,(R (R Z7460 u64 64) u80 80),Z488⟩,⟨Z1354,(R (R Z5092 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2189,(R Z5984 u88 88),Z2189,Z2189⟩,⟨(R (R Z3179 u61 61) u64 64),Z6694,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z605,Z4666,(R Z7683 u88 88),Z605⟩,⟨(R u29 Z1475 29),(R Z5197 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2357 109),Z6150,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3495,(R Z6855 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R (R Z7070 u80 80) u88 88),(R u65 Z67 65)⟩,⟨Z1018,(R Z4854 u72 72),Z1018,Z1018⟩,⟨Z1736,Z5432,Z1736,Z1736⟩,⟨(R u113 Z2612 113),Z6364,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4096,(R Z7304 u80 80),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1195 u88 88),(R Z4994 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1956,Z5667,Z1956,Z1956⟩,⟨(R u113 Z2933 113),(R Z6530 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z528,(R Z4296 u20 20),(R Z7506 u88 88),Z528⟩,⟨Z1383,(R (R Z5113 u14 14) u78 78),Z1383,Z1383⟩,⟨(R Z2238 u108 108),Z6024,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6728,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z748,(R (R (R Z4751 u14 14) u72 72) u78 78),(R Z7732 u64 64),Z748⟩,⟨(R u93 Z1497 93),Z5241,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2412 109),Z6190,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3545,Z6896,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R Z7112 u88 88),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),(R (R Z4909 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,(R Z5483 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2713 113),(R Z6404 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4142 u14 14) u78 78),(R Z7409 u80 80),(R Z347 u72 72)⟩,⟨(R u29 Z1255 29),Z5040,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2001 u40 40),Z5733,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2995 u124 124),Z6578,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z548,Z4350,(R Z7576 u88 88),Z548⟩,⟨Z1413,(R (R Z5136 u14 14) u78 78),Z1413,Z1413⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6062,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3335,Z6753,Z3335,Z3335⟩⟩,⟨⟨Z795,(R Z4770 u72 72),Z7794,Z795⟩,⟨Z1553,Z5305,Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z6242,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3595,(R Z6941 u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z6979 u88 88),(R u65 Z22 65)⟩,⟨Z926,(R Z4802 u72 72),Z926,Z926⟩,⟨Z1623,(R Z5345 u20 20),Z1623,Z1623⟩,⟨(R u49 Z2530 49),(R Z6300 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z176,(R Z3973 u72 72),(R Z7192 u80 80),Z176⟩,⟨Z1127,Z4935,Z1127,Z1127⟩,⟨(R Z1841 u40 40),Z5544,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u120 Z2776 120),(R Z6454 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4170 u14 14) u78 78),(R Z7440 u80 80),(R u1 Z408 1)⟩,⟨Z1335,(R (R (R Z5077 u14 14) u20 20) u78 78),Z1335,Z1335⟩,⟨Z2156,Z5960,Z2156,Z2156⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z6672 u64 64),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z576,Z4492,(R Z7649 u88 88),Z576⟩,⟨Z1453,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1453,Z1453⟩,⟨(R u109 Z2324 109),Z6114,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3422,(R (R Z6828 u64 64) u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,Z7024,(R u1 Z39 1)⟩,⟨Z969,(R (R Z4830 u72 72) u103 103),Z969,Z969⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5397 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6341 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4050 u14 14) u78 78),Z7242,(R u65 Z221 65)⟩,⟨Z1165,Z4964,Z1165,Z1165⟩,⟨(R u109 Z1906 109),Z5620,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6496,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z501,Z4232,(R (R Z7478 u64 64) u80 80),Z501⟩,⟨Z1358,(R (R Z5096 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2203,Z5992,Z2203,Z2203⟩,⟨(R Z3183 u61 61),(R Z6706 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4735 u20 20) u72 72),(R (R Z7687 u64 64) u88 88),(R Z615 u108 108)⟩,⟨(R u93 Z1485 93),Z5212,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),Z6162,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3501,Z6875,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R Z7076 u80 80),(R u65 Z71 65)⟩,⟨Z1025,(R (R Z4868 u72 72) u103 103),Z1025,Z1025⟩,⟨Z1754,Z5443,Z1754,Z1754⟩,⟨(R u113 Z2616 113),Z6380,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4122 u14 14) u78 78),Z7330,(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1199 u88 88),Z5003,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z1965 104),Z5675,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u60 Z2958 60),Z6546,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z534,Z4315,(R Z7510 u88 88),Z534⟩,⟨Z1394,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1394,Z1394⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6034,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u120 Z3305 120),Z6735,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4755 u14 14) u72 72) u78 78),(R Z7740 u64 64),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),Z5253,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2459 u40 40) u64 64),Z6198,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3555,(R Z6902 u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,Z7118,(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4913 u14 14) u78 78) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1812 u103 103),Z5494,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2743,Z6414,Z2743,Z2743⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4148 u14 14) u78 78),(R Z7419 u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z5058 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5766 u103 103),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6586,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z555,Z4374,(R Z7596 u64 64),Z555⟩,⟨Z1419,(R (R Z5141 u14 14) u78 78),Z1419,Z1419⟩,⟨(R u45 Z2297 45),Z6078,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3352,(R Z6782 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4774 u72 72),(R Z7841 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5316 u20 20),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2513 113),Z6252,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3615,(R Z6947 u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,Z6987,(R u65 Z26 65)⟩,⟨Z931,(R Z4808 u72 72),Z931,Z931⟩,⟨(R Z1630 u64 64),(R Z5353 u20 20),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2550 113),(R Z6308 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z183,(R (R (R Z3979 u14 14) u72 72) u78 78),(R (R Z7201 u64 64) u80 80),Z183⟩,⟨(R Z1142 u88 88),(R Z4942 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1850 104),(R Z5561 u103 103),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2785,(R Z6470 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4183 u14 14) u78 78),(R Z7444 u80 80),(R u65 Z447 65)⟩,⟨Z1343,(R (R (R Z5081 u14 14) u20 20) u78 78),Z1343,Z1343⟩,⟨Z2180,Z5968,Z2180,Z2180⟩,⟨(R u60 Z3067 60),Z6680,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4524 u103 103),(R Z7658 u88 88),(R u44 Z581 44)⟩,⟨(R Z1462 u124 124),(R (R Z5173 u14 14) u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2329,(R Z6124 u88 88),Z2329,Z2329⟩,⟨Z3463,Z6839,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R Z7030 u64 64),(R u1 Z43 1)⟩,⟨Z979,(R (R Z4841 u72 72) u103 103),Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5418,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z6348 u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z4062,Z7259,Z244⟩,⟨Z1172,(R Z4971 u103 103),Z1172,Z1172⟩,⟨Z1930,Z5633,Z1930,Z1930⟩,⟨(R u120 (R u104 Z2880 104) 120),Z6512,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4258 u20 20),(R (R Z7485 u64 64) u80 80),(R Z508 u78 78)⟩,⟨Z1363,(R (R Z5103 u14 14) u78 78),Z1363,Z1363⟩,⟨Z2215,Z6008,Z2215,Z2215⟩,⟨Z3202,Z6713,Z3202,Z3202⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4739 u72 72),(R Z7696 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),Z5223,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6170,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3527,Z6885,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,(R Z7080 u80 80),(R u1 Z90 1)⟩,⟨Z1035,(R (R Z4881 u72 72) u103 103),Z1035,Z1035⟩,⟨Z1760,(R Z5456 u103 103),Z1760,Z1760⟩,⟨(R (R Z2651 u20 20) u56 56),Z6388,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z310,(R (R (R Z4128 u14 14) u20 20) u78 78),Z7353,Z310⟩,⟨Z1209,Z5014,Z1209,Z1209⟩,⟨Z1975,(R Z5709 u103 103),Z1975,Z1975⟩,⟨Z2979,Z6554,Z2979,Z2979⟩⟩,⟨⟨Z539,Z4322,Z7522,Z539⟩,⟨Z1404,(R (R Z5125 u14 14) u78 78),Z1404,Z1404⟩,⟨(R u44 Z2249 44),Z6046,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3317,Z6739,Z3317,Z3317⟩⟩,⟨⟨Z776,(R (R (R Z4759 u14 14) u72 72) u78 78),Z7761,Z776⟩,⟨(R u29 Z1507 29),(R Z5269 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),Z6214,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3572,(R Z6931 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,Z7128,(R u65 Z128 65)⟩,⟨Z1096,(R (R Z4919 u14 14) u78 78),Z1096,Z1096⟩,⟨(R Z1817 u103 103),Z5516,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2758 u56 56),Z6430,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z356,(R (R Z4153 u14 14) u78 78),(R (R Z7424 u80 80) u88 88),Z356⟩,⟨Z1304,(R (R Z5062 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u45 Z2089 45),(R Z5794 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u63 Z3018 63),Z6594,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z560,Z4388,(R Z7629 u64 64),Z560⟩,⟨(R u60 Z1426 60),(R (R Z5148 u14 14) u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2306 45),Z6086,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3366,(R Z6788 u80 80),Z3366,Z3366⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4782 u72 72),(R Z7848 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5322 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z6260,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3619,Z6954,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,Z6966,(R u1 Z8 1)⟩,⟨(R Z907 u20 20),(R (R Z4789 u20 20) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1582 93),(R (R Z5332 u20 20) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),Z6280,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3880,Z7165,(R Z162 u20 20)⟩,⟨Z1108,Z4925,Z1108,Z1108⟩,⟨(R u44 Z1826 44),Z5527,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2768,Z6440,Z2768,Z2768⟩⟩,⟨⟨Z365,(R (R (R Z4159 u14 14) u78 78) u103 103),(R (R Z7431 u80 80) u88 88),Z365⟩,⟨Z1322,(R (R Z5067 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z5841,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6656,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z567,Z4422,(R Z7638 u88 88),Z567⟩,⟨Z1441,(R (R Z5155 u14 14) u78 78),Z1441,Z1441⟩,⟨(R u109 Z2317 109),(R Z6098 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3385,Z6801,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,Z6996,(R u65 Z31 65)⟩,⟨(R Z957 u20 20),(R Z4817 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5366 u20 20),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R Z6326 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z191,(R Z3994 u72 72),Z7218,Z191⟩,⟨(R Z1147 u88 88),Z4953,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1860,Z5593,Z1860,Z1860⟩,⟨(R u120 Z2817 120),(R Z6480 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z482 u14 14),Z4198,(R Z7455 u80 80),(R Z482 u14 14)⟩,⟨Z1349,(R (R Z5089 u14 14) u78 78),Z1349,Z1349⟩,⟨(R Z2186 u108 108),Z5978,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6688 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z593,Z4568,(R (R Z7677 u64 64) u88 88),Z593⟩,⟨(R u29 Z1469 29),(R Z5193 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2335 45),Z6136,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3489,Z6850,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R Z7056 u88 88),(R u65 Z64 65)⟩,⟨Z986,(R (R Z4851 u72 72) u103 103),Z986,Z986⟩,⟨Z1733,Z5424,Z1733,Z1733⟩,⟨(R u113 Z2603 113),Z6358,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z4084,(R (R Z7295 u80 80) u88 88),Z283⟩,⟨Z1192,Z4984,Z1192,Z1192⟩,⟨(R Z1948 u40 40),Z5658,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2921 113),Z6522,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z518,(R (R Z4281 u20 20) u103 103),(R Z7501 u88 88),Z518⟩,⟨Z1377,(R (R Z5108 u14 14) u78 78),Z1377,Z1377⟩,⟨Z2235,Z6018,Z2235,Z2235⟩,⟨Z3209,Z6721,Z3209,Z3209⟩⟩,⟨⟨Z729,(R Z4745 u72 72),Z7721,Z729⟩,⟨(R u93 Z1494 93),Z5229,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2397 45),Z6184,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3540,Z6891,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3821,(R Z7107 u88 88),(R u1 Z101 1)⟩,⟨(R Z1040 u88 88),(R (R Z4906 u14 14) u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1770,(R Z5473 u103 103),Z1770,Z1770⟩,⟨(R Z2678 u124 124),(R Z6398 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z325,(R (R Z4136 u14 14) u78 78),(R Z7400 u80 80),Z325⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z5030 u103 103),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1996,(R Z5725 u103 103),Z1996,Z1996⟩,⟨Z2992,Z6564,Z2992,Z2992⟩⟩,⟨⟨Z545,(R Z4338 u103 103),Z7559,Z545⟩,⟨Z1410,(R (R Z5131 u14 14) u78 78),Z1410,Z1410⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z6056 u88 88),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3323,(R Z6747 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z786,(R (R (R Z4766 u14 14) u72 72) u78 78),Z7789,Z786⟩,⟨(R u93 Z1531 93),(R Z5287 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6228,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3589,(R Z6936 u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z6973 u88 88),(R u65 Z19 65)⟩,⟨Z922,(R (R Z4797 u20 20) u72 72),Z922,Z922⟩,⟨(R Z1604 u127 127),(R Z5340 u20 20),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2527 49),(R Z6294 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3884,(R Z7173 u80 80),(R Z166 u20 20)⟩,⟨Z1116,(R Z4929 u103 103),Z1116,Z1116⟩,⟨(R u44 Z1833 44),Z5536,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2773 120),(R Z6448 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4166 u14 14) u78 78),(R Z7435 u80 80),(R Z375 u40 40)⟩,⟨Z1329,(R (R (R Z5074 u14 14) u20 20) u78 78),Z1329,Z1329⟩,⟨(R u44 Z2150 44),Z5954,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u60 Z3054 60),Z6664,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z573,Z4470,(R Z7643 u88 88),Z573⟩,⟨Z1447,(R (R Z5160 u14 14) u78 78),Z1447,Z1447⟩,⟨(R u109 Z2321 109),Z6108,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3397,(R Z6820 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,Z7004,(R u1 Z36 1)⟩,⟨Z962,(R Z4821 u72 72),Z962,Z962⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5376 u20 20),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2574,(R Z6336 u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z195 1),(R Z4008 u72 72),(R (R Z7237 u64 64) u88 88),(R u1 Z195 1)⟩,⟨Z1158,Z4957,Z1158,Z1158⟩,⟨(R u45 Z1873 45),Z5603,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2868 120),(R Z6488 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z489,Z4212,(R Z7475 u80 80),Z489⟩,⟨Z1355,(R (R Z5093 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u44 Z2197 44),Z5986,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6696,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4676,(R (R Z7684 u64 64) u88 88),(R Z612 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5200 u20 20) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),Z6154,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3496,Z6869,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R Z7071 u80 80),(R u65 Z68 65)⟩,⟨Z1019,(R Z4859 u72 72),Z1019,Z1019⟩,⟨Z1737,Z5433,Z1737,Z1737⟩,⟨(R u113 Z2613 113),Z6366,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4100,(R Z7305 u80 80),(R Z296 u72 72)⟩,⟨(R Z1196 u88 88),Z4996,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,Z5670,Z1957,Z1957⟩,⟨(R u113 Z2934 113),(R Z6532 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z529,(R Z4306 u20 20),(R Z7507 u88 88),Z529⟩,⟨Z1384,(R (R Z5116 u14 14) u78 78),Z1384,Z1384⟩,⟨(R Z2239 u108 108),(R Z6026 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6729,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z750,(R (R (R (R Z4752 u14 14) u20 20) u72 72) u78 78),Z7735,Z750⟩,⟨(R u93 Z1498 93),Z5242,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2421 109),Z6192,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3546,Z6897,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R Z7113 u88 88),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R (R Z4910 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1791,(R Z5486 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2719 113),Z6408,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4143 u14 14) u78 78),(R (R Z7410 u64 64) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1278,Z5042,Z1278,Z1278⟩,⟨(R Z2002 u40 40),Z5736,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2996 u124 124),Z6580,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z550,Z4352,(R (R Z7577 u64 64) u88 88),Z550⟩,⟨Z1414,(R (R Z5138 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6064,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3337,Z6759,Z3337,Z3337⟩⟩,⟨⟨Z796,(R Z4771 u72 72),(R Z7796 u64 64),Z796⟩,⟨(R u29 Z1554 29),(R Z5313 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z6244,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3596,(R Z6943 u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R Z6980 u88 88),(R u65 Z23 65)⟩,⟨Z927,(R Z4803 u72 72),Z927,Z927⟩,⟨Z1627,(R Z5347 u20 20),Z1627,Z1627⟩,⟨(R u49 Z2531 49),(R (R Z6302 u80 80) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z177,(R Z3974 u72 72),(R Z7193 u80 80),Z177⟩,⟨Z1128,(R Z4938 u20 20),Z1128,Z1128⟩,⟨(R u104 Z1845 104),Z5549,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2778,(R Z6456 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4171 u14 14) u78 78),(R Z7441 u80 80),(R u65 Z434 65)⟩,⟨Z1336,(R (R (R Z5078 u14 14) u20 20) u78 78),Z1336,Z1336⟩,⟨Z2170,Z5962,Z2170,Z2170⟩,⟨(R u60 Z3061 60),Z6674,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u44 Z578 44),Z4494,(R (R Z7651 u64 64) u88 88),(R u44 Z578 44)⟩,⟨Z1456,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1456,Z1456⟩,⟨(R u109 Z2325 109),Z6118,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3427,Z6829,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R Z7026 u64 64),(R u1 Z40 1)⟩,⟨Z970,(R Z4831 u72 72),Z970,Z970⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5401 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6342 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4051 u14 14) u78 78),Z7246,(R u65 Z232 65)⟩,⟨Z1167,Z4967,Z1167,Z1167⟩,⟨(R u109 Z1917 109),Z5623,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R u104 Z2874 104) 120),Z6498,(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z505,Z4236,(R Z7481 u80 80),Z505⟩,⟨Z1359,(R (R Z5097 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2204,Z5994,Z2204,Z2204⟩,⟨Z3195,(R Z6708 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4736 u72 72),Z7688,(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),Z5213,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z6164,Z2382,Z2382⟩,⟨Z3503,Z6876,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z87,Z3799,(R Z7077 u80 80),Z87⟩,⟨Z1029,(R Z4874 u72 72),Z1029,Z1029⟩,⟨Z1755,Z5444,Z1755,Z1755⟩,⟨(R u113 Z2617 113),Z6382,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,(R (R Z4123 u14 14) u78 78),(R Z7341 u88 88),Z300⟩,⟨Z1200,(R Z5004 u103 103),Z1200,Z1200⟩,⟨(R u104 Z1966 104),(R Z5682 u103 103),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u60 Z2959 60),Z6548,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z536,Z4316,(R (R Z7511 u64 64) u88 88),Z536⟩,⟨Z1395,(R (R Z5120 u14 14) u78 78),Z1395,Z1395⟩,⟨(R u44 Z2246 44),Z6038,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3306,(R Z6736 u88 88),Z3306,Z3306⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4756 u14 14) u72 72) u78 78),Z7754,(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5260 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u104 Z2469 104),Z6200,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3563,Z6903,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,Z7119,(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),(R (R Z4914 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1813 u103 103),Z5501,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2754,Z6416,Z2754,Z2754⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4150 u14 14) u78 78),(R Z7421 u80 80),(R Z352 u103 103)⟩,⟨(R u93 Z1292 93),(R (R Z5059 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5769,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6588,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z556,Z4378,Z7599,Z556⟩,⟨(R u60 Z1420 60),(R (R Z5142 u14 14) u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2299 45),Z6080,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3353,(R Z6783 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4777 u72 72),(R Z7842 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5317 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z6254,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3616,Z6948,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3674,Z6989,(R u65 Z27 65)⟩,⟨Z932,(R Z4813 u72 72),Z932,Z932⟩,⟨(R Z1631 u64 64),(R (R Z5355 u20 20) u103 103),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2551 113),(R Z6310 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z187,(R (R (R Z3980 u14 14) u72 72) u78 78),(R Z7203 u88 88),Z187⟩,⟨(R Z1143 u88 88),(R Z4945 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1851 104),Z5572,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2787,(R Z6472 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z455,(R (R Z4184 u14 14) u78 78),(R Z7447 u80 80),Z455⟩,⟨Z1344,(R (R (R Z5082 u14 14) u20 20) u78 78),Z1344,Z1344⟩,⟨Z2182,(R Z5970 u80 80),Z2182,Z2182⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6681,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z582,Z4528,(R (R Z7659 u64 64) u88 88),Z582⟩,⟨(R Z1463 u124 124),(R (R Z5176 u14 14) u78 78),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2330 45),Z6128,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3464,Z6842,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R Z7035 u64 64),(R u1 Z44 1)⟩,⟨Z980,(R Z4842 u72 72),Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5419,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),Z6350,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z4070,Z7262,Z247⟩,⟨Z1173,Z4977,Z1173,Z1173⟩,⟨Z1931,Z5645,Z1931,Z1931⟩,⟨(R u120 (R u104 Z2883 104) 120),Z6514,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z509,(R Z4262 u20 20),(R Z7486 u80 80),Z509⟩,⟨Z1368,(R (R Z5104 u14 14) u78 78),Z1368,Z1368⟩,⟨Z2229,Z6010,Z2229,Z2229⟩,⟨Z3205,Z6715,Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4740 u72 72),Z7699,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),Z5224,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2393 45),(R Z6174 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3528,(R Z6886 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R (R Z7081 u64 64) u80 80),(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),(R Z4887 u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1761,Z5457,Z1761,Z1761⟩,⟨(R u120 Z2660 120),Z6390,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z320,(R (R Z4130 u14 14) u78 78),Z7364,Z320⟩,⟨Z1215,Z5016,Z1215,Z1215⟩,⟨Z1989,Z5710,Z1989,Z1989⟩,⟨Z2982,Z6556,Z2982,Z2982⟩⟩,⟨⟨Z541,Z4326,(R Z7530 u64 64),Z541⟩,⟨Z1406,(R (R Z5127 u14 14) u78 78),Z1406,Z1406⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6048,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3318,Z6742,Z3318,Z3318⟩⟩,⟨⟨Z782,(R (R (R (R Z4760 u14 14) u72 72) u78 78) u103 103),(R Z7762 u64 64),Z782⟩,⟨(R u29 Z1509 29),Z5280,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2491 49),Z6216,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3574,(R Z6932 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,Z7131,(R u65 Z129 65)⟩,⟨Z1098,(R Z4921 u20 20),Z1098,Z1098⟩,⟨Z1818,Z5521,Z1818,Z1818⟩,⟨(R Z2760 u56 56),Z6432,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z358,(R (R Z4154 u14 14) u78 78),(R (R Z7425 u80 80) u88 88),Z358⟩,⟨Z1307,(R (R Z5063 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u109 Z2110 109),Z5802,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3041,Z6596,Z3041,Z3041⟩⟩,⟨⟨Z562,(R Z4392 u103 103),Z7630,Z562⟩,⟨(R u60 Z1429 60),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6088,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3372,(R Z6790 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z883,(R (R Z4784 u20 20) u72 72),Z7849,Z883⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5328 u20 20),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2518 113),Z6270,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3620,Z6956,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38614 ok38614)
