import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s32908 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 57349) (lf 57349)) (node (lf 11611234445) (lf 1144030862041055299) (lf 11611234445) (lf 11611234445)) (node (lf 12027736542807803314182) (lf 1130512367248523272) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807751488355205487820840) (lf 8560036922513145774088) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9740205152082650513412) (lf 3506557) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308953267) (lf 123156980039726) (lf 16308953267) (lf 16308953267)) (node (lf 8117504253868195217548) (lf 1130500273425743892) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 127552879132686) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 85767142006812) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558581) (lf 139653010145376) (lf 35737953558581) (lf 35737953558581)) (node (lf 135254024700054) (lf 1130531060959739942) (lf 135254024700054) (lf 135254024700054)) (node (lf 136905775538359) (lf 8560118009296671146032) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 125906229502117) (lf 1116991674574110772) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559197) (lf 1080958476085739564) (lf 12953559197) (lf 12953559197)) (node (lf 15101305041) (lf 13288824902) (lf 15101305041) (lf 15101305041)) (lf 3482023))) (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 91276186993368266130636814) (lf 94568469331996) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436416069) (lf 666609718919331852) (lf 5436416069) (lf 5436416069)) (node (lf 1117024664621449416) (lf 107761266884616) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1155085) (lf 11543273516) (lf 1155085) (lf 1155085)) (node (lf 134702591025331) (lf 105565330604086) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192783) (lf 9933119508) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175145169) (lf 114359142055956) (lf 16175145169) (lf 16175145169))) (node (node (lf 3825393685) (lf 100066497314856) (lf 3825393685) (lf 3825393685)) (node (lf 8120705081) (lf 783720896249823272) (lf 8120705081) (lf 8120705081)) (node (lf 1810643) (lf 1130517867491098672) (lf 1810643) (lf 1810643)) (node (lf 66528440393833) (lf 114361557975096) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 127005338427527) (lf 1116998271643877440) (lf 127005338427527) (lf 127005338427527)) (node (lf 516143) (lf 7527172400960118521908) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 15570526312) (lf 1892515) (lf 1892515)) (lf 3440925))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959783715651726) (lf 12080021544) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035269) (lf 1071941932861472780) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980517037) (lf 6789068428839538032652) (lf 16980517037) (lf 16980517037))) (node (node (lf 918828891447050372) (lf 13691543628) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 136352327729216) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 1071941933532561430) (lf 1745107) (lf 1745107)) (node (lf 68727597867061) (lf 108861718052886) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1279072875734867980) (lf 900827139401121836) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1007679) (lf 954862082686615592) (lf 1007679) (lf 1007679)) (node (lf 6510321741) (lf 1130531062167699512) (lf 6510321741) (lf 6510321741)) (node (lf 136905708339384) (lf 130855843250256) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 31339370061861) (lf 1135017070347386952) (lf 31339370061861) (lf 31339370061861)) (node (lf 1441187618913452080) (lf 7822338331533634011208) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 2007269) (lf 6051162634893771505672) (lf 2007269) (lf 2007269)) (lf 3211559))) (node (node (node (lf 4764852231) (lf 3375473) (lf 4764852231) (lf 4764852231)) (node (lf 11216124835161333678120) (lf 109962706092076) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1679437) (lf 1130512367651176462) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 8560027918612425900046) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659219) (lf 16643981379) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 138552156323916) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510330671253) (lf 1098968479434702884) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641074869) (lf 127554355527716) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1835200) (lf 954858789453594670) (lf 1835200) (lf 1835200)) (node (lf 1400987) (lf 1135023662652096552) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 1130537660042870852) (lf 16980353229) (lf 16980353229)) (lf 14093884496544902398014)) (node (node (lf 15772000427) (lf 1144026463994478659) (lf 15772000427) (lf 15772000427)) (node (lf 46734412161093) (lf 9372062998708729348180) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 8559955857719852957704) (lf 6912794663) (lf 6912794663)) (lf 3375413)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 12685025453) (lf 1144037461594194016) (lf 12685025453) (lf 12685025453)) (node (lf 1035937878814244998) (lf 1130531058946473992) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807751488355205353373736) (lf 7674638242969750470664) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 109960357789828) (lf 3408255) (lf 109960357789828) (lf 109960357789828)) (node (lf 64324987412517) (lf 139649654702126) (lf 64324987412517) (lf 64324987412517)) (node (lf 61028197556239) (lf 1130511268542185492) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129454063665) (lf 6493929535256949604372) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954862087519248530) (lf 1080949679992627228) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362543159) (lf 138555109113976) (lf 4362543159) (lf 4362543159)) (node (lf 794709) (lf 1130537658029604902) (lf 794709) (lf 794709)) (node (lf 16712130791) (lf 114361021104176) (lf 16712130791) (lf 16712130791))) (node (node (lf 1026915284114751620) (lf 864791194952532022) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16980091061) (lf 9371810776238875213870) (lf 16980091061) (lf 16980091061)) (node (lf 827427) (lf 1071971070926241872) (lf 827427) (lf 827427)) (lf 3211529))) (node (node (node (lf 872488965) (lf 3408207) (lf 872488965) (lf 872488965)) (node (lf 91277957943850287122137102) (lf 105563585773596) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 4899512329) (lf 747682759690207244) (lf 4899512329) (lf 4899512329)) (node (lf 16040943819) (lf 8560226073697495678984) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652997285959254020) (lf 13087653934) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103916265447573) (lf 116560447045686) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192777) (lf 1130494776001740822) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367650955440) (lf 9076536757075279380502) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 466967) (lf 112155286855720) (lf 466967) (lf 466967)) (node (lf 136902151184567) (lf 954857684640038952) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827027) (lf 1130534360165761072) (lf 1827027) (lf 1827027)) (node (lf 8121147449) (lf 134152767569976) (lf 8121147449) (lf 8121147449))) (node (node (lf 1035927981061849222) (lf 918844280247222307) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575599) (lf 9150539922645040398388) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1108016360619688046) (lf 1990819) (lf 1990819)) (lf 3359007))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 26941189365801) (lf 13690830888) (lf 26941189365801) (lf 26941189365801)) (node (lf 1044949476249747652) (lf 1107970729880502284) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15369609389) (lf 6493992581253686394892) (lf 15369609389) (lf 15369609389))) (node (node (lf 1171471) (lf 639043) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 13422411848) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728659) (lf 10067337238) (lf 1728659) (lf 1728659)) (node (lf 112434528969722038816768052) (lf 134150485868566) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14832345237) (lf 1116987276527599660) (lf 14832345237) (lf 14832345237)) (node (lf 1564861) (lf 918834384642424872) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1130537659237564472) (lf 8389369941) (lf 8389369941)) (lf 1040507)) (node (node (lf 57728185999397) (lf 112163272900684) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953559217) (lf 9298113886230101524552) (lf 12953559217) (lf 12953559217)) (node (lf 16443547813) (lf 8559919828922833928200) (lf 16443547813) (lf 16443547813)) (lf 3375405))) (node (node (node (lf 9597689991) (lf 3195253) (lf 9597689991) (lf 9597689991)) (node (lf 132504104607919) (lf 123156845821996) (lf 132504104607919) (lf 132504104607919)) (node (lf 12249052440094493458444) (lf 1130534357884059662) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507192090799) (lf 8560081961807954444302) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161207443) (lf 16913031292) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 16107044942) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364884) (lf 16845668388) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 134705544077493) (lf 8560081975002093977638) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 352291) (lf 1116988373153112110) (lf 352291) (lf 352291)) (node (lf 4362575925) (lf 7379481350381815316524) (lf 4362575925) (lf 4362575925)) (node (lf 6510338127) (lf 13154345028) (lf 6510338127) (lf 6510338127)) (lf 1148555360443678910)) (node (node (lf 1417261) (lf 136347495546947) (lf 1417261) (lf 1417261)) (node (lf 97926681115941660810297348) (lf 1130480481410842632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 7231799291609604079624) (lf 15638257831) (lf 15638257831)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1135043456478969976) (lf 1433647) (lf 1433647)) (node (lf 57729259987013) (lf 1130537656016338952) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803301) (lf 7674674271766769500168) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 112162266251316) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929465358) (lf 1130517865612050452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657386792661942320) (lf 6789149498030877360148) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1237015) (lf 1144003926019784732) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 783712100156768284) (lf 35737953542185) (lf 35737953542185)) (node (lf 794697) (lf 16845684774) (lf 794697) (lf 794697)) (node (lf 140204310421687) (lf 135251742343216) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 30239724216359) (lf 954863187500105782) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 9371846805035894243374) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 13959913552) (lf 1892581) (lf 1892581)) (lf 3178765))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 97318524477583) (lf 116558702215196) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729796874249) (lf 828747552983023628) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175161517) (lf 135249057988616) (lf 16175161517) (lf 16175161517))) (node (node (lf 112710479093899) (lf 12215148598) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915996881045) (lf 138550679928886) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556937) (lf 1130504671606538262) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662547) (lf 91269531746326) (lf 16443662547) (lf 16443662547))) (node (node (lf 466953) (lf 116561319460904) (lf 466953) (lf 466953)) (node (lf 136351858475188) (lf 900815587817930792) (lf 136351858475188) (lf 136351858475188)) (node (lf 1728715) (lf 16845766704) (lf 1728715) (lf 1728715)) (node (lf 136905775554793) (lf 108864805060676) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 22542605918217) (lf 109956397858883) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325167) (lf 8855392018564662329398) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 1130538762775740532) (lf 7047258149) (lf 7047258149)) (lf 3490079))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 62125695688745) (lf 16107044904) (lf 62125695688745) (lf 62125695688745)) (node (lf 1044949476249747592) (lf 698139315632504846) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1080992568731861164) (lf 101164465455116) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 95667109314694) (lf 14228676692) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407855638) (lf 136352864600136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852433477) (lf 1130500274499485732) (lf 7852433477) (lf 7852433477)) (node (lf 139104664576213) (lf 91270471270436) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 157236471513110) (lf 810743601377476654) (lf 157236471513110) (lf 157236471513110)) (node (lf 2056381) (lf 109956397858856) (lf 2056381) (lf 2056381)) (node (lf 8389369885) (lf 891820488761327684) (lf 8389369885) (lf 8389369885)) (lf 2056427)) (node (node (lf 57727649128457) (lf 1008918477656555596) (lf 57727649128457) (lf 57727649128457)) (node (lf 581699) (lf 1117004865827618892) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 6789041405042750504968) (lf 7986815079) (lf 7986815079)) (lf 3359023))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 131953275027628) (lf 139649520484396) (lf 131953275027628) (lf 131953275027628)) (node (lf 114912724082829) (lf 16845488142) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485231) (lf 8560117990604973473806) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3557007381) (lf 774708756574732316) (lf 3557007381) (lf 3557007381)) (node (lf 135801968320663) (lf 123159530176596) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577618119) (lf 1130504672680280102) (lf 16577618119) (lf 16577618119)) (node (lf 9150688575524852891828) (lf 9002839861568947552294) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1400995) (lf 819754099167117364) (lf 1400995) (lf 1400995)) (node (lf 4094074925) (lf 7379508371979579588652) (lf 4094074925) (lf 4094074925)) (node (lf 778319) (lf 1044943975603830854) (lf 778319) (lf 778319)) (lf 3162371)) (node (node (lf 90671650296583557193433100) (lf 139651063988302) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 125908377247941) (lf 747682759421771784) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781959) (lf 6125057697579801018376) (lf 16577781959) (lf 16577781959)) (lf 3391803)))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 61026184060943) (lf 1144050653250650179) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120453641) (lf 16845438984) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664621465828) (lf 101164197019656) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476787339) (lf 13087506460) (lf 11476787339) (lf 11476787339)) (node (lf 93091568007182266614972436) (lf 131953475846196) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53331750412365) (lf 1130534358286712852) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194289) (lf 101165002326036) (lf 16175194289) (lf 16175194289))) (node (node (lf 12282159251) (lf 95660598951971) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119913) (lf 7527172387765978988572) (lf 66524279119913) (lf 66524279119913)) (node (lf 778333) (lf 1130511270421233712) (lf 778333) (lf 778333)) (node (lf 17114783927) (lf 107764488110136) (lf 17114783927) (lf 17114783927))) (node (node (lf 88859811084653856798556166) (lf 1135007172595253302) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8523358271) (lf 8855392014166615818286) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 1099005862830047336) (lf 1876131) (lf 1876131)) (lf 3244303))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 138548935098396) (lf 131403384938639) (lf 131403384938639)) (node (lf 110514274869385) (lf 1130512367516958732) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980517093) (lf 7231763265011608305676) (lf 16980517093) (lf 16980517093))) (node (node (lf 112711552835717) (lf 13422362659) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759956) (lf 12885540928) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131955422757064) (lf 1130512368188047382) (lf 131955422757064) (lf 131955422757064)) (node (lf 16309182643) (lf 7231952421693516349462) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269899) (lf 139648916504616) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 1080959575597105192) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 1130512370469748792) (lf 1663131) (lf 1663131)) (node (lf 136905708437736) (lf 127556637229126) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 57727649128487) (lf 1080973869248479299) (lf 57727649128487) (lf 57727649128487)) (node (lf 11806208975238779568176) (lf 8855337980866691924032) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908965) (lf 16846340214) (lf 1908965) (lf 1908965)) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3309929) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446957) (lf 95669054717996) (lf 62126769446957) (lf 62126769446957)) (node (lf 15772262603) (lf 792718756098211854) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 9002677718788222386190) (lf 1957999) (lf 1957999))) (node (node (lf 11678113926) (lf 16107462768) (lf 11678113926) (lf 11678113926)) (node (lf 101717107957911) (lf 116561923440716) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319301) (lf 891802896575283236) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028053) (lf 8781478931584518651940) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1573020) (lf 900815587818102830) (lf 1573020) (lf 1573020)) (node (lf 2056383) (lf 1144024264971190312) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 1130531062973005892) (lf 15101304989) (lf 15101304989)) (lf 1711436586065559612)) (node (node (lf 3154468875) (lf 1117004865827602499) (lf 3154468875) (lf 3154468875)) (node (lf 1630403) (lf 1117009263874179150) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 78074452492296) (lf 7449927751) (lf 7449927751)) (lf 3178801))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 109962840309806) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 1130493676355878932) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080995317913796782) (lf 8560226076996030562318) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626131) (lf 819740898585133084) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 139652204838996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577519767) (lf 1130512369261789222) (lf 16577519767) (lf 16577519767)) (node (lf 69827109511223) (lf 114360350015526) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 88253503491431971867082756) (lf 98961281540148) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389107757) (lf 900814488709169196) (lf 8389107757) (lf 8389107757)) (node (lf 2089183) (lf 1098987171132375110) (lf 2089183) (lf 2089183)) (lf 3293443)) (node (node (lf 11068316684945203691532) (lf 1117009268907638868) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8412670170696942895236) (lf 828747552714588168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 90169080578056) (lf 1908841) (lf 1908841)) (lf 3350935))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 90117) (lf 90117)) (node (lf 103915728511141) (lf 1117015863829921888) (lf 103915728511141) (lf 103915728511141)) (node (lf 15503794375) (lf 936833943771676680) (lf 15503794375) (lf 15503794375)) (node (lf 108807456308923179341512744) (lf 8781397851398063046664) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9195012228) (lf 3539325) (lf 9195012228) (lf 9195012228)) (node (lf 8929043885775664726162) (lf 131953073193006) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806791) (lf 828747553519894548) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856913489) (lf 130851414065166) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283269) (lf 954852741669879836) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813353) (lf 136355548954736) (lf 31339772813353) (lf 31339772813353)) (node (lf 135254830006422) (lf 1071947981182058534) (lf 135254830006422) (lf 135254830006422)) (node (lf 140204444672231) (lf 101166881374256) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 125906229436549) (lf 1135006073083625524) (lf 125906229436549) (lf 125906229436549)) (node (lf 16980123837) (lf 1116987273641574444) (lf 16980123837) (lf 16980123837)) (node (lf 123709958095056) (lf 16845946950) (lf 123709958095056) (lf 123709958095056)) (lf 3514795))) (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169894) (lf 95667980976156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729796874309) (lf 1130484879725854732) (lf 57729796874309) (lf 57729796874309)) (node (lf 1958123) (lf 7674737322161552801800) (lf 1958123) (lf 1958123))) (node (node (lf 24740957888523) (lf 13087637548) (lf 24740957888523) (lf 24740957888523)) (node (lf 99517816152213) (lf 109963377180726) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 16845537300) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175145137) (lf 127553281785876) (lf 16175145137) (lf 16175145137))) (node (node (lf 188437) (lf 105564055535656) (lf 188437) (lf 188437)) (node (lf 8120639529) (lf 864785690750451752) (lf 8120639529) (lf 8120639529)) (node (lf 1810635) (lf 1044931880975925296) (lf 1810635) (lf 1810635)) (node (lf 8121147509) (lf 9003056044246666379320) (lf 8121147509) (lf 8121147509))) (node (node (lf 819750800901554310) (lf 1135012670153392192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8523341871) (lf 7822320306140008218676) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 16846225512) (lf 1990891) (lf 1990891)) (lf 3473693))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959783715618958) (lf 12214255656) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912455598217) (lf 1130534357749841932) (lf 114912455598217) (lf 114912455598217)) (node (lf 16174915757) (lf 81373255860236) (lf 16174915757) (lf 16174915757))) (node (node (lf 918828892453707914) (lf 13690830915) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339772796967) (lf 138551351017536) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309199059) (lf 1098963531296833558) (lf 16309199059) (lf 16309199059)) (node (lf 66528305913909) (lf 114359276273686) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164998020038557708) (lf 94568939372588) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 417835) (lf 1116991671687872552) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 1071957876786708536) (lf 8389402717) (lf 8389402717)) (node (lf 136905574121656) (lf 134154378182736) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 26940786647049) (lf 1144024264971190339) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575609) (lf 1080973869248528456) (lf 12953575609) (lf 12953575609)) (node (lf 1876165) (lf 6124949611188743929864) (lf 1876165) (lf 1876165)) (lf 3227943))) (node (node (node (lf 2617434119) (lf 3408241) (lf 2617434119) (lf 2617434119)) (node (lf 11216124835161333661736) (lf 112161729380396) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 44535388872717) (lf 936833944174329870) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438094895) (lf 6494001589552452780046) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12013707411) (lf 16644595832) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 139651667968076) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 1130537657895387172) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 134151425392676) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1335331) (lf 954870335063883822) (lf 1335331) (lf 1335331)) (node (lf 2056363) (lf 1117024657037197352) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 1107993270875504708) (lf 14832738461) (lf 14832738461)) (lf 14093884496544365527102)) (node (node (lf 11745452171) (lf 116553870327875) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115943860034904130) (lf 96767426125872) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040927463) (lf 81372987424776) (lf 16040927463) (lf 16040927463)) (lf 3391797)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 11879686285) (lf 1117024657037197379) (lf 11879686285) (lf 11879686285)) (node (lf 1646665) (lf 1071941932593037320) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 8560081958509419560968) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13422895238) (lf 3441023) (lf 13422895238) (lf 13422895238)) (node (lf 31339638464533) (lf 100067638165556) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028197523471) (lf 891797948303196180) (lf 61028197523471) (lf 61028197523471)) (node (lf 1657386792662138960) (lf 6789077440436839301140) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 954862087049461892) (lf 1116978477548462108) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023607) (lf 139654620758136) (lf 66524816023607) (lf 66524816023607)) (node (lf 696393) (lf 1107976778201088038) (lf 696393) (lf 696393)) (node (lf 136905775440055) (lf 127555160834096) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1026919682161262724) (lf 918834390481076278) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12684992669) (lf 7527172397661583638574) (lf 12684992669) (lf 12684992669)) (node (lf 843843) (lf 1130534362313244752) (lf 843843) (lf 843843)) (lf 3227913))) (node (node (node (lf 1409359877) (lf 3457359) (lf 1409359877) (lf 1409359877)) (node (lf 97318524510375) (lf 109961632350236) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259970569) (lf 1130494775330652172) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 8781587002582412951560) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887797121270128132100) (lf 12080930868) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973625493) (lf 123157516910646) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716465226540220488) (lf 792718756635082774) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7986913395) (lf 90170020102166) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825377289) (lf 112163272884264) (lf 3825377289) (lf 3825377289)) (node (lf 136902151184565) (lf 810743593928343592) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827019) (lf 1130537658700693552) (lf 1827019) (lf 1827019)) (node (lf 8121131113) (lf 135252279214136) (lf 8121131113) (lf 8121131113))) (node (node (lf 8486322024707295297670) (lf 918844280247222339) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114341567) (lf 7527136373262611120182) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 1130538762373087342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408159))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 639016) (lf 35737416622125) (lf 35737416622125)) (node (lf 936859236700815496) (lf 1130538755796418572) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16980222125) (lf 6789140486433576091660) (lf 16980222125) (lf 16980222125))) (node (node (lf 5301723147) (lf 1597518) (lf 5301723147) (lf 5301723147)) (node (lf 65424633258007) (lf 116561655005256) (lf 65424633258007) (lf 65424633258007)) (node (lf 1744981) (lf 16845553686) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 135249997512726) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14832345229) (lf 1135001675037114412) (lf 14832345229) (lf 14832345229)) (node (lf 1548467) (lf 1116992771199516712) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 1130538758749208632) (lf 6241820701) (lf 6241820701)) (lf 2072827)) (node (node (lf 57727112224777) (lf 954875282128011340) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953526449) (lf 9372026963314640552008) (lf 12953526449) (lf 12953526449)) (node (lf 15369543845) (lf 5460875831733246869512) (lf 15369543845) (lf 15369543845)) (lf 3391789))) (node (node (node (lf 10134560903) (lf 3309941) (lf 10134560903) (lf 10134560903)) (node (lf 132504104607917) (lf 131952938975276) (lf 132504104607917) (lf 132504104607917)) (node (lf 12249052438445024641036) (lf 1098963530759962638) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 140203907735783) (lf 8781442890692871716878) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7748434236364146507923) (lf 17046986878) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 16643981390) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098995421161226388) (lf 792724804284579878) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040563618513108) (lf 96768163708966) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 417827) (lf 1135002774548742190) (lf 417827) (lf 417827)) (node (lf 4362575917) (lf 783720898397323308) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 16845930564) (lf 8523620447) (lf 8523620447)) (lf 1148555360443547838)) (node (node (lf 26941055131685) (lf 136352529055822) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111747322053) (lf 698139315229851656) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 7674521149379438624776) (lf 16577847527) (lf 16577847527)) (lf 3408183)))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 1138823) (lf 1138823)) (node (lf 26941189316623) (lf 1135043453861691459) (lf 26941189316623) (lf 26941189316623)) (node (lf 40136939708425) (lf 1107970729612066824) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 8560117987306438590472) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9597722763) (lf 100066497421366) (lf 9597722763) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 12080234548) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644899552838074382) (lf 1044920335634071572) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657386792259289136) (lf 6789194534027151147028) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 188435) (lf 1144000075715338268) (lf 188435) (lf 188435)) (node (lf 4362543157) (lf 918820090991149084) (lf 4362543157) (lf 4362543157)) (node (lf 991329) (lf 828759098861748272) (lf 991329) (lf 991329)) (node (lf 16577880247) (lf 7674728341350577111096) (lf 16577880247) (lf 16577880247))) (node (node (lf 25841275035655) (lf 954863182198366262) (lf 25841275035655) (lf 25841275035655)) (node (lf 4362592311) (lf 7822338317239982850094) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 16846028880) (lf 1925349) (lf 1925349)) (lf 3195149))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221927) (lf 123155772080156) (lf 131403519221927) (lf 131403519221927)) (node (lf 7047028745) (lf 1130504670935449612) (lf 7047028745) (lf 7047028745)) (node (lf 16980467917) (lf 5460875833932270125068) (lf 16980467917) (lf 16980467917))) (node (node (lf 112711552835723) (lf 12214362166) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322458773) (lf 139650191573046) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178579145) (lf 882790749182656534) (lf 132505178579145) (lf 132505178579145)) (node (lf 16443662515) (lf 6789194535126662774806) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261038683465875464) (lf 123156241842216) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 136352328261814) (lf 918829986595848232) (lf 136352328261814) (lf 136352328261814)) (node (lf 2056403) (lf 882806692436803640) (lf 2056403) (lf 2056403)) (node (lf 136905775554745) (lf 114362363281476) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 57727112241189) (lf 109964249645128) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581121) (lf 7527172407557188288576) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 16375832692) (lf 7852564549) (lf 7852564549)) (lf 3522847))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 62126769446959) (lf 16643981352) (lf 62126769446959) (lf 62126769446959)) (node (lf 1044949476249731208) (lf 698140415144149006) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135039063197843628) (lf 8560226075896518934540) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 9597698182) (lf 15033720928) (lf 9597698182) (lf 9597698182)) (node (lf 93696104703966975552176150) (lf 138551887888456) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5704818709) (lf 828752501791981604) (lf 5704818709) (lf 5704818709)) (node (lf 139104664576181) (lf 6789194542823244169252) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 157236471513102) (lf 819750800632234030) (lf 157236471513102) (lf 157236471513102)) (node (lf 1564851) (lf 954873077803057192) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 1130512371275055172) (lf 15101305045) (lf 15101305045)) (lf 2072701)) (node (node (lf 57728185999369) (lf 1008918479804039244) (lf 57728185999369) (lf 57728185999369)) (node (lf 614467) (lf 1144026463994495052) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 7674485120582419595272) (lf 7047274567) (lf 7047274567)) (lf 3457327))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 131954281685166) (lf 98967723868206) (lf 131954281685166) (lf 131954281685166)) (node (lf 112713566560397) (lf 698140415546802196) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773452463) (lf 101164599672846) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5704491029) (lf 783715955829489692) (lf 5704491029) (lf 5704491029)) (node (lf 7010591510958326464662) (lf 131955623329876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14161600663) (lf 882796796832153638) (lf 14161600663) (lf 14161600663)) (node (lf 9298262528114529304756) (lf 101166210285606) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1466531) (lf 864790095440904244) (lf 1466531) (lf 1466531)) (node (lf 4094074909) (lf 819749695416352812) (lf 4094074909) (lf 4094074909)) (node (lf 1040479) (lf 1130531063107223622) (lf 1040479) (lf 1040479)) (lf 3195139)) (node (node (lf 11068316686594672508964) (lf 1008922877850550356) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8412670172896167502018) (lf 1130494775062216712) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 6493992579054663139336) (lf 16577781927) (lf 16577781927)) (lf 3473723)))) (node (node (node (node (lf 1204363) (lf 3375437) (lf 1204363) (lf 1204363)) (node (lf 25841409253391) (lf 1144052854756982908) (lf 25841409253391) (lf 25841409253391)) (node (lf 7047028807) (lf 698136016963354636) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461640) (lf 7305793433487435923464) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624270987) (lf 1335336) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593222676) (lf 136351522422836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62127843434573) (lf 1098963531162615828) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074449) (lf 7674728321559367811092) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159239) (lf 95668450738216) (lf 12282159239) (lf 12282159239)) (node (lf 8120639541) (lf 7822320292945868685340) (lf 8120639541) (lf 8120639541)) (node (lf 1007711) (lf 891809493645049904) (lf 1007711) (lf 1007711)) (node (lf 16577781943) (lf 108863999754296) (lf 16577781943) (lf 16577781943))) (node (node (lf 88859811120682653817520134) (lf 1135007169977540662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309039) (lf 7084369478396991160372) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 1130537662458789992) (lf 1925351) (lf 1925351)) (lf 3424537))) (node (node (node (lf 4630814725) (lf 3473755) (lf 4630814725) (lf 4630814725)) (node (lf 7010555477762724118670) (lf 139648446742556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035271) (lf 936833944040112140) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175112397) (lf 5534689831825006821388) (lf 16175112397) (lf 16175112397))) (node (node (lf 112711552966797) (lf 13422362691) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002839869819446395028) (lf 116561118134336) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131956429430988) (lf 936833944711200790) (lf 131956429430988) (lf 131956429430988)) (node (lf 9224480056519836713138) (lf 7674674279463350894614) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286173) (lf 783720904101576748) (lf 1286173) (lf 1286173)) (node (lf 499755) (lf 1144009971319816232) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 936849887965347896) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521933496) (lf 130855172161606) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 31338833174537) (lf 1117002666804314179) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187619047702584) (lf 9371846814931498893376) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 5239505895649074839560) (lf 16443580645) (lf 16443580645)) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3342697) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446953) (lf 98967589650476) (lf 62126769446953) (lf 62126769446953)) (node (lf 13758980235) (lf 828747553117241358) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574799) (lf 82472901722126) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 95667109314694) (lf 16107044931) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669491) (lf 123158993305676) (lf 135802102669491) (lf 135802102669491)) (node (lf 117112149942421) (lf 1130512369127571492) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028021) (lf 9002839860469435924516) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1835164) (lf 900827139535339566) (lf 1835164) (lf 1835164)) (node (lf 1466539) (lf 954875276826345512) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 1071964473856475204) (lf 14832804045) (lf 14832804045)) (lf 1139548161054572732)) (node (node (lf 7181033515) (lf 1135019264605519939) (lf 7181033515) (lf 7181033515)) (node (lf 1663171) (lf 1117024657037197390) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 5534689829625983565832) (lf 7449927719) (lf 7449927719)) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 12282405043) (lf 112161863598126) (lf 12282405043) (lf 12282405043)) (node (lf 14027432077) (lf 747682760227078164) (lf 14027432077) (lf 14027432077)) (node (lf 1144046262788374702) (lf 8781587005880947834894) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117108525670547) (lf 900805692213452828) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 131956428636256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135254830104774) (lf 936839992360697894) (lf 135254830104774) (lf 135254830104774)) (node (lf 13798705064518622167094) (lf 127554489745446) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 88255274378863047984037892) (lf 954862087988478004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107741) (lf 9298059827641410191404) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 1130537660177088582) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 11068316686594672459788) (lf 1135023662652096579) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8412670172895966150788) (lf 1130504670667014152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642281) (lf 6494001586253917896712) (lf 66528037642281) (lf 66528037642281)) (lf 3375425))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 97318390243469) (lf 1135030262339436640) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512007) (lf 1130517864806744072) (lf 13490512007) (lf 13490512007)) (node (lf 108807751456828358694338600) (lf 91268592222216) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 109960357789828) (lf 3359103) (lf 109960357789828) (lf 109960357789828)) (node (lf 1482805) (lf 136351119769646) (lf 1482805) (lf 1482805)) (node (lf 44535523106831) (lf 1130504671472320532) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856913457) (lf 134149948997646) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 810733704834072708) (lf 954848888547205148) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655861) (lf 138554572243056) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568218308758) (lf 1130534359494672422) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17114800375) (lf 107763951239216) (lf 17114800375) (lf 17114800375))) (node (node (lf 810742502000967812) (lf 1144013272338382900) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12685058221) (lf 9150539918246993887276) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 1044949473161969744) (lf 843877) (lf 843877)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3539277) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957880799342247591950) (lf 98966515908636) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535120437257) (lf 698140415009931276) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925323) (lf 8560181037701221892104) (lf 1925323) (lf 1925323))) (node (node (lf 42333143932933) (lf 11678277678) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702322573477) (lf 112162400469046) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843418185) (lf 738675561106538518) (lf 62127843418185) (lf 62127843418185)) (node (lf 16174948529) (lf 134150351650836) (lf 16174948529) (lf 16174948529))) (node (node (lf 3825393673) (lf 109962102112296) (lf 3825393673) (lf 3825393673)) (node (lf 106115288719541) (lf 918828887084204072) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 1130531061630828592) (lf 2056413) (lf 2056413)) (node (lf 8121147497) (lf 127555697705016) (lf 8121147497) (lf 8121147497))) (node (node (lf 1035927981531652258) (lf 1135012667535679552) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1040447) (lf 9298059832039456702516) (lf 1040447) (lf 1040447)) (node (lf 1925315) (lf 1099009161364930670) (lf 1925315) (lf 1925315)) (lf 3490077))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 12885426216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595131529) (lf 1098963530625744908) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980418765) (lf 6789077436038792790028) (lf 16980418765) (lf 16980418765))) (node (node (lf 7527046286980775231620) (lf 13691805772) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339772698647) (lf 139650862661696) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 1130537656955863062) (lf 14295916691) (lf 14295916691)) (node (lf 68727329300533) (lf 127553416003606) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10537312397) (lf 954857689941966892) (lf 10537312397) (lf 10537312397)) (node (lf 1007667) (lf 1135006070465789992) (lf 1007667) (lf 1007667)) (node (lf 6510321693) (lf 1130534360702631992) (lf 6510321693) (lf 6510321693)) (node (lf 2056315) (lf 135253889826896) (lf 2056315) (lf 2056315))) (node (node (lf 57727649128485) (lf 1144024269602144328) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575601) (lf 1117002666804363336) (lf 12953575601) (lf 12953575601)) (node (lf 1876133) (lf 6493884492663606050824) (lf 1876133) (lf 1876133)) (lf 3309863))) (node (node (node (lf 4764917767) (lf 3457393) (lf 4764917767) (lf 4764917767)) (node (lf 106114751783085) (lf 11543363628) (lf 106114751783085) (lf 106114751783085)) (node (lf 12249052440094493458500) (lf 1044920335231418382) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 110620845065368920025317422) (lf 8560036925811680657422) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 16912769148) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 14227767374) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 1107975678689460260) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664461493) (lf 6789194543922755797030) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 303139) (lf 1008901984982138926) (lf 303139) (lf 303139)) (node (lf 2056347) (lf 1144046255204073512) (lf 2056347) (lf 2056347)) (node (lf 16980353181) (lf 1130538759554515012) (lf 16980353181) (lf 16980353181)) (lf 115457101795695841518534718)) (node (node (lf 15772016811) (lf 116561319460942) (lf 15772016811) (lf 15772016811)) (node (lf 97926090784102505085681668) (lf 130852286586990) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 6051207670890045292552) (lf 16577798375) (lf 16577798375)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 11611185293) (lf 1135039055815114819) (lf 11611185293) (lf 11611185293)) (node (lf 44535120453701) (lf 1130534357481406472) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404873) (lf 96766150443016) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13422895236) (lf 3473791) (lf 13422895236) (lf 13422895236)) (node (lf 64325255864357) (lf 105565196386356) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465414) (lf 1130512368053829652) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657386792662138928) (lf 8559964871516177481748) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7822230220957683957892) (lf 1116999920441557020) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825655849) (lf 139654889193596) (lf 3825655849) (lf 3825655849)) (node (lf 991317) (lf 1130538757541249062) (lf 991317) (lf 991317)) (node (lf 16712130743) (lf 130853695766576) (lf 16712130743) (lf 16712130743))) (node (node (lf 8412526040113556504708) (lf 918834384642531382) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091053) (lf 900815588220796974) (lf 16980091053) (lf 16980091053)) (node (lf 843811) (lf 1130537660848177232) (lf 843811) (lf 843811)) (lf 3293449))) (node (node (node (lf 2483101701) (lf 3539279) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221931) (lf 112160655638556) (lf 131403519221931) (lf 131403519221931)) (node (lf 7047094345) (lf 792718755963994124) (lf 7047094345) (lf 7047094345)) (node (lf 16980517099) (lf 114358336749576) (lf 16980517099) (lf 16980517099))) (node (node (lf 9887797121271134789636) (lf 12080144436) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 134702591025317) (lf 131953610063926) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396716473473078771784) (lf 1130500273559961622) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7852679251) (lf 6494001593950499291158) (lf 7852679251) (lf 7852679251))) (node (node (lf 172041) (lf 13086867496) (lf 172041) (lf 172041)) (node (lf 105565532897460) (lf 819750793317302312) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056415) (lf 1130538758212337712) (lf 2056415) (lf 2056415)) (node (lf 66528306077753) (lf 7674737355146901635140) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 26940786663461) (lf 918844288233209928) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819292335) (lf 9150449851752004452406) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 15973179502) (lf 7852597349) (lf 7852597349)) (lf 3440927))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 62125695688749) (lf 14227767336) (lf 62125695688749) (lf 62125695688749)) (node (lf 8560226109437932765320) (lf 10403020812) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1135039063198040268) (lf 6494001588452941152268) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 5301985295) (lf 14228414548) (lf 5301985295) (lf 5301985295)) (node (lf 65424633159703) (lf 123158724870216) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704933445) (lf 747687708499165220) (lf 5704933445) (lf 5704933445)) (node (lf 136905641320661) (lf 6494001601647080685604) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8117414155484147122316) (lf 1144008874291871788) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548459) (lf 918839882200645672) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 12349300792) (lf 8389369933) (lf 8389369933)) (lf 2089211)) (node (node (lf 31339370061833) (lf 954875276826345539) (lf 31339370061833) (lf 31339370061833)) (node (lf 869299194305118384) (lf 9372081006510169096264) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 6051171642093026263048) (lf 1892455) (lf 1892455)) (lf 3457325))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 105564995961004) (lf 136350985551916) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912724082885) (lf 1107970730014720014) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192058031) (lf 96766553096206) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 17046683715) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 16912449614) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 1130500274633703462) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618513076) (lf 8560118003799113007142) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1351843) (lf 1135002771931029550) (lf 1351843) (lf 1351843)) (node (lf 4362575901) (lf 8855220876281263800364) (lf 4362575901) (lf 4362575901)) (node (lf 794719) (lf 936857584546742342) (lf 794719) (lf 794719)) (lf 1148555359906676926)) (node (node (lf 24741897609229) (lf 138546787237955) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713432342661) (lf 1130484879457419272) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 8559964864919107715080) (lf 16040911047) (lf 16040911047)) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 61026184060967) (lf 1135043458626453624) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436416071) (lf 1130538755527983112) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803273) (lf 8781478916191355863048) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476770955) (lf 10940022812) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 116560312827956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 1130531059751780372) (lf 1712209) (lf 1712209)) (node (lf 16175194345) (lf 96766955749396) (lf 16175194345) (lf 16175194345))) (node (node (lf 450583) (lf 94568939094056) (lf 450583) (lf 450583)) (node (lf 66524816023605) (lf 954848888546983964) (lf 66524816023605) (lf 66524816023605)) (node (lf 991305) (lf 1130504673351368752) (lf 991305) (lf 991305)) (node (lf 17114783975) (lf 8560172056890246201400) (lf 17114783975) (lf 17114783975))) (node (node (lf 56628003282983) (lf 1008906383028650038) (lf 56628003282983) (lf 56628003282983)) (node (lf 4362592303) (lf 954858784151945262) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 1071984265065775208) (lf 1990885) (lf 1990885)) (lf 3244301))) (node (node (node (lf 4630618117) (lf 3211609) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221903) (lf 131951865233436) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455614661) (lf 882790748511567884) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980467885) (lf 5534662810227242549260) (lf 16980467885) (lf 16980467885))) (node (node (lf 95118293049477) (lf 12886237248) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936804533563976614036) (lf 109964048269376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353741) (lf 1130511268676403222) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577880275) (lf 9076590800270807924758) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286299) (lf 136350381572136) (lf 1286299) (lf 1286299)) (node (lf 136352328261812) (lf 95662746484776) (lf 136352328261812) (lf 136352328261812)) (node (lf 1728667) (lf 1130511270958104632) (lf 1728667) (lf 1728667)) (node (lf 136905775456441) (lf 127556503011396) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 31339370061863) (lf 954873077803057219) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738222010417) (lf 900825483825446976) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564517) (lf 16846323828) (lf 7852564517) (lf 7852564517)) (lf 3178789))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 35737416605737) (lf 16912449576) (lf 35737416605737) (lf 35737416605737)) (node (lf 1663051) (lf 738675560569667598) (lf 1663051) (lf 1663051)) (node (lf 1135035764260307116) (lf 114358605185036) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 95667109314694) (lf 15033172035) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407757334) (lf 139651399532616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852433429) (lf 1130504672546062372) (lf 7852433429) (lf 7852433429)) (node (lf 134706483601589) (lf 8560081973902582349860) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1288081174635397134) (lf 900815587817930787) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1564843) (lf 1080973869248479272) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 936856485035114564) (lf 15101305037) (lf 15101305037)) (lf 1711436586065756220)) (node (node (lf 1400875) (lf 1080976068271767619) (lf 1400875) (lf 1400875)) (node (lf 680003) (lf 9150666036628746534988) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 8559928836122088685576) (lf 7047274535) (lf 7047274535)) (lf 3506479))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 131954281685164) (lf 100067235512366) (lf 131954281685164) (lf 131954281685164)) (node (lf 13758980237) (lf 1130485979774369812) (lf 13758980237) (lf 13758980237)) (node (lf 1144046262788374758) (lf 7674728318260832927758) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5704687637) (lf 810737553593761820) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651925158) (lf 136353669906516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577618071) (lf 1130511269750145062) (lf 16577618071) (lf 16577618071)) (node (lf 9298276040562678857908) (lf 8560181054193896308774) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1351717) (lf 900818886352986164) (lf 1351717) (lf 1351717)) (node (lf 8389107765) (lf 9371765739143089799212) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 1071965573368102982) (lf 1843423) (lf 1843423)) (lf 3219847)) (node (node (lf 11068262641749675245580) (lf 1080980466318344259) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7822338331541218279556) (lf 792718755695558664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 6789140484234552836104) (lf 15503777959) (lf 15503777959)) (lf 3506491)))) (node (node (node (node (lf 1335435) (lf 3391821) (lf 1335435) (lf 1335435)) (node (lf 34637770711055) (lf 1144052852273938499) (lf 34637770711055) (lf 34637770711055)) (node (lf 4899528713) (lf 1130481581190922252) (lf 4899528713) (lf 4899528713)) (node (lf 1117020816129425608) (lf 7674728314962298044424) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624500363) (lf 1597480) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740197) (lf 138550545711156) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412361) (lf 1130537656821645332) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192074417) (lf 107762072190996) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 100065692762246) (lf 107214061027368) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362543145) (lf 1080949679992717340) (lf 4362543145) (lf 4362543145)) (node (lf 12765696389844770111562) (lf 1130512369932877872) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9372063017957968363702) (lf 8560226100085774745656) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 100617059360903) (lf 1144014371850010678) (lf 100617059360903) (lf 100617059360903)) (node (lf 516151) (lf 9150404814656219037748) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 1108013062084804712) (lf 1990887) (lf 1990887)) (lf 3375389))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715651750) (lf 11543085096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912455614601) (lf 1044920335097200652) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175112365) (lf 6051198665889813790732) (lf 16175112365) (lf 16175112365))) (node (node (lf 774704907278172292) (lf 13423370312) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857884217955877012) (lf 123158187999296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 131956429430984) (lf 1044920335768289302) (lf 131956429430984) (lf 131956429430984)) (node (lf 2007157) (lf 101165136543766) (lf 2007157) (lf 2007157))) (node (node (lf 1279072873654419468) (lf 810742501865848876) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 516147) (lf 864790088797028392) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 1130517868027969592) (lf 1810525) (lf 1810525)) (node (lf 136905708437688) (lf 9076843033735778336848) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 57728185999399) (lf 1117002671837872200) (lf 57728185999399) (lf 57728185999399)) (node (lf 1441187619047702576) (lf 8855392024062220468288) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241477) (lf 5460866824533992112136) (lf 15638241477) (lf 15638241477)) (lf 3326245))) (node (node (node (lf 1543626759) (lf 3244399) (lf 1543626759) (lf 1543626759)) (node (lf 11215908654132681343016) (lf 100067101294636) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15772246155) (lf 882790748645785614) (lf 15772246155) (lf 15772246155)) (node (lf 69826572574767) (lf 6125057700878335901710) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675923) (lf 16107724912) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 131955086458956) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319253) (lf 1044925283906158628) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641205973) (lf 101166076067876) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15033958556) (lf 918829992434565166) (lf 15033958556) (lf 15033958556)) (node (lf 1466523) (lf 131948912164904) (lf 1466523) (lf 1466523)) (node (lf 16980353237) (lf 1130534361507938372) (lf 16980353237) (lf 16980353237)) (lf 2089087)) (node (node (lf 11745468587) (lf 1135019269370642508) (lf 11745468587) (lf 11745468587)) (node (lf 1728707) (lf 9150666041026793046100) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 7231790284410349322248) (lf 7986798663) (lf 7986798663)) (lf 3244337))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 11677581358) (lf 16308936883) (lf 16308936883)) (node (lf 14832738501) (lf 1130494775867523092) (lf 14832738501) (lf 14832738501)) (node (lf 1144046262788341934) (lf 114358739402766) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 99516339626117) (lf 900827138327379996) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 136354475212896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122059885166742) (lf 1130517866820010022) (lf 122059885166742) (lf 122059885166742)) (node (lf 140204444672243) (lf 130853024677926) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 88255274414891845003001860) (lf 1008905283517022260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 954857684640317484) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 1107994370387132486) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3350935)) (node (node (lf 97318390292645) (lf 1135023667417153620) (lf 97318390292645) (lf 97318390292645)) (node (lf 1630279) (lf 882790748243132424) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 6789149491433807593480) (lf 66527500509225) (lf 66527500509225)) (lf 3408193))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879686309) (lf 1135030259721961539) (lf 11879686309) (lf 11879686309)) (node (lf 15503777927) (lf 1044920334828765192) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205487591464) (lf 6789194527430081380360) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 109960357789828) (lf 3383707) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339638579237) (lf 138550143057966) (lf 31339638579237) (lf 31339638579237)) (node (lf 61028331806735) (lf 882790749048438804) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856716849) (lf 6124994653782087483412) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 954848892909928580) (lf 954870333855924252) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558569) (lf 139654083887216) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120967253) (lf 1098969578946330662) (lf 8120967253) (lf 8120967253)) (node (lf 140204444672183) (lf 108863462883376) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1026919682631049378) (lf 1144013269854871604) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12685058205) (lf 7379562416274619760686) (lf 12685058205) (lf 12685058205)) (node (lf 876645) (lf 1130531063778312272) (lf 876645) (lf 876645)) (lf 3178761))) (node (node (node (lf 1089541) (lf 3359055) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122169870) (lf 100066027552796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7047028805) (lf 738675560435449868) (lf 7047028805) (lf 7047028805)) (node (lf 1925291) (lf 108860778528776) (lf 1925291) (lf 1925291))) (node (node (lf 42334217805837) (lf 11677491246) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 12214452278) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192781) (lf 747682760361295894) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 6789140491931134230550) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 188425) (lf 109964249595944) (lf 188425) (lf 188425)) (node (lf 136901614297269) (lf 94563234840616) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810587) (lf 1071953478740197424) (lf 1810587) (lf 1810587)) (node (lf 66528440295481) (lf 130854232637496) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1035923583015338118) (lf 1144019866924638272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575607) (lf 9371846808334429126708) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 1130537662861443182) (lf 1925283) (lf 1925283)) (lf 3522845))) (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 13422362664) (lf 1450033) (lf 1450033)) (node (lf 128107132035209) (lf 1130537656284774412) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980418733) (lf 82472767504396) (lf 16980418733) (lf 16980418733))) (node (node (lf 918828892453707908) (lf 1335374) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424767508519) (lf 112163608428616) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990867) (lf 10403102742) (lf 1990867) (lf 1990867)) (node (lf 68727329169461) (lf 130851950936086) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12684861589) (lf 1008900885470511148) (lf 12684861589) (lf 12684861589)) (node (lf 11585104751533025017898) (lf 864791188308672552) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6241820749) (lf 1098979474550980664) (lf 6241820749) (lf 6241820749)) (node (lf 1024123) (lf 130857453863016) (lf 1024123) (lf 1024123))) (node (node (lf 31338833158153) (lf 112155421147203) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953559225) (lf 1144024264971239496) (lf 12953559225) (lf 12953559225)) (node (lf 16443547845) (lf 6789032397843495747592) (lf 16443547845) (lf 16443547845)) (lf 3326247))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 132503030849709) (lf 116559775957036) (lf 132503030849709) (lf 132503030849709)) (node (lf 100344237589254090412032012) (lf 1071941932995690510) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735787) (lf 91268994875406) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013723795) (lf 16912449603) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 15033172046) (lf 135802102669463) (lf 135802102669463)) (node (lf 990909030104334484) (lf 11007123492) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664330421) (lf 7674638259462424887334) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 319523) (lf 1116988376039227438) (lf 319523) (lf 319523)) (node (lf 9224227824150015983770) (lf 1135043453861691432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 13154607172) (lf 1826911) (lf 1826911)) (lf 1148555360443678942)) (node (node (lf 8633859947400709554314) (lf 136350381572174) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681079912863791333380) (lf 698134917183275016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 6789077433839769534472) (lf 15638257863) (lf 15638257863)) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 6936768500368374268044) (lf 1144046255204073539) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 4899528773) (lf 1098963530357309448) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915977) (lf 7231952413996934955016) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 109963242962996) (lf 64325255864341) (lf 64325255864341)) (node (lf 100948774286038799349235726) (lf 936833944576983060) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577312605488242360368) (lf 82473304375316) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 954862087519248516) (lf 1134992876326379548) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8120639543) (lf 774704900767809564) (lf 8120639543) (lf 8120639543)) (node (lf 8120967241) (lf 11141341222) (lf 8120967241) (lf 8120967241)) (node (lf 17114783987) (lf 134152230699056) (lf 17114783987) (lf 17114783987))) (node (node (lf 1368103) (lf 100060793167926) (lf 1368103) (lf 1368103)) (node (lf 16980091037) (lf 8855337970971087274030) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 1130538760359821392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 105015240155303) (lf 10469621788) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436416009) (lf 1130500272888872972) (lf 5436416009) (lf 5436416009)) (node (lf 16175161549) (lf 127552476479496) (lf 16175161549) (lf 16175161549))) (node (node (lf 95118293049483) (lf 12214255651) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025301) (lf 136351656640566) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396716473473078755400) (lf 828747553654112278) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16577896691) (lf 9076545764274534137878) (lf 16577896691) (lf 16577896691))) (node (node (lf 466965) (lf 116559171977256) (lf 466965) (lf 466965)) (node (lf 1116998273120780468) (lf 864786790262095912) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1826971) (lf 11812429872) (lf 1826971) (lf 1826971)) (node (lf 8121032761) (lf 8560181070686570725444) (lf 8121032761) (lf 8121032761))) (node (node (lf 31338833174565) (lf 109962102161480) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114325175) (lf 918834384776822838) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 16846274670) (lf 7047258181) (lf 7047258181)) (lf 3473695))) (node (node (node (lf 13221798021) (lf 3260771) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622121) (lf 15033172008) (lf 35737416622121) (lf 35737416622121)) (node (lf 1044945627757707400) (lf 16845471756) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135039063198040236) (lf 6789149493632830849036) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 9961593105863866925062) (lf 14227767363) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93694038668630720082395158) (lf 131954818023496) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158341) (lf 792723704772952100) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320629) (lf 6789149506826970382372) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 157234323701774) (lf 1144008871808360492) (lf 157234323701774) (lf 157234323701774)) (node (lf 1548443) (lf 1116998268757737512) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 16845832248) (lf 6241755165) (lf 6241755165)) (lf 2056435)) (node (node (lf 57728186064937) (lf 954875284275494988) (lf 57728186064937) (lf 57728186064937)) (node (lf 565315) (lf 1080976068271784012) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 6124958618387998687240) (lf 7449944167) (lf 7449944167)) (lf 3506477))) (node (node (node (lf 13355786375) (lf 3277175) (lf 13355786375) (lf 13355786375)) (node (lf 1080969475564880044) (lf 138550008840236) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14027432139) (lf 10403037198) (lf 14027432139) (lf 14027432139)) (node (lf 140203907735727) (lf 7231952417295469838350) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46731190509587) (lf 89620666974236) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505322647) (lf 17046683726) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098999269653250196) (lf 828753601303609382) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298276040563618382004) (lf 8781478932684030279718) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1368227) (lf 1144009973803499566) (lf 1368227) (lf 1368227)) (node (lf 8389140541) (lf 9371729710346070769708) (lf 8389140541) (lf 8389140541)) (node (lf 8523604047) (lf 1130517868967493702) (lf 8523604047) (lf 8523604047)) (lf 9408965512754617893054)) (node (node (lf 26941055082509) (lf 139646433083459) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111478853765) (lf 738675560167014408) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 82472499068936) (lf 16040911015) (lf 16040911015)) (lf 3359035)))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 61027123601455) (lf 1144050655733727352) (lf 61027123601455) (lf 61027123601455)) (node (lf 57729796874311) (lf 10402988040) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150666052579048063176) (lf 9002839845076273135624) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624254603) (lf 10469531676) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 123157382692916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523156041) (lf 1071941933398343700) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194321) (lf 7231952420594004721684) (lf 16175194321) (lf 16175194321))) (node (node (lf 3691175955) (lf 107213926793256) (lf 3691175955) (lf 3691175955)) (node (lf 3825639465) (lf 7379508363183486566428) (lf 3825639465) (lf 3825639465)) (node (lf 1549304248956256328) (lf 882802294390292528) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 140204310323383) (lf 9002893914660080746552) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88858040197222780681601030) (lf 1116992774085738550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 532543) (lf 1080959575597367342) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 1130534363923857512) (lf 1876163) (lf 1876163)) (lf 3162383))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 96218744414351) (lf 136349911810076) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147973) (lf 891797947766325260) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772262573) (lf 6789041407241773760524) (lf 15772262573) (lf 15772262573))) (node (node (lf 112710479093893) (lf 12885450816) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759972) (lf 112163071557696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132506252353737) (lf 891797948437413910) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577880243) (lf 96767089967126) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 138549404860456) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 954858784151683112) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 891813891691561016) (lf 2056395) (lf 2056395)) (node (lf 136905641238713) (lf 114362497499206) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 26940786663433) (lf 954873085252239432) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806208975238779568176) (lf 7822320312737077985344) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 16510050422) (lf 6778560549) (lf 6778560549)) (lf 3195173))) (node (node (node (lf 1543577607) (lf 3228009) (lf 1543577607) (lf 1543577607)) (node (lf 62125695672361) (lf 17046683688) (lf 62125695672361) (lf 62125695672361)) (node (lf 5302231115) (lf 747682759824424974) (lf 5302231115) (lf 5302231115)) (node (lf 1135039062795190444) (lf 8781316789903305113614) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 11678113930) (lf 15033983072) (lf 11678113930) (lf 11678113930)) (node (lf 101717107957927) (lf 13690847308) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 882795697320525860) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 96768029491236) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15101075613) (lf 900815593925050414) (lf 15101075613) (lf 15101075613)) (node (lf 1564827) (lf 1117002666804314152) (lf 1564827) (lf 1564827)) (node (lf 16980386013) (lf 1044942876092203076) (lf 16980386013) (lf 16980386013)) (lf 14020088513050675216444)) (node (node (lf 3154485291) (lf 1117004868713644108) (lf 3154485291) (lf 3154485291)) (node (lf 1614019) (lf 1080980466318344270) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 8781289765007005958152) (lf 7986864231) (lf 7986864231)) (lf 3522863))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 105564793733166) (lf 1466419) (lf 1466419)) (node (lf 14027432133) (lf 738675560972320788) (lf 14027432133) (lf 14027432133)) (node (lf 9372026984762366017710) (lf 8781532962685419290638) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46732801187861) (lf 819744752848519196) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 138552693194836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716423) (lf 891803996086911014) (lf 16577716423) (lf 16577716423)) (node (lf 2023543) (lf 8560226090190170095654) (lf 2023543) (lf 2023543))) (node (node (lf 29140078370853) (lf 918833290969448500) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094009373) (lf 7527172396562072010796) (lf 4094009373) (lf 4094009373)) (node (lf 17114603743) (lf 1130534361642156102) (lf 17114603743) (lf 17114603743)) (lf 3227907)) (node (node (lf 11068316686594672508940) (lf 1117009263874179139) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8412634141899923931268) (lf 1130500272620437512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 8781388844198808289288) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522875)))) (node (node (node (node (lf 1597579) (lf 3440973) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 10469310492) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259986953) (lf 698139315498287116) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621465800) (lf 8560172030501967134728) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 7453250302387237781643) (lf 11544059948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 139650057355316) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843434569) (lf 1107970730417373204) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507191877809) (lf 7674737328758622568468) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675913) (lf 98966985670696) (lf 1543675913) (lf 1543675913)) (node (lf 66524816023593) (lf 8855392004271011168284) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827037) (lf 936845489918836784) (lf 1827037) (lf 1827037)) (node (lf 2039929) (lf 9076734934150581715000) (lf 2039929) (lf 2039929))) (node (node (lf 127005875364007) (lf 105558351306816) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341879) (lf 9150449850652492824628) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 1130538761970434152) (lf 1892547) (lf 1892547)) (lf 3391773))) (node (node (node (lf 10000343173) (lf 3539291) (lf 10000343173) (lf 10000343173)) (node (lf 8781442908838841073806) (lf 11677319208) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595147913) (lf 1130531059214909452) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980517069) (lf 6493920523659648335884) (lf 16980517069) (lf 16980517069))) (node (node (lf 918820095354028164) (lf 13690830883) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857885867424645268) (lf 131954281152576) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 1130531059885998102) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 107762206408726) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1279072875734867988) (lf 819749701120606252) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 516139) (lf 918833285130780712) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 1044936279022436408) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521933496) (lf 127557308317776) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57727112241161) (lf 1135017065582231619) (lf 57727112241161) (lf 57727112241161)) (node (lf 1441187619047669808) (lf 918844280381472840) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241445) (lf 5534653800828964536328) (lf 15638241445) (lf 15638241445)) (lf 3162407))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 11216124826914795126824) (lf 105564659515436) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1053954476615417994) (lf 891797947900542990) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856700463) (lf 6789140487533087719438) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5570224147) (lf 16644333688) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091735) (lf 136353133035596) (lf 105015777091735) (lf 105015777091735)) (node (lf 134705007206597) (lf 1071946881670430756) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641205941) (lf 114360215797796) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15033958556) (lf 107214061289518) (lf 15033958556) (lf 15033958556)) (node (lf 2056371) (lf 1117009263874179112) (lf 2056371) (lf 2056371)) (node (lf 14832803997) (lf 1098986071620747332) (lf 14832803997) (lf 14832803997)) (lf 14093884496544902529086)) (node (node (lf 11611234443) (lf 1144026466477916236) (lf 11611234443) (lf 11611234443)) (node (lf 1613893) (lf 9298239993616737894484) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 7674512142180183867400) (lf 7986798631) (lf 7986798631)) (lf 3309873))) (node (node (node (lf 4899282953) (lf 3473789) (lf 4899282953) (lf 4899282953)) (node (lf 12282388627) (lf 116559910174766) (lf 12282388627) (lf 12282388627)) (node (lf 13758931085) (lf 792718756500865044) (lf 13758931085) (lf 13758931085)) (node (lf 1144045712696983726) (lf 8781695092272004923406) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525670533) (lf 918820090991370268) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 138553498501216) (lf 1515577) (lf 1515577)) (node (lf 135254830104726) (lf 1044926383417786406) (lf 135254830104726) (lf 135254830104726)) (node (lf 16712130803) (lf 134151559610406) (lf 16712130803) (lf 16712130803))) (node (node (lf 99517413499013) (lf 1080962874132160564) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 1008900880974069804) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 1130538759688732742) (lf 15101321425) (lf 15101321425)) (lf 3449251)) (node (node (lf 11879686315) (lf 1144030864524427348) (lf 11879686315) (lf 11879686315)) (node (lf 98531217785703672605851654) (lf 1130511267736879112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820872) (lf 7674593206973476683784) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p32908 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21043e250a7a072214a852c2150331428e1e785b309a20fa2850c71d0ce216aa81fcaeb1606196c585450387b210e481f45018a0214a42814fb980f63ee284fc4c109fd427635785c70b55426e26983e89e9b0f5c7a65071808a0514838508b859a422a84cc3cb02b1425e2ee840085f721043c642f985f20d4c17d50958b761cdc30e502b82ca40aa845c1672115424e10880d8a123059c16381bd0336412c303479990da1e62847c00d00120472846c5a90b3a08c403981a6a1171754031819a857f01d420442bb857e0d2c15d50898e9215ac1d28761210f3d540a84fa580f63e92842c4410b7a185a841c03d0106004c06044df8e0e137a840c16d008e061237ac323063a2e7a377c0e10209195e37a85950ddd194e32b85930ca51f3643387cca0ff174c302507d8b96063226dc4db0a750b8635785c70dd90b6e17082db06cd41ee1d682f29ec3089c3a48f6090b71fe442d507981c2042a83bc6af0de106ae0b785f3035540561d49014a0eb22443fbc347100a1fda3f6c8710fd941ce38e82f109f941c604980bea0df04e409a80be8987130c35d506d902621a643a8868a0d7024c06941df82e2077c012504780b6411a834c2c70335419e1088678a0cb005c2d550638bc20ffe1e883fea0c30f440338400a0bf09ec1b3505d869e0d84107505b82de17bc2d54ef580b2016c77a50598cfa1e1a82bc4192089415682a8a9d0d7e2a5282ac6c10d862bda3dbc0810f6e414e43a8788a0a3215c3eec86d0fb9413e301904d8332412e33e88528fb321cc3ec5045a07a41140405049a07220ba823c3d107fe20460408811208b21cc3c3504383ba08ea820c4a114950a2e6a4828b193940fe02183f88d6b16ac3a786b50a7540f61e88811080140ee2f1861887cf0f3c1f3503990e6204281bc5270a7212020bdc16502f51d563a38754a06b01ac0425033847619e2818c74706ea1d52816c74f205940be1e785af08460f9a0ffc1ff06cd40b6358853aa0570a2c2d8803702f940a62d784270c0902660ee809901a1409e373875a818f038408340c38186002c06350258ab60fac24050238e9a15e438c876aa0430e7408a8150a03f0e840668152a03b1d3437e876a9e7b0e5479e46e38dc61b442d5501b86f21d6280cc74d075615dc3b585eb0706155c311810ea02f15dc809501583ba099412048638a9a218a809c74d07561db2808c4a10cb63d02087c74b0eb61abc2e085aa82130424006810e811b05b402085c9055a062a045c08d0012022a807c06b0115403602683f48eeb006c00a80d28ee7001c3ba8772a01718a422f50098afa1d8c803cf5310851e6e438879aa00b0ec43b750038b7a0fca800c5bf0c353ffe34285cf0c0d3ff62d8817a9ff705bc17181a889bf0ebc3b444d989b2137c29d4ff982de17a40d34237813208dc0684ff78702056a7fac5bb0c313fce0b0855902b13fc614083669fdf1b8439f4fed84f60bd27f5c04d02153cf61b783bc9e3f3cf478e87251e3d3cf639787291e793fa643988528edf1d343b74fe787ae05b402780249fcb130429d4fe3886e1ef223ec5c308fa0fea3bdc77b10d53f86279853a98d331a4633853a9fbf3f5c42a4fdd886a3f427edc5cb009e0fda7ecc84110193f5e43a87b69fab0a141974fd388761ef62f38fd081c7038c1b3477d8efa1ef204fc139013d08ae117822b06cd3f461ec84089f9f17b47e1c5f504793ee61ec8fc28f533ee43d44fcd8cb209027e5c48f1f931e043d74fc781a63d8e00d811c90573d8c4154fc58c4619d27e1c5f508113f062f981a89f7f05bc0d54fbd81ce04727ddc0e10239209e4138fb9910e210a7dbc0ff01f600927dac13b02b53ece2ad84e69f633e8c2be4faf82de17d40d54fad8aaa12c42404fab898213b23cac86d0f293ea635786ea8fcf155424047858f0a1f9a7d3c87510113e962fa81a88f031e0441547cb90f61f2a7d1c87910893e8640688410f7520d6404887510693e7e3f288710f411da63a687689f3b202443a88549f3704e40694f9984a629e2442c6230c9d1a4644286909f2f1f94438887c8eff1dfc3f682d09f2b17ac33a4f9383ba08f2310c5910e39187e30f85910c413e462ce85a30ce93e3e2c885930ce93e363c188809f1717ac38e4885910a221c43048658f0221927c4cf5310ed3e061b98f809f0f0bf41ad82449f0b05c40b983669ea31d2432d8f509ed73dac5674f658e8e3d927c1c00b01a53e063a385510d821d5a7bfcf6907753df63fe879f90f61e7a7bdcf6907712dee1b7836b16f53de614b87fd0fc721ec3f14f7787b60f7429d4f75853a3dba7b9c3d90bda01e42044f7184f63dbe0ee838506cd3db62a8813e9ed709645304f6990f21ff27b3c0cd15913d962a887569e9b171c1fc47b58f6a19f643987be8cf73d3419b40d98cf6166c33e40d781ae004c06c48038f0a200a3ebc7850fad3d867b087629ec7219c4464f61911a1f4e43387d28fa3221c3e84f5f81c200927aec4c109d1218e348875910c621e643d88789eb71fec7acc8870f513d5e0a98f55911e1ec642587b09ea7221c4424f51873215bc3b18f4f877a3d3644288870ff51e0e3c187a4878329b40538ade877f12842b4857c866f0f0419b83be9e9715141b6813e97ab15b41cb815097a32f445ea849917b53d261848393077d2f4625084a717a1) (ReplayFast.packedGroup 6 0x2540f351798e6e45c28bbc1b520d145d637084e4a2e7044c3b951718bc616e434a8618a2df16e430c4609837218228b6c69d2075420e1059082a2d716ec2f287310c3145a62aa8582a2cf15ec0ad51658af60582850c8370f39413e2a984e68f2f017c8274609a1421a2433e8608819f033c3cb83e48e5b16b43968604a12f00d484b51638b660fa28b0c2130331001e00380cea2bf010c8aec5bd07ed456e2f287350c394566021806f0109455e01c90a2a2ab01b404347998b0a0f9a003c799000d42ae8558400a2a7139c2988480a2a320cc405514f84b23d42304c8530c0f18242c28606a29b138c7a64fc78e4e3f1a8a5ca4b093a293a8a0c45b013d336e66c8cdb0a753e1e1d68f86a253118c1f3512587ce16141ff50b59f3a4122858cf5902a142a62e983fea143017c10985d5033141262d78602895b4124256509da15242e284bc463205d42463a186af0e8141ce01884d308c60f92826d04d20c5415e2e183f6a09f451c2f08213209b20643e38198a04f08cc80dc5ef034d177e2ef9056a03317ac8504ffd8be641ca7e3c5d52121218e3a38862910f1754827487b8baa413243ac5d9216121ce0388fc690e30f5c8a0486f80d2020a436c41b2251219e02a912490bf178c88d485180b242d2427c3d72139212e0339096909305947fe48418e8e406a41fc74b204d201680c901682f305940bc417d82ca05f21f1c3cf07c50f961e783e4832f059c0cb419982ce06623afc7490ebd1d963a487648ec31d243b047578e8e1d5a3acc7470eb11d8e3a4876289c3109c27047b3900a1eca3d3c8050f4d1fce42587f29047212c42447f99096208a3c7c7f90f1d1de64208778902f210440b482190ce20823f2c8710fc91fc643d87f08eef21ec3bb481d90f6207241bc887106d1fa644387e8907b217c437483390da20ca3c9c8750f251dc643987708b1f21442c7483b909e163a28ec83f0a3920e641d851c906f20dc28e47f3907a14723f8c8390a390d1e3f983468eef1fc41a340078eee001a3b8c771000d1de63bc8006a293168c32751478bc2019c24283fea2070184881514580d61f6285cc0672171435e20e90d6857f0f6415f507d82da41f2261c74f0985418e0339062a0170f6c805501f8ae2407a815c1c9205540361eb900c88fb0f5c23e500387ae400a7fdc0771ff5450e2f49000846f01cc11b40eb826e03aa35dc74f0d75079e0b881e68ecf1d343b3476b8e9a1daa3b6c74d0ed9069e0b781a6834b05bc0d2445f87b6117a0a6c135029906360b6818c831705b40c5418782da061a0c4c16d0311068e0b781a287eb0f5c1fa43fb87ae0fea3adc74b0eb50a0e0b98282830b05b40c24f6586f63d921fbc3d707ed0fce1eb83f29f8301dc7e050b780ee42da872c07321c9408e1d790229f5f01ec7d74fdb87ae3f6a8a0c47907ed44fe012859f034d44f626084fa8f2f1e5c403512b884e44aa89dc06f1fa1138601c84e0a09f06e482751398bda3f4289bc6230c9940f6036808285df0bbc08e4fe98ba640f47f4907ea1bf170c86f4f7180d6020a3fac3ad1ee11e963d2834710961fd289ac6850bfd44ce03690c68f8f1fe43e35131807e40d216bc2d706cd41360dc81671ffe0854826512f8106002c06a504f82ce0854342904ea25b15e4802512b807240a47ce84e09f8305bc1788fc09f073e0c04150a7a14e180a866c16f05ca17cc0d241a982de06a40d382d70455431e0b790c6a1371ccc86644e1879e16bc84d440187a2100226dc4e109b50fa61e783e88337059c0cd50b182ce440c10f90b0a25316b4395907ea24f05bc89350a582ce42927d2c16f05ca3e92893c2e31f4944962ea90b4a24716bc2e786850c05433635785c72199431e2f990c6a243189429d485b8f1e216c30150dd90b61e3a27bc4f721b91e363c6825f10821f7a88fc5e708130f64204511d8ab613a2204c40b081140262b59008a2371a7430d5119a1e2186a88bc13b222b0ecc0ac51138b66135c364479790e61e5a42ec86d10b944463df825ea21f036c108825ea21b010c04247ef910e1fbc1a3510b879609d2864c5e7219144261c282bca16b059c0db90b4a20f122c40a9102a20b16e431186950ca1440e2ec848b07fd44062d18678a1f70f6487d50ff807e021287ec3d90bce43ee21f8408a1f305bc7d244ef8e1a0be2275c4eb0a4213ba834c06720d143de1bf820ea1eb1c3428043f987ae0fe2879c03f010520560678799102943c62c98678a1df179430c50ed8a6214ac27d47d9807a020a3dfc7d90f7d43ae01e8084a19f111486750df87ae012486f429f85520a7c1b35069a15a42a40b39068a1d30abc08450e7828a0562872c2311ff1438e2cf85a10049425e1e882cd212e42e4854d0a9102d43861ec85b9009210dc86fc47f07ed43262de90c8a1bb13c429d50db828a011405f50d98dfa16aa86bc05b2159435634a90c4a1a710dc30d50d1879609ca406c16f03511dee3bd880ca19f16f430e50cd89c60abc37850698bbe41a2865c6230ca1432621b8616a18f0b940d450c58c4619e2861c6950bc619e2860c6950cf142fe3cf87aaa0a707941b34809a0a6202285ec02f214542ee0b385df059a066a85cc1670bc2066a85bc5e91ff542d61098198a167084406d50b1902e42a40cc50af808a031a856c3d1212d42ae7d38812a153)) (q (ReplayFast.packedGroup 6 0x4c2e09c80daa60b04dc09c9304a613121497c5307a0b20202982c18902da165c0125303872e0eea980d301035a070c5f85301999a06dc5f752ffa5fe07140dc8ccca5ff33740d68cfea5fb19e497dcf9b04754be67cd8c1a907f15741c4883ea5ef0ab40c3463b814e0502317c62f0c7616aa97ac5c30b821392979c56525ae1b2c97546298ea218a429d52f182061b8427552ef8ad61d242a287f0a5db130427352d185664b42975c6390c5a16aa372c6d30dca16aa974c59d0b221bc2918c39f24614b9e306840308914b962e3914d07f24b8e05b814c83f714c429584fe83eb07ec19d81f4a1971a5c86552e1884a108c71752df9e6638842188f34a5bb157c36c92d6a5b71d1c94052d98c4a117a96bc38f0eb54b56805853aa5970dac12592caa5a7168c37952d18b920632967c3b1259b1c14121c5790ed508fe1218355047d4b2e0eb81f6a59319bc9625281a5021d62947c25909364a3a963c577258b0ec43b64227819a198c1134bc98d821b0c5e452c38be60692075c4c901d54b0629084fea57f01cc0d152bd814e07da7a3c5fb1e8d4aee32e92b9874a15cc3b152b78af2404a18cc37102ee0c6414d52b58b8a0622913c0cd0923089c9138490a4a703b492952b38f4e220c94f51ff8b8247fc32852b18a9a1d6283ac7490df209e483a8760a55f067419852ad85c601dc7dd52ab81ea3a92954c7651eaa05527e6c0c91f991f563ea8226a54f17140c352a58e0e1daa3eac7b10fa94a8e0c8822082874a7c7c68142a5430d0c14a52318ad648c294fc54d0ead4a762a68840a5370d0c0f58294a5331b1c9375297867a0a5a94ac45708d14a4e36d875aa5231704865528f8732196c2b78690a51b18f431885aaa5170e643b052618ade498291dc88324754a261ba86c70ead49962ab838d0aee0ebc3b5876d0c6a4992943c571074a4982942c65d0ec54a0e2e183f8a5031fcc440527f9ef61d5a93ec573246549ee7b48758a4f3196c3485277871a49d62ab875aa4434884232527388ae1192938c27924df0dd47cbcf970ead49b63f687aca4d7171c1fb52698bde0692933c073048149962f5810ea4c706c477452618cb61d8a92fc8790ead49762b880cd02a9496e10792598b8a062a92bc37b0aa21d6292ac4c109f9494e35e82b8a4a3115c248524f80e60092926c6bf0d822e8a925c0791f751a463488762a4933f242485247874a3d5c3b0482b90561232920c56f08ae4902922c6630ec5490e078813e9f2f3e5c14b52418ec620ac248523f8982139291ec5490d7e1d5a91dc6bf1ec948e644484bf0fe148de3f9888ea46b0ea41205233873e48c637c876085130a243f7522f8fca0a5a41cc83908c948b61b88547014e03dc0a1522b8bc6186a914c18f0479489e3eb882ca44b11a4911c8210f4548863fc8880a43f117c29d521d9082029c90dc87f104211a290cc04d20ad48260259208a42f170437685a30c9906160258184a42b044437b82f6970316fc0c34b1d97022f3c0538b1ca4270eb416b8244806716dc01950d38b7a434a7afc0711ebd48460728024a41f17840cc520d8f6e00ca905c073232148260728104a40f00b43db91eea40b08e406d43478baa01648c9819b04f20e6c11387d3068d480e2ea85b10d12180a900c5770ed5458e26b9162a03701cc80d51ff8b461bc28fec091032e1f2608b8772843b16c401685d500aa1e243c38fd70cfa21240be88672326066c13c8371043608743f787c903ed44062ce9100a3f700ac21491aca3f3011c0c451e58b9647928fbc69b210947d63e2840b05f602028edc04b23b547ce3598282a3e3012c2e482b3031547be2d88032a3db172c02783faa017025c80551eb83de28f28f4c5d3083e00b442dc5b110b546be2d885cf0d0a46bc01951e78052015404051e5809e0fe242dc85b0101478e23083e690e310d443851e185560412853c5cf0d06120c85351df870205328a6c04d229921c60248870a3bb11a441cc821107142962ed90a4a3b716fc8ecc2ab0315475e2ed8850a39f0a348e751d580f21ef28e9c46123a316dc1f342038bce080a8e2c5db005247128e7c5b502f944a62db9128a39b17640148483208d472e2f3861aa39309ec17b51c78816469a8e2c21f0102470e82c8198840710ec15f41a9840606a42c8818b03120a740fe822b06ce0b740d1420384060a9c0c251c1886e0fda8dfc5f5034d46f608a8aa68f231dc43c880aaa37710343cb50a7a14e0ffa019c03303de05ea8dcc03b082205f47ef907ea36f09ec1d682f6a0a3097c8288606a36b147c27f51b3808202228d8c5bf0311412e0dc9161209640a28d7cfd710aa180a8d6c4d307d146ae0208f70a353071421391a78b6e05ec7d083e8a34b172c0c5475fa0ea1d7a8d1c6a70c35468603687d8a33f172c0c450fd80de43f28cec06f0f79466e0208082a33307a413a51978036042a8cac43d0109464e2ea81bf03311fae3f582d0a09b17840338215090641328c8c2390bde3efa80dc239203542d685a9096a31f019420046278d9616aa100c3cb02c1025610086270129033e0488463019d46361d383cca31700d42319124a3131fc44225125895620c44178fa72072449240ac0612206086440a518784f60ad28c2c5f3034d460e0f285aaa30317043a1517f89c60fea8bec21914f945ee2cd864c812b) (q (ReplayFast.packedGroup 6 0x3e6c1b0815f06ae090409c8137069e2cbc1078fe7210a1a8429c852f0a4e14d448e85cd0bd2179c2f2930d12be1dbc0db933716762ce459a865b18d124769b38d2f1f360d840af8357048204e409b834f165e083c7f3908502da1a842dc81350a4e14d49b481a7261a2474012817f0096139c4af81b700b22c445958081166e1e1c07b867d192e475c628495f9852340c67b8c0f18ad2476986891d12be06dc6818cf70916315a9b4c43b0c354d9e09c8137069e0d84597820f1fce1a842dc840b23964c629b2c23d26154216014802f18692cbe0af836106ae4c8c0af9085182e2cbc9b28d2f26163fe49868a790f7a4c629b2d0850a723eb49b0535fa6be4d8c52f824d157d4d8e125825314d54d8609a815a965f1a841a785270ca62cbc3ad535f9506296412c8a76965f04e40698b2ea6bb070c0e68cd2a6b71cdc30c4b2f8d4216e4328859b182e057c697836106ae090459781b7039a069c30c873719dd2cbe1b0815f06ae090435085b90ca2166c697834f034e1864986873716422ce41e68259165d4d361e6815ca6970d3c09a835726954cde02a88510f8a0bec7e993190101421635085b90a4e14d423b844124320fcc32886530b364cdc8425329869e0d745c0930500960ae297ec34f06ba17a430c8b81260a203436d804b21af0c9c15c415f8c461a5c0af85b921ae4bf2874c02d0052309a86bc5e30a5e0d5c30c880d254a19d277ac1c30065057e0af90e90f7234bc61e8c071aae00a486b8ef519ba00cc2db87bb05f64ca490691e700b231949958cfea653102c20991391ae13bd660390d7269a4ca42e685ed0bde3bd467f80810f0e3e6c9ab53298c461a5c2e293290c9d4d6602592d0a6af19f44288c64a65305b41a78527260a061c00886e50eb5435e31181b70386073467f8cdd1a7e05bc2f785c5260a4ca400885aa82bf1ee40af8da09023016c40890d682bf057c34b86230a5e0d5c9a9c76b0bc619d20afc5e30d2e0d3c1b0820f0b8a057c30c52fd8bc60d841ab92fc82bf178c3118697069e0d8410785c5027204dc7f38539026a0d5c29387350e620f343ad864d0c363eb40af53518dfa19d2498c4d112614d3609c81371fce102c89c8c172633359c2098d808f731ee42198c16a62b029c52c52ad8856359a7e1c36106ae04e406d8fc3057d43a62e190e8a40b084498551ef9f3631528f4cd512322335a6a3c4851a8d46be08f8cb2a323016c8f44c6b80ce221a607c091102b122c40a47b9981e305c63587b91acd351e7cd8c5c8f7334bc0e88361026e0d3c09a81391fce083c3dc8c270b6200b46a388551fae05f41428127025a309460f8fdf809a1bba6a3c139026e3f9c61385b10c0e3ffc83f8689188230dc61d843522711ee62e181d11fbe351c3dc4fdf827204dc7f385c303a23f7c17d88590c0e3ffc3448cdf1dbe43a623b90ca9fbf00a409b80810262049c02c8cd3194a4c646664d478b6247bc7ef93448f7300a40e881ef23de481c8d787b90f763f5c002805b00b21e5417d88550156181c23086810ca248143118d7498d734bc0e8813702721cbc39587251ace3f9c95690e9188a351c6709207235e016402a8da51a0e31ac1729190a55b07446248ce5240e46bc02c80551b52342c9958c6ca1d304e409b8fe707ae07446268ce7240e46bc02c9350981f34bc60b81d11a5e303c392872f005e4ab487488071f4e40e442a9123262a4d34902920b1b014d3602c8080a62b34bc607872f255a43a47d3885522461c942e985d5240a3602956c7250f120bec7d3885922464ab42e985d51b020f649a952ad8f0e40e49058d8107b20bec42c91230f0e19f43c48fa726a6219c02c819904224c52905c05b0801303e60781d124161e2417d8fa710b24d34814520b981e07449aa85af21d23e9c42a912320524d1483f85d51a9a481461b8d751afa33dc8f382e52416317a902c139255a342c6d48c49240a479c63652ad89f2049c66350e983a200bc2d7813909c20fa485184cb21d230c48f380d318b543a604092ad00b204d468390e918f54ab609a8081024e016c9ab92ad02120abc66153579916449c6394c13826e04d40258106981f4d542d78be717f200d49ab81c503722fbc5f88c1309c2428c5f591f1181d304e8638c130ba214bc29a8fa710aa17fc3428c0b0bde3fec27f5357a6ae17442ea8c13218e2fc29abc0350b5e04dc09a8605225621545f58fa71fae0fa485180330996303c5f782af009604329aac131182d4d362ea85d30ba2173c9a68c1726a742f46d98db726a317043578dad1a1e4d3e311905aa69b0f646c0534b879a05629a4c3d707b2113a9a3c5c3267d4d162e887250c094d0e2d785b11a2e013c667534183a6072c68991d9199d4cfe23b83f6a67b1b643ad50e3826e04e4871533b8652056299cc59b0ca92d6e2698b5aa66f1b642745335812202aa999cf9b18c94cc662f920519ed4cbe20e842f1ad94cb64048080a65704e4902532986ba14d486392f70d754c9e7eb87daa64b4c94027804317dd4c965fe804119ad4c8e7cd8240a64332cc699931f85c6423a98ecc8b025634da98dc1370256047c6698ca526330b8c08e531797de4c040e881a70bd2337298ac13901b631ba989cc1f023e3092988c21904bd4c3e06d8c68a61b4c3410c82131a054c3629c852f0a4e14d462b821518d1) (ReplayFast.packedGroup 6 0x120405180291a5e1ee420489a900b6162440988191f4e1e4c3c79335015a02040db81cd1622120c3ca83e5099603cc6098db68f2b356c3ca8c5c9b6f2c6463d901b18a12c4609c81371fce112c5df45898a72057c2938139026e3f9c24080a31a5e1ee420489a90b12073429c815f0a4e12045244795a03633ca2c4c05b027204dc7f380290b121e545888db720c60ffc3cc8cf29b6f14bc1ab8483090a35e431185e322e21cd43b586950ce935e629c83610a5e0d5c2938535027208f49874b11a3b6016c09c81371fce42dc41786810d2a35e48c58483162135e68d78c868f2b476c02d880f0f1e02040db8c0f00b604e409b8fe7216e431c3ca8483105e1a54588cb11163120be22591428f2b0ffc2ee8db68b13016c09c81371fce00a46998589036e33bc41788311af2202c3ca933518b6406c6a190d38d0e120c2554d79827204dc7f38d3307ce1614905482f9f4e1e4c1f393350b0a316c1ff901b0906350a2c4c139026e3f9c699816d026a02045928b1312561e240128fa7009605fc1f28c8301ee2cfa051c0291a5e057c3dc8409135216e429c81370a4e04e40f481ef105e1e243c3878b1f4e40e441980a30b123f9c2409105027204dc7f39305009641cc34384ab090634dc6a88c8b25ee458c6bc50739ab62c646a1916325ee36922c4c5390a5e149c29a8cdb19a6016c86990c7215a3392051c82f0f0e40e43c48d2f03de07a4014815f0f7210244d485b9039a41cc05191cd0b12337c3118695220a443e327903719b2434e666914723dd33661eb85e3026e0d3c293813902de416c01283ed1f86185a2c4d1cd1f4e07a40148539026e14bc293853502723f9c24091051ab60f9c2c29047090a03be7cd8c6881473e9c0f781e90a7204dc09a8527027233647f384811aa20f3c1f385890b6635e49ac8c8b1626028c07750738812016c66c9305009641ca417cd2f03de07a40af87b9081226a4417805b00b2015c67b8cd9196e4c1485b804b263941ce0958c8a905f34bc0f7802902be1ee420489a9010206dc0e6882f19ee3364605cd37216e476c65b811f191520be6978257039a06dc0f7815f0f7210244d48137027241cc255882f20720ffc2e685d918160f5c7f38ccd19be2da466950739a5e07340db81ef026e04e4241848518163f9c6668cdf262e08e462a4c0b9a5e07bc0f487b902be10244d485390a4e1204882812d1633337c6a191db192d26a629c8137026a149c09c8c3d180e36146b8802908320f4402d8c0b20e607bc66e816d1fce12042268d57163226a44d680a3004a012c64980ef0f1202040db81cd023e33fc5958d3e81df3e9c3b980ef07c941ce61e8c071b0a35c460584190a7204dc09a8527027241cc66e816d1fce12042268b1916ee26b4012804b02fe324c0788ba0a0e7302c02d84190052070c04087890f264cd49994c0b80b6106401481370272118c6ab8fe719ba070c0f78081241a1e2c2c287dd208e121424d910f18c92ff608f8cbc966f109459b8ef497cf1b2c35d4b6982de3f8a204c4090a5e14d45b49127218e13fa5c9c429085e35525b4c15f069e0d5c1e685270a5e160c09a815c96b704c46184b33826234ca48ec13119a51f060988c828813102488f8b9302be24746018be707b214e409b85270a6a04e43e0816d1fce00942408bfd0096118c5f584e716b51f062048b330d2a188c0af85b90a720d841a78527041e1f04240865096672e4c48e8bf102be2f9c2048d2f06c204dc1a78357027208f4605821516663f9c21b820f17de07bc5b44b3398062f9c29c852709022ff42318b32972724745f8815f18062f9c20485e707b234bc29c8361026e0d5c2938535027206d49808bf902da3f9c8ed848117fa2fac273846309a63f8c11e8c0b042a2e4a7f1c5b906ba14d431191710b561cdc39a86ba923b1024697891d036e07349808cef23b6303a48ecd2f02be10242f385b907b214e41b0834f0a4e2474614805920e63f8c2409085186a02043c487871f4e19f48528c410c461a54328864d041e05b485185ab188a1b2c8b84fe3a0e6247461480591a5e04dc09c8fe71fc643a46209059810241648525073923a057c2178c3a923b102488f891c9fc71f042044b11823e330248ecd2f02be10242f385b907b214e41b0834f0a4e24742408b110c461a54328864d041e05b42d591711f871b2c3ad4b1180520f6409b8139162205b4012804b1f86016404087890f0e3e9c33e90a51b12356c8398c969f872c4409c813707b205b4012804b181f04b463d4b1180522c4467d8cf3199a00cc59bcfa122512c46014805901021e243c38fd70cfa429466f80331ab524767f184088f83179c34a90d28813057c3dc8d2f06c204dc1a78139187a301c6c28cff036e10246ab8fe70f77083c8f58cdc881301640db802908c6109404087890f0e3e9c33e83e70b0a21440cc920518c9057e3dc8d2f02be247461e8d95180e00a45888b370f7633fc0db8059214a1f043e28fd705f602042058fc318ca1024871804d0096355c77a8cdc8f770f6409b813902de17d4012804d0096355c66e81c300661eec17d9333081310248f34b378f722474603812d19252c463dc891d02be0d841ab8d7126462c42597c1cd1a7d2cae98f8cbc96231ee448e8c0702be36546978c3d0272107460780db18c9247660b93671a5e)))) (q (q (ReplayFast.packedGroup 6 0x7240d9903d19dd351e66981bd207a3332661c47b20dd2e561b083570a4e14d46cc8db7224a0024034806d00de01ac11d8ca71956314c65b81b9035a084c65e8ca51256476c0468cc11a8e31cc66184ed091632cc26b8b94a24b36dc88fc7d9000944462978535011610f427d50ef8e6a43ba887c04119b1430e35185b90ca136666cc803d00122c4c1e58004a1670d3c29386530ca217043ad4f67826e04e42d285a7004936de09a90989b33020c03781110a5e14d427e4d918bd619e26a3c5270a6a1114274928299b3081c95a4c3580e23e6a613c2110cfa066208bc1170f0d304e52d80a715211ed63da817a9817091413847b7826e04e40b7807b00491dc62db803b0b171edc0bd4197846a035a0b3c1b10101045e0b3867d0332065c2c581170ee12e0e0d884310baa216a5bfc21314f52df62b9815296df01d49854b6d8bfe3e7484b4b6b9a3e36248528cfa967f049c6604b3b9a5e06dc6874b379a4e06dc6814b35a03e2ca67ad83ba964f348c20f8d1a964b2c5424384851ae92c7603d91be87830f0451b4b158a7214bc293853518c631a42418c5e962704d40ac4b11962233ac0e88cfe962306dc0df8d22961f14e41b0852f06ae149c29a8241149628fc0668c5918c631a4986848300f6317a4d4c57324fa3d548104963839a33ba4a1c419239924ae00b80190bc63f8a48bc21522224292418c5b90c3520be38284fa8fbf049c61247db826e04d401590e923c2307a3ddc69b24551ee610880d68147048c63d4005800a0f941f680a28f2b3d9c53c478d8f2a109c3c647959aa2106c6ab478d881e35c21f6c5c30086110c99f40a38f1a0d3c1b0800507da010410780a31a5e1e5401f87b923d6307a3dcc5350a4e00fc27385b10082009c09a87b9015a1384269880f162a1df4078817c8f7304d459480f3161d1e5601f804100fa149c29a932518ee139c2698a4c8f1b00141f6803f0082028c3c68d2f039e071497f8cd318ee4c7c0918ca487db020c00240a3800a028c1f6879481471e3461e8d2f06c20d3c0b6800f02de083c66e92ff03de028a3cac78d1aae1e543dd8d2f000a0f9434b8361026e0d3c2938535027243cc2738c9309a62bcc4688257004a299c020820e8f2b1e340028d2f0f2a3e6c3dc47bb8f1a30f40028d2f06c204dc1a78139113a009402087ba8f731e346ca8d2f06c20d5c1208c6504321e346ca8c3d000a34bc1b0834f261646fc0d38c651ae2438c2458041041e33740f78b6a8f2b36546ab8361026e0d5c2938535027233fc11e8215147e4bfc0da85c50082062c69f8025011a0aac6cc84ed1926135c4b1478d87ca00146978361069e14bc1ab85b90d42111c30d85e30bd21794871823d0ede0104985820f261a1e3459c8b3b166a2c8432d8c4103de337a3c6c36106ae08f43c68b6f16d62db432d8cdf035a340a3c6c257150517766a884831ab5162661e81ef19b902b60568c348157118c0554409999a084c62a43ef8c46430a1f6c13702720f5c021802487cb14bc09a852702ff160c0ad4179958e28ac0538a6082bf287c52480a71479036e1b0835726c902b60f78cd6814704dc09c8915122e0092002c15f1b22305c1f680a308120f9400280ad08c64c2461b40ad9a8e3542002c0a3182e0fb41f2849b092e34bc0af84610f7210244d4853906c204dc1a7852f06ae149c29a813907ae3f9c107910502fe0fbc66d8d75038607bc05684870fb61f7c62f87931fae0bec06d8179010208f4002816f01520094078804d19150fbe29c852f0a4e14d409c805b0906121466f8c69038607bc06d808104221e320bfc17f186d0fb609b813921d23f9c84243e5982e10241f28c37083234bc0af80a308c21ee44d485b9069e149c1f685cd0bb217842ee8c4118523124311869502de1934465810e87db411c0db81c3039a30a46138c3123b642dc98943e58146118c6b38c17005234bc0af80a308c21ee420489a906c204dc1a7813502723f9c107910507ca2c7434384a519be35d40e1805b208e161490643e5827204dc7f385390a5e149c29a83e519b6070c0f78b2687cb04e409b8fe708320f940f78ce687cb04e409b83d70a5e149c4a18b79004a18541f7858317062df42838b7e8157103401a84ab231620c400287930155028e60b815f08124cbc05140ad82721a1c988825f2166317a051cd2f02be1ee420489a9026e04e40518c3700b602b40db81c31852309c7f3882f210a30d43408695224a05fe2418c40815b016c09b8139015a309c7f39085186a02043c48fa707ce16149849046815b016c2dc8d2f06c20d3c0ba802d041e02043c487870f163e9c81c883323a230d48698c410c461a54882864f19b230a48a392f8814734bc3dc815f081226a429c8361069e149c01480ad02ea070c59b820f014612046a89105239a356a051c0a3015a0d3c1b08175041e298c1eb834f06c205d41078137027205fc44f802482ff0d3c1b08175041e0fb453040ad9a5e057c3dc8409135214e41b0834f0a5e149c29a80ad041e336c0bf930126ba42dc863850482ff016c01485b9239a020466f87870c461a548829039221d02b60518d2f02be1ee420489a90a7204dc29381391fce12040568139026e05b409a83e5164a2c4c4958025009605fc64580f1167d0f960db81cd181633da056c53902be149c09c81371fce) (ReplayFast.packedGroup 6 0x2f942ee8009004e011c0408cdf043a35e22eeccc30b0e35d404385390a5e149c29a8d890f2e035c63445878baa016404381350272085434290a5110e245c3e187c50b0e16bc0f4885d05f619940408027018a11ec23f85dd1aa91ee6056808719d633dc68186852322028c66640ad810e001402980ad0fb601cc03887b916421f7c4258c2919ee329c01485d317ea0202425c087000a1f6c03987b9015a2c843ef807110964214014802b185a30dc6128c0b1882307c63581250b5a30c484d8c44909700140388053010e02043c3867d2326212c10a81271955212e0028071167d1f7e00280531a4630f467f8d95005241623dcc0ad16421f6c60d8623000a01c403980ad00a6021c42587b9186e33dc65b802901021e1c33e9193211608446c88d7c8f73021c0028053015a1f6c03980710c46306c42587df010e00a404087870cfa40e45fe8ca70f72464a425cd71187a33fc65e80290bc2212c0408d9d0f0e309c6c84c1b815a1a5c6c0841d010e291c056807d08a1302e61e8c251852312420f884a8fb702b43ed8d809677043c29783570ed51f6e00280530012021c6d0841f167601dc3ed802901021e1c81c800500ee331c5fec5d3231d1f6e2e9841f010e306c61287db17eb1e1c5f8d039231d1f6e61287db17c304946184b3b8ba6107c0028053167600a46168c1b1852219c3e2881708012cee00285d3083e014c0439044966f40e42004b278b5e0f9a590c41d086635c2318cc552206337a2c4cb271a3631646918d270b9e0f962459046815b0f94002807b0c620d5c03a83610476014c00480871622258c0568cff199a33ac614858919e5258e21a9346815b001402980ad1a4e365466f8c411ab616262159206815b43a482e800500a6176c3e282fb0102258c10f8b21166e02b42158588966f348c2158d168bb7176c8528199043e3162597ccff1a06448c679491d886a2472588c6230bda1a5c33c496398ca10ac62e411798c632ec61d8cfb0fb600a40488213022d1f6e04091e70fb518c60028075010e258c6918b110c622c3a588cc2d000a01d462c807b19d6014c0438b11238a18c46934b11881610ac48e8d1692c700141ab807506c201ec11d80870c624c3451f492b9f621d6248ec4771fb518c61ab800500ea0d8403d823b0c4617b433c869707c9021e48e808717c2258c2e280a3000a0024318818b05562c4403b892b03a22ff4649492b810e2f8458889630146001403b892a92c7258c69181cb199d258e0e881c319b924ae0438cab1a46072c66785c5014600140049341023e31fa318c63103a607446894631965e348a043d34b0c62021c2dc8bf101460014297853522b6101427e46318c62021e0438bf10146305c002807700f201c44b1892b00fe2cdc002805312be06dc6168c59043e02448838d1a92bf257c6754631810e305c31885e9167518c65f880a3000a00248d885b9031600640438c1702da0d7429a8bf512560ab435d85ab0c6218641938b3b06c20d5c039824103492fd62dc8bf101460014004818b0032021c60b816d06c20d5c1ae853505ee2fd44b18073034a090431185ab0d9e1aea4b1cc0b12c633aa605c1b70376344a5fac3570a5e16e41a781350a4e186435085832699028e02380a297e3021c60b8ce7038634ba5cac36106ae433493390c697034c046758ccf03622fd248ecb9517c224746a38b8117e2196448e820719b20024351836106ae3e6c6054b81923a1a8c2dc80870bca43bc30c8bef0e6233640258b8097e31a8c297835717e2188c9a94bf1923a2f842dc8d031b3236a40d881bb19b2081c5f58d431632009c0c38d5b25ee0a142148da520e61aac391877a923b16e435185e90c3205fc2978535123a3364103804717d600240c3880d17e20c9c81b932908761cc427d491d8b721a8c5f08cd31f8243bc65281c71239334e673852f17c214d40e38cd307b21edc27f931f1a99334e297853509f532960938cae97f3012c66c4beb809e33625f0c087182d2e06043834f06ba2fbc15c820717012e566db808717c22fac5ca910e97d72fe46528c0697c3021c66c804b17c22fe40978bea97c32f840988d3e97c3074c0968c8297b32f845ec865b17b92fc610385c50d464bf43294bef99a62fbc5f881af17f1366668181b119bd351e67381b11a1d33be6cc8d47180d1dee3bd911299a7334c0e381bb1999334e67781b119a5443e69f81cb19a52e560e98b949b33366467f81b119b936660df81cb1999351e5f881b317dd32960e481d317dd2e5660381c719b905fe35185e91061028e2e2820d0311021e051808700d62e5409a852f0a4e4514002910f02b6160c8888fc12285021e5ca8087007e351c051c1350a5e149c0bf808a810f36642978535010e10fc27e4087814614bc29a808700de13f2051cb95194a028c8934ca5801200f400286a30b7204d429785270bd2186c0bfc44702fd028e02080a302523292051c1af0146329a6cccb95223e36628a1d125225334fc66e81af19fd449689281c9037a3332892ccd3036633ba88fd11f224a449e65781231905449602081c9194a048463b511f997a324c0908d3e9b332e546a3cd471a7e36648878cdd035e40f467f4d99972a34fc6cc8d23036a33fa6a3cb951a8e366488f8ceb037a344a88fc1cf037233ba6ccc06d223d351e5ca910f1a8e)) (q (ReplayFast.packedGroup 6 0x4e4095800900ea0874632808119ba1e243c3820d1f4e19f4062916104c311843cc412b87b2000c0568137027204ac66e816d008e0092095c0ad00ae000c67f808700b206ac6ab802f01021e247eb8fa70b6e08741f4817d008a03d46494057800602b413083d90f6e0114649812b068e34fc02b8b2a868f000c05681ab1aae09841ec87b7008e33742db8045192601ec017808701021e247d38fd70fb60fa2130c135027235c41308cdd041a011c05e426180b606ac6ab821d008a324c2db805b005e021c04087891f4e46b210ec1ab1aae16dc0178087026a04e404087710f1207a47d391e3018906ae02480ef88fe41ba001c0ad026a04e400181ab01de009c017802d102a161c0628589041a3b7a077c1ab000602b4077821d04c20d1c1ec87b700920114178c12d190d0986056800301de0f6404382610f6e012402280471a2e356c34287b884c302b400181ab01de0874043813702720bc47f385891dbe362468f8cfb0b620982178ccf31f36016417880808b13170c43842f19a2e4c34178421d902a002483740ef8356000c0568087043a03bc004805300ea330c68f860919f503be10e81ab000603bc1a3c34719f601642c48087068e3e6c304cc63260e219a1a3c36106ae0d1a2c4c36106ae347c1a3d2fb162103be10e85af07be06ac056808701de347c6618045025a31fa077cf9b261a03bc02a808105e31e1c17d867d10b2464c59740ef98ae03bc130c059110d0876056800307b21edc023804500f616bc0d580870f8204b463f8c77191e448c23d8c970c464cac34b8c5100aa1dc40f490b281df14e429785270a6a03ba0d5c003015a021c2c48609001201240228047043a0d1c34482f126561ee42d787c1224641243038cdf192e174438f812b1b52350c17281ab04221384405880f0fba1df4130817d07663f523e0c00910aa21647d38fd705f60fa404080570fb631cc98f87c08fb7216c98d47b999ae321c2d88d5b0b9e180c42a8fd72056047c99042f18d120124023804507b2021c1788cd7190e31742d8805501021e2417d8fd710b205f430182910ba2173c6af8d630f72356a178c689008e011404387db101e3e9c3c788550102412402a80570ba2314c63682f1211d1f6e2d78689010e0fa43ed88550a1a181a3edc5af07d2021c7eb87db10b20bec040805518aa216c62847db9fae16bc1f484cb010e412430385d10e3e1f6c63b8c9f02fa0a143618c9b0b8241da3edc087209217448918fd70b5e0fa41ec916310b6337c6728ce10f73188c35785c120b50d1e05685890c1200240248047008a021c6678d17268631fc8358c5900aa02043c48fa71fae216c1f4421d815a18240228589010e08740408059181d08760568609008e0114024800f0b12000c050808705f621643dc834700b208721a3c2fb10b21e247d383d9010e33ac6798b2f18f61a2431185ed22c6412468385d10b82342c35785aa843b16c404387891fae05f4424837105f621643c3867d24062e0c8c98be30d06075c10e83468f73335c6678ccd0b5e1a242ea86028c13162400183d9015a021c09b81390f6e1824230847f0fb6212c04087890f0e3e9c33e87df205e335c679816d10ce009403a87b8909704dc09c805300b200940b68ccc8fb702b42c4860900060f643db808710961f6c040484b88fe1184043878905f63e9c42c87df205e480c67947db826e04e4029889b0049182683780ac8b13000c1ec80ad010e04d409c8027005e00b401585890f6e1a242c385c308fe0fec06281e9041a31dc66684e319c21cac30490510f7208445b745878146335a001c0ad00fa021c09a81390006188c3ed8587004e00bc016884b092a1a2442e847f17e9217609a8139018a08346058cd68b0f021c09a81391642217405f8cc3017a2cfc0f4820d101e161c76f4b3f88c22c9c40a485d9642021c42e87890102014c59f485d8d12021c29c81350a5e149c29a81391f4e3f5c60d8bfd205e118406281e9041a217260dc49500fa302e22890de97fb021c09a813917eb47a45f2c20d01792c8604380090092011c5fa8b2108c22f947d38b271aa2205466b868923212fd60238009010e14e429785270a6a07a45f28fd710bb212442e8cda97cb2cfc3c48080967f04e402d805900aa4cc2590c1350185216e07a817c8fb7021c09a81391a36016c2e9858901021e2417d8fa71fae21643ed87df018a4d0c301868121651f7e230847b08fe347c8178d168fb7021c0f4820d1092333a2c4c13502721f7a2c3c77d1091000e0568087026e04d42c3816f0b12000c42e8d750b9e1a143ed91230b5e215442c8fa705f60fa404084cb00a6015c65b811d05c634dc09590af19151f6e0438137027235441eb8049004a1f6c029885a90bb021c02d85d32089212e837881588f611fc6aa400382de021c09b8135027200040138003005e00b4015884b0d0a1f6c40a87b900e600941eb91e9190e083496880c51abe11ec2d690a71aa91f6e29c81350a5e149c29a813919b61f6c6a8484b826a04e46ad87db19bd1ee609a813918ba1f6c62a45898b0e02b4043813502721ee42c487df804e1f7a3dcc0731f35161e043836106ae08f43dc80590b0e346c693887501ae31623efc02f005a345c66787db88fe199610680c48bbb00247cd45878f7201641b08357047a02b405080870b0e) (q (ReplayFast.packedGroup 6 0x2b4077931901724cba10ec0d714fa2c9458a848b1ad903be02b8003010e0d841ab83d90f6e03bc0028075047608745878003015a015c077800500f202e42dc85e708161a8430b852f0a6a098439a84fe84c310a459941ab80ea3e6a077c0ad0816437c5c98057198502b669780570006021c1b0813706ae04e407781ab015a0f643db843b040608ec588930d12ae0094029807919860d5c1b0823b261a25544ac80810f121e1c33e82610bb6343a130c5390a5e149c29a8c411a0631a48fe8cc0815b000c02b80ef035602e435080ad1a5e16e40438d511986001400c801700a602043c487871f4e19f4178807319ee42946ba86230bc619d433c85dd04221934130819885e302b4001805701de02e46a88cc3186e34bc0d58087000a014c04087890f0e19f41e7836106ae317c2c680911aea09042ed821919ee01dc48c9173196d03be05680ef1b01045e1b08357206503be07782f120d60f6402b87b7022e016402a8c56822f0d5c1ec80570f6e0d8411d8d2f027204dc178802502da3d9c077800321c2179c04390c1022d0bc6077800321c20f6402b87b71a5e021c1b0835700a601d411d821d0146045a10ec5e721a9045e10e81171aaa2dac0179306843b04d409c8cdf1ab600b43b8808103d21e240628fa723a5045e09a81390d0e045c0f480c508c2087485287c30f8a20cc17d84ab0102121c0178c5c843b3334679802d265a474208bc917199a1dc467940ef843a021c02b8d2f015a001408b80ef00a6005c00c80030b7230dc01480810f0e19f4178807319ee42946ba86230d2a178c2c442f186c20d5c62f858d1aea2c94120917c843b021c02b8d2f015a001408b80ef00a6006400185b906c20d5c2f387b700f201d48e0823b210a02043c483e5043a2f84612421d86ba0d5c179821d19e6329c62b83cf08c6024445f87c91549087617881251966087462943e5800a005c00c80871fc62c3a178cd3318b608762318b7e822f014c00c8d6d0f6e01e403a8cbb022e049469d40efa06e11840028017003234bc02b80030b720d841ab83e501de179c3db8075047629e498686230d2a19dc2d5821d219103be0028053015a34bc0018087186e0bc401480810f0e1e2c33e883301dd0f9681b80ad000610dc6c040ef80a635d434390a5095633dc0398b24815b000c0568029005603bc8748c1f23b62d6a077c057015a00b401783e501de335a2c4c6750bba19321f2c057047304d409c8be4835700b40178135027202e48428cd708f61992056c05707ca330c11c83e500b60ff46978057010e02b4051858501021e1c81c863103562c5459291031b1106ae02d808701021e247d381350272411c0d585d903d20314230847f23a2356a2c2c07320d502b61b08357047a035c2c483fd208e2c5459280ad19f508e61f280030b72021c31186950bc61dcc326864f08c211ec23f81e9041a161423f847b0bc61a54311805b010e19e4108879904721dc46aa8c5d090a292a3ccc47f010e016c04087710f0e33cc33e920e8b0b016c76f8cd701021e243c38fa70cfa0f9c2c29047090a19e462a82110472483c666477387ca015c09a8139017e192c05e4609803241922eec623069e149c59d43e58006015c1f2858d800a005c2dc85e30032188c2d5869506ba14d48b8858d0d761b3c365818b20ba193a2c6c0170b72178c00c86230b561a549a843e580b6021c04087870cfa1e2400283d11a5e000c29c852f0a4e14d42ee83e500ee18242c2858d0bb231046348cc1241a02443b980dd024a2c62304c05b2089177602d80810f0e40e40028073080216262ec85e11a05161e2f4861a87cb0ff44af930d241d0bc600b80190b72188c34a85e30b56185c33a821d8a5e0d5c80e417b810e04d409c80bf017a11840f4820d199e16dc06dc3e71f4205ea05cc441268d015e697800900060d841ab80570bd202e406d8241034d06ae3c487871fae40e41ff85850bb205ec66f40db801241ac00240b98006015c2f48009000a16e431186950171015e0d580570012001400185b9010e0bc40048005009233cc67b8413004e340c06d85d907ca315a0d5c057001200140248003010e063c02c93190356087406d930d0b0e1e1c33e90a5033217846ba4587804e02021a3c52f06ae1db210ec6a1001200142dc8623043906ae00480050092015c98c80030b7201f404381ab08961a5491542f18c461a5410ec5e3017302e4311800f00220d3c2938b3b0ce906ae0c780270012036c0568c5f18c6413463340ad80b2063c04087870cfa40e48528b6b228e35d202bc009000a000c056805700b2179c02380450092009c0438b9305e206ac63b80810ee21e243c381e91f4e19f48e890a508c2441464b41ab80922e4c02c8027010e02043c487871f4e19f485291fb008e021c2c285b70332337c108800f002216e41a785270c461a5433b8b3b0173193405c864e815b04b4056412b81ea03cc51240ad8006002400280ad008a179c008852f0a6a04c464190b716d22e5427f40ad801200140228c0e80af179c350843b1061000e05680030816437c9568003015a102c86f84291aad000e05680870006348c0d58d57005e015c67f812b1ae208742f08059010217749ab8786843b000c02b8cff00b202b410e80a319b904ae001805719fe01640568d230356355c0178087026a) (ReplayFast.packedGroup 6 0xadc2e281888f370de491e41338f5a1e6c0994da5911e1d926cec6150e8130c67a9877083ef30c40fb48858b8a22126ccc39907793656038811c9b1318543a14d7d9ed20ef26bcc3231c6d334e0798cd29aeb197c3ea4d718be61c726b6c3ab079907c661881f099d71e9c6754d639bfa37c40e48e009abf14cc29284e69ab71e8c3e681f49aaf3df41dd4d518a96354269fcd3f1daa498c7054d3f9a7e06fc0e58ecc9aab152c1b68d5181e604fa6a3c06900da08ea6a1ce0d1dd606c476b4d3f9be606cc6fd4d3b87f647b4024820e9a6f0ea413283cc9a6743cc01f8015020d349e2f48618997b179465e871c9a4707340e881b71dd9347e32c92b89a370dec7b64d178c161d02689c4c70dfe1b3c13e4d0b874a15cc84392b89a0f111c0454d039c5e07146fc4c8f874a323a67fce051c1a06e47174cab814232aa67dce0d1d2a047c75b4cf79eb231ea624c37b0aa23122679c1231bc533ae441875699cb33845fd81cf181133865fb8d1503a6349266fc06b02391d7e68a8ced03762fda161c2c30ebd31b66368e04964b157c5924cdd9b9a37440e48dd499b7353c6d181c919d1335e30c903b0bca1da2669c37b1eda333e3d3923a999b045475e4cc39e4a330665981bd037638ba65ec5950c310a8e151836699771fa43ce475f87360b1c10d875e996f22043c1863099673bcc70281c71da132ae3c18408994f01a4897409980e20262652c3a90799323e0ee823b1f26032432c8c8f16f9327e120823b0bde326e036880c992f102c3024c9387660582647cf552571322e2688f18990f423c7b84c7f822a0b4259fc55f167d31ee2b9902098ef4b0c7d781a300ee1402636cdf9036638ba62ec27b03021fd43a78c5c98d30e4c18483ba98cf0dbc3ab4c658e321dba631c6db0fb5317e37b877098bb09ec3fa83ad0ea22c6262dc5c5057931667bb810e98af15bc9224b3b9676224262ad0f90a01314e3b8921502a10b261cc82c898a34ae47e68b7c98931d647c68408988b1d440f0836683030e140c086df056d0b2643b888305922cea38bc0bb0e2d310643c8758987715441bd8c3b027d30f607e92e298773e347b24c37a59630c63e687a2985b0fac976477b8d561c843bd4c29829602ec96a4c2780ee069a07cc0f901fa0092612c5712041306e7ad814e981f3df41de4c0b9eb60ef25fec59121e10d361ad834d06c22f8235dc35b069a0ada13ec27d0d751dee3bd915683130adc15c804b03112fd6382912c97cb1b7c39d4be3870a3dbc7c2827d0b551f5680f83a10fa91c5e2b1814c8e231c5c3884be19f0a460c1b34b95808e46c25c9c6150d512e0e13e836696ff0f5c1ec844896df3a043958e8496d72ca48104b6980920fea5adc1dd070a000c7ba820e84470d0c111429d853a0d9a59fc101029919ce33985aa8e231c442d54b3b90060eea599cf6501da1af42754b2f872e054a595c883100614e2592c385020202ec0a64b21863a0cda58cc5ab0ff2067c17a47f98e021c2c2d547cf8ff21f3a334c6690cda16aa58ac5d520952c463a4900885ab104416a4811883a2042587c3712535257e01d91a892af16dc8dc4955884642d23c5c6e10f1516362e3858c92330e8c942417b8b5a05ea45fc5e926b5221e2b9924690eb0dcc92148718076469a433c039235921761bb863a8ee315cc3b8440986f6102242dc067241d212e2a49288902b10a485e42618b8e09823efc04f233d1f6e2b292d68f9311148af47c5809e41f23e0c3a51eb23d4c3e047c3a50e401c1df47c18ae61dc40a886f7022213fa3dcc541094e15f23dbd2a103e118ee2a7863a8f3315ac25092788f2f3f6c86f820e8f1b03fc0a6478b84f6040486b47738ae621dc4418f591ea6200c0a992b904323cf23b8c3a50ec119961bd85510f3e21e409f92531ec918c62a480f306f604fa2eec577075e1daa2edc555096a160a2c6c3f30ac64b92164c5731eb23d4c0a882c90ec1162637084e88a730c8419b4093847a0904049924e89570dbc91e44098aa205021f2c5710ed61d9c1c886592492054a1aec70321b108861a18393076e0b0c110433d8b824d3a16ac5d3005e16bc16a907f0a1a42ac1f442d590a640e490542d385aa0cf416942f180b2464a130c04d22fd08e6222919c843b17b433a417b8ba21c8430241178906418a06dc0091fa102b623b864c80af16bc21388868007000c60b8261010e04dc09c821d00ae05bc44e802480af0874002906b043a00141308239015a102c837847f02f604e41b0813706ae08ec02b8409114a22a40124057810e02b42058261043a0014661823920de118423f8139026a02f40f4817b00ae04dc08b80db07b210fc6ab8d55004a1a2446c421d8a5e14d410e40ad8a5e14d4056821d000902b6130852f0a6a02b4871821d80de01ac27e4117827204d405e81e920de118411c808702f6036c10e40ad84c2437c17880ad0109036e2db80da815b09848378139026a02f431b823900ae330c037806d00d21e3408b80ad02f50bc6130906f027204d405e864900ae186a130c009007a001210ecd511aaa33cc3cb8c5c81b700ec06d417b999e345c01d817a81df019c43a40b98bc2019c33e9067033102b604380ad0a7214bc29385351a06356c6c48d75237631a2056d30d06c20d5c11e821c80af04d409c80bd0c8602fa001c00300ae))))) (q (q (q (ReplayFast.packedGroup 6 0x24ae2a1892a9dcf0db477352118e1a13ea3b9c3950ee5426e370909b25e245d490884eaa60b0de43ab530186ee0502620c36f188144fe0b7913e9dcf355c0a04e099c1206c477352ff8f3e18c297ed02115654bee03b85f6a5c74b8c52b52f9a53a297a97bd0db05690a9e153857c96d317d42d5447f88fe2da2522ca450642294a94cc51125314b967e084fa9def072c0d88ef6a5c7095453852d780b23f1a96ac1ad038637fa672cd3f053a34945fb81bf19d933866728ce0a30b01cc8c24b3f870e2cfa968c5110a262b426fdc8c5094622f2672cce5039a07446a04d239a4637ea965c5430a7e27f26ccc36f1b3120f62e286548df720f437d5185a57e46148e452ad8a8214fc56c4e019fb60fcc80685c7057537f62dd85bf056d0fe62de83f89a47348c70081b9039e37f2700cd231c0206d470951b384f60ebc1794f018b224ce2774c39707791dbe866876f06653b962a1854115c10ace3ef84e705661392705ca47156a093c53c4d638f3e21723b7c3af0edd330e2e183f296d3170c5b447a980de46ca153c7a902a10a76153829c9983330c6608e0b0366072c6b14e0b9bea06fc7674e078a2614445ab4dfb9c0e3b9477481d31bf5381e7808e0b037a381a780c1bf03763c02942ca7b0496298a591d28516454a867ac9020a507208c2be4b2394ee4a0c9508b229afb0dbc6be8c669eff12ac1b78f7ea54b15f43d48152a5430924522529b863a0c245215285a50a296412a8a3ea5331424565529186d60dbc5375289861e2a82942c24b049e28f2941c24914bd086e1d0821aa15f1b34857527d90ba3df44e94d5b814e356c42e468d8d1a223293cd2910fb540262e08650844731ec3d787d30cba09440c88223201149be25f8504a4db05dc12b8ed6a4cf1574371875aa4c709e40789263201206c4099526384f20dcc0788c7b21820a4a804c3a5022a40227c4c9191f124ac2804d00918f5086e7ac87e90fde053c10d82cea3f73e243ac510f84f247ba7c1c39d23f53a062e486ec9ce33a043978e7281a3471406885aa81cf0bac073406980d23e0a06ac00b01a9397e005800901a5335e2df8cd681a3182400f80d099bb33740e9910e8d6f397c73881cb19b9039e07386b70505494e2e086f28e2f0e2c38b524f837e3baa3c6c55f071602d43c6524780ee3ef2897c14d23e2083a714c1b31c5108a61d68228850f0dc40f6828d050e44ba099c39f0ae604540998150a48b0e0c8bfc3a722fd490e1c1917ca477087c775521586d20a5a907c04b041d48361b78758a40f1bfc26384faa40b1af439c52038dfe1c2494646b58be21ad28fecc7b0df247ee3d691f98fda31fa8f7c1d706e21dda63fc279060a31fa8f5c305052d465e0059196a3d302d40a651e390f24ac28f0c70d0e79475e81686f29f870e347e151d3871a0d9a8e8c20f0c4647362e2864ca16b0dcc85a90e8a38b007400b80d0a3831c1484f51bfa17e21d28ddc30505a146e67cf8874a363011408251afa1be1ff235cc6b909920a0a8d6c0ed0525418e1d29062a3530a0417a4b3b87322cea8d3ce2d1d42047c761400d8036003405f51a5803602fa628cf591ea631428cfc6c70a9203d4937519d86d2458a8c9d0e91f1a212a8c8c3131aae21d28c5c70d0e81460e7fc8740a2ff0ca41e6517d8aba4cf285ac0f7216945ce3cf8874a2c70e648b0c3150775457e7ac8f5316fa4ae406486590489451e357871ca28b0e0c3ad4c65875e3192313c5610eb618cc32286268f4b179c2d540d58012035231dc2790f4a18ea8a1c1eb0fdd441688290f0a25f1fdc4418754a24f0e5c1db511f85d208ea889c5bf031508a67ac8f5318a60d6c628422584520cfc11251118b7618642ce86eca21f071c7305107a06614c481251058f4e220c7c051038b761bca878c55110e943a61b9854b01ee04fa871c55101ee4a6286cc4c121b143861c983baa1bf0dec2a88c4098a30e9462850d98dee13fa86bc03f020943560738282a193013c8d24ca584d23292860c7e50f5942f60bb8edca16b3e7c14b478391021e0c43a50b3801a005404150af8dba16aa675c55106f633ac20450ab803a003c05f50a78a56120284dc3dd07ae1392845cc7b217e2172618cc310ff5421e1cc92608ce719c43395085a0d601d4034844ca0ff0024083507d8712062283bcf5518f541ce0098009018141be2b983a502a12df61d28b7ca0cf3d4c93e5065a11e40d2831c3bb1eb631ea82ec1bd1c0941662018450a0a7078c0589140a09710fc78d50478cb2032411f5045898240ce1f58fb28307170432740fd81fa060c15d4b3b96761d8a815c17102de08f280ec23d03c6034a346c8650d1937ce1c38b3f020237ca804d26d059d3d5e95c83a50ae63d5a2c2c2410b0a08f2803c06920d53f8e2e2864e9fab09ec36f86cf16313f363a890529f6313042ad8faf87d613927d0c59b0c9d347e7a98d1f0e920e747ac8f5316fa0b2c06487ef03aa09027cdc3a906fa0f32165c39f0ae61dc4165815097071d3c5c14f75848208ec7b7c5ef10193db61c492929ecf156c7f24c3d8ac60e1c61e4eeda1e61f640a64ed5899214ea4e9c36b077927464e889d300493a163708da98abe36a26f9cdb723f20ad26f8c8770eb1314e2b983a51eb23d4c6294dd1875e4a926dbc2b50b920ae26bac1d71ae936a60808f5c8313) (ReplayFast.packedGroup 6 0x12e23ddc5bf0f7608143a883630e9e0d640b68d07124e16ac69885e9047a2c546884d079a0e17a468881b71a61341e2df82050ea21d3c0b688bd0b552f2e2df87bb1b5d2f0e5e1865f0cc62f2a5e1cbc70cba2f0a58ac215166111e66838c18840b102c10284791fb64d0a48ed3390b1111e6102891d081611e48f28b148b1314dc29280a3090111e6102891d162a16247f391db23e2081448e840b266217949a5847926821cf430f534ba69630042178d6e8b133f9c20585890c3e028c9a0534b883a10546025343923a2c529a0c5370a4a190c3ef86a109011626102891d0b12432458a45898a4a14cc2c44fe79fce081448e8c09083a35ca7f3c91d040a10cc20d8c00923b102c7f387a912393ffe5b4816d0b961f1468087df1a4a06dc9a04fe788663f9a6b0c71f0e4e1c8469a93431ac124767ff8bff16d23024216891d18092cb66068bf306c60d6411e8bf703722cb27ffc4271fcf368c5b4c16d0b7e1e92596c21516591f163a8874f07b22da23c9c7510e963f8c326820d08c22fa401a8b2681531a243418d28811f10c499885ed1a0a14b41eb816d0b9614943a8853706ca1ad4686804f0e4a3ffc42a8793024e04b46548c7d01c201e415581051fce1f1409d8145011e07a46158029015110462089156a6871d3c3a59342815b1d443a586810d1202b460251e78e5640a2303d3310b960f5c3a8853706ca14b4292816d0c0216b48f38d2b1af610c434486b50c0e1c946d853338e563582300c6010862180c34493328c031d4429b83650a5a14946908d6f1b1a1ad42f68d8f1b161c843428600a3cf16b46c6891d1af53a062d7874f0e960ab42e486f31d02132c38f83e91f3a479a9a3c60321ba2e529a1c2ad1d014d0699885ed1b2e07a402c8d25122e24743438d86a13b1d3c3a6871d058242743be47a58ea21d3c1ec87a4a6731a9499c4d538ea214dc1b2852d0a4a35946a983d90d694cfe014802b18454cf60978bec966f107c02c8b3710a52e465c8865b171d4ce63a8874b040e3f8a658c12719612c5658a8bff083a354a58ac40f0852300202fc05f16294cde392872f1a954cd667e80671add4cce3418d1d0bda34a2998c7510e9e05b41eb85cb0b554cbe3038fff0d12258c6c550498ea21d349978cf11a6a175489190491a8a1a0410e532f87b21d4429b874f06ca14b4292816d0b8a1ad42d585cd0bda4cbc6ae8d650e4e3ffa997c5af224618143938daaa65b16bc2d68d60a653171c987532384aa291a949c32b1949479e2ea8604a39f29ac5288255157d468e1cb836904f20edc10d87fa9b4b15cc1d1901f0cc61ec46d2511f86b6447a8d0c65d162135d60668d7492570de449550fb8ada150c95250d38bca186a841c3890aae4a4a830c30b21c13c661d5876a90e321c478c8e26a0971a1c48b4f299e5210742178f369e5338b420a8e269bc704c40978de2996732cc0dd81af1bf121464288f3708423cc278cc4291e61322e0948dee90e3103c20e8e2090a30ff420a9328847306bc77542058816022a05cc735017208144288e1904723c6c20a83ed1e41214620e8f1b09f221c2102c7350172081470c8833888a022a102c73510e21cd410284f91e35203e386811c840b1cd47e08ef301721cd4102878f8f0e178681c877c840b081440c877c840b178402d87c70f1e39cc4288f03101e39440b382051db9059e0168166901f479c0d8880e8f1f01c43e3878f036e06c4781880f97d63b723c7c12d21723a6408bc2c11f7502e639a81171e063c643988f290172386440a880f0f1e00bc9918833172b01640db8080822f1cd405c8e19022e21c60938ebc840b08145ca41178e6a21c47908f190e623ca405c8e19102a201c81c93230b72045c27c844a822f179427c8f1b0c363f0434e8ef3022e3c9a438c5b90bca1a9c30d87351e321cc479480b91c3220544039039264610ec78d877d10673bcc0938fc11d79033e70c812d1d3102e699187310e6a322c78c8f290b72179405c8f03019e3c84405c4472345033e2d990fd1e36033c1f1880720721df47798fc100da3af487981231d31033e23084632106394205cd3230e6a1cc47948f190b66322c2f2932d1e4202e4728846307c6201c40590391066033c78d806f21f5033e01a846321a63c9c3be8ef31f8201b40d3901b1d7a08447398065090a033a3bec5e120c102e639a932d1e424c8c3988f1919163ca40518edd0076428c407877d0b6621c405c932f02f902e679480a31dba00ec851880f0efa201c33e85e502ee468477980b91e4e41348528f1b00c613e48e740b98c461a5441880b9209521c6438932f835a4684779532d8b721794223932b8d42186a991c7351e3217942059322a6533ccc2078f36a39f3b2475e8eab0076473a992c1771ab5303e6078f4a9917322c7945155807e4552991c40f0852386489d8f1aa643154c27245238a62148c272531f8aea495298ec55309ca4c6e2948582a633156c272507f802a41fa98bc553247d4c4e2ac814ca61f154c7ae530da5ea19343a89120a617346c85f8150a61309644e9530786de096493d89d2877309641dc52f1819a4922815c373027d33760398ff88d6f337435b42d580b60b5262bc3a318ad1e2e1c3878a917f16ec45f4fe980ce3fa2049d02b01251ede1b887b6a5b70dbc96d5075873e41d22efc0670bbd)) (q (ReplayFast.packedGroup 6 0x13840008bed23e21042000c2050b9e0bc434185af07c617fc42a8fa7212e12542c4816d2146000405185c5193a1f14617805718550f8e1ec82f1092a16243a7816d0e3e1bac39587251b6202ac1f1818a923b0f6417884950b1208143a883630e9e0d640b68d590146171464e8c3f0f8a16ac69284631a0217b46cb823d042a100c5c5483d80de466a3d4c72b0e5e35223c9c06f23290bc61788d928ef7084410a8b1d17e50f9e0298d8285e3014c6c182050ea21d3c0b683d916d20bc46ac80a30b8a4ce461f87c50b56349401a8d010b9a17b46cb82150e420f9c6044721836e01648e18b9485e30f643a8874f02da0bc423cc5ed0b8a16aa178d33905e10ffe8518f9d23cd0bc60b682f107fe17143e243ff87fe33b40df83e716290ffe0dc81d117e60f9e21e87a885e30f9c17882050ea21d2c7f1818b0966291a1f3c053040a0d8c1ac816d1aba34642e287c51aa633d411e8d61042a21ec5988059087a2ffa178c3d9040a1d4429b83650a5a14940b682f11a62448c05185c518861f1435a80351a0a41246d58e8102f6369a178cd3110aa3e9c10282f10146310c01a84e121462472178c8551f4e16bc102868505e22d5421e85c501561e4c230802f07cd0f8e2f8928c85e3214c33e82f107b21d3c0b685f525190bc61b18359047a0814688821505e22cc421e8c1883171d443a5883c80a7014c5e5406d8ea2178c3a6867480a701b42c48053031616fc3a8874b0d2a19320c5cd6b16a601b42c480ab00a635ac0368589040a062c0518c9d187e0f8c60e892720360ffc67681d119122fca1ffc927037e06e46448bf687c716bc1fe848500c22efc409844d1f4e2c9c1f180390996328c62781451a65062e6b58681040a062c6d185d30b5e2db20c5c06d0b1232742e28053124e062c68883ff037e34d21ffcd11124e34c40dc8c090e3e249c10281b9036a350404689311b361c8464a8d071b3d062e3a7901b269e27242428c7080a736bc036858900a602ae3a8874b2399014e03685891ad60ff45e78483124e08143a8874f0a4a1d2c299816d0d02028c2e28655193a07a40558053251a26cc4e4844d08c630bc0e78c33126202342768479188e135c4f240539ad6120c051806d0b1232743a8874b0b8a19540f480ab124e08142cf805308c630bc0e781d1037230cc5f48c2b1262023402085f308f2311c0c58c4b050a1dea029cd6b0906028c03685890ea21d2c2e2865503d202ac2d7892707fa08145df844d07fe0f9c7d38052815702ac61f43ff993a17140518039006a308c5f88c2f1262073c619405389061764102881307fe014c8cd4bcf8b7e120c3a8874b0c9a16fc10287510e9e05b43408b53179e2efc4e4860d0b5532763a8874b0b8a081c32a4c89808221ba030c061090a42a2493c9271ad52fc63a8874f0e9605b405185c5187e16ac306864c97db028c6234927924e2f2e0368d92924f249c5a9c4630146313a493c06d0b12292223cc4630823028c61142d58c2a2dfa036c20500da249c2e9841123e21bac38f847905aa40a4895885317da40e402085d3193911e620891f1191211e40918cb488f310448f88c89235604b45ff4411924e174c0368205265a1044999860510a640e48c78cb52356482c5ff44118a66149427289270ba601b423c83fd040a0b545f88ca916a6113c0208bcb082221b43958853225640e464ed18f1ee231d2208c5d3193a13844039039082132a626884d318222f2c64e4bf1924e01b416a85d3040a32a42688d4918221cbc8d59029198a2fc44294ca98a661494272806d08f20ff41028b53089e46ac1fe852d0a6613f2036c4791b4601b41fe874f0a5a1d342998ca90e3e1cac39286eb182236c40df8ffd1a111bae2e486ea995301b46548bff03a24ce468c4ca988f201b43a7874b195232fc2e491f1055a357c3794cbf88f201b41fe844f0ba632a42d782050e9e149429984e50b8a4ce44988cbf18222c545f684d10372455c4db8bf31f4e4d3c42a9135181932fe0e88cad825a3202654d33919c101b623c804100da47c40468ca9195a32140e79339190132b6036808d025e353a654cd411ee204a465f406d88f2149429984e500da32a465691ab197d32b60948d4099532f2c64a91ab024632fa208d18f1ee23312036c06d195232b410285d3231e204c7d385330a4a13945e58410995b32b40de81b926723452656c12919e132a603691ab195206e4656406d80da466a656d339195934d60db8d249a0f356464c8d0122ae32c62f0880699331d3c3a685f305ca1c725e5c041055642cc0854b15a6722fda208cdb51ad61044651493180964762493c4791b451eee4068d108e43368c3908db488f311e429683fd0a661bdc27d4479a6721eec23c85bf0ea21d3c292816d124e183c2d58609003e0044889909b126234646b28735179634d2498c07d162a1cc439a8c991f8224c444e8bcb036e33c2498cd2b0ebe24c264cc13119612f2e0e6889c962b2c5440683270262352a58acd2d162a3432493d33908f2081449383fd0e9e14b43a685331a3235942f28ffd179633d2493c5330a4a16fc37584e5267211e41fe82050ea21d3c296874d02da36e42f28ffd0b56249c6848d2b179706dc84e4b15836e2272493c4d111a11bae3a7874b23e2357c375491d9b4e47c464c47bb88f22f2c3dd86a7123a) (q (ReplayFast.packedGroup 6 0x1d2c0e6832b064e2f7c58f8bbd17620dec8d790e080a717b42f785eb1ade4cd40298d8e839b2f745af86850372362c2f78cfc836b00ac054800121920ab46c685cb1262324426a85250a6613a48f2818b26621d342f1860d0c1e2f646c5418b805602a40009331219206d469e82ad1b1a1cac391818a836b1ca4397818b9b1e17946c340a9836a062c05491f102624cf20c5c001219202a415691f1190a062c0dac3ed0001062e0968bfa8153000405485cb1262149429984e9031502a600080a9031711dc8f640a980024cc42e690c9050a081426580ab0886110421a80a917f635046a48d390e5616b402d80531a9617cc67881bf166e21b2054c001015610d42208443266208140c585f301521ea40988c1118022fcc2d681bd1fd1062e00080ab086a02b6296853309f502ae6a7808b02623062054c1311811013e5f58d208057013c0009331005602a42f980ad17d602aa0bdcb4d06122d22056c001266202a42f985eb0be200ac0278205015a2fac3978d1519e234e48268d44815b000499880a90e12294a054c02b0152013c2fc800126624324102852d0a663fbc056933716ae100c27d40ad8002013c015933117d614b429980ab0bea13ea055c0ab19da06f468a402b815200ac00085cb0a4a14cc046818a815300ac00093310b9614b4299850300ae00048f68beb0b9600ac281804f0bf24cc43ef836306b202b4054823d0bee190c0da817b1a3a33b469481bd090634545eb808d126234ac26a8c80836b1d2c3a68b6516ba2ce433187091f522d8c3958da682f700043ef804f23da2fac05686430152172c0158503037202ac67c8d05011a24c42418d09082231f2056c52d0002172c01585030a6602b499840ab8372073c678408f80ce014e35590ad20da1b22027c02b00024cc42e587df0a5a1494299883d009e11145f58053011a24c46cd84e9192a47b426a8643011e02ac056c5eb09f502ae6808d2506c60d6411e8d970d0e08545cc408f8a5a14cc02b405380560004027844517d6349441e8d732662081429685331a82014c68080578be613ea029c1b520d241346cf85eb1b2d013e045802b8002172c056804f126205ec02b802b17d63ffa015c001266217341028d73191a2fac2f185e9005634746bb805319f1015e0bd80010b96013c49890c9055a02b424a93310b9a1f7c0f483d7040a1d443a7816d011e35ec6468beb0b5a00ac68e81d10d12015c3008cf910ae416c3ee8d7704be4c4408f821118c232e417192be811f00045f5816d0002172c3e285f902f6013c86480ab039a023c67641cd80024cc42f680a9219205ec0b685cb0f8a17e4055852d07ae14943a8853706ca1ad402782ad015a12542e6820500b2162404082fb10b2181a0bdc0012192013c15680ad0fbe07a499885cb040a05b46008c1117d62da43e285ed17ee30245f980a9181a1cac0dc877b20a1013e05680012662172c1eb87510a6e0d9429683590a4a0d7c0b6817b009e30045fd8b690f8a1ad42f68c0917e60bd460a82c71659013e05680012662013c2fa8d82809f05ec05680010fbe07a4998804f1ffe35cc68e8d3919f2178c0e68059209635da027c17b015a000499885cd040a17e467080a3009e30e468e8d3919f200a4344872100b23f1c10a8d7f0bd635da027c5f900024cc42e687df03d2172c02783d7040a1d4429b83650a5a0d64292835f02da1ad42f682f501520f8c1318d151a8a014c678426385e233b46868727265e215c3ee929b04c50bc602c8fc71a5a245c6d5417b97d60002056c00117d60ff424a8001266243242e583d70ea21d3c2928533015a17a482d8c1908a247940bd8ce1055a062a0bdc0010fbe3f6c321820502f602a45aa417b9b2e028c4a18c3e815b000499885cb02f60bc45fb80ad0d0e30242f18c0c85e305ec34080012662081469886890d0e11e46cb8d0505e2173a23cc00126621734102874d0bc634040518c3f0052424c390417b80024cc4102817b0bc211e469280a30bc630bc69489430ebe476c6564479840a0004998817b0bc20ff424a85cd0fbe1d3423c85e30bd6340405183e30e42084406c864308a23f6a23cc5df1a0211e40e68cf123b604b463e45df80024cc410281b7209a365c2e7c0a30bca173c6d580290bbd17861b1835917ee2fcc60485e3047a30342418215171a18345cb417b840a05ec2f08bf717e630340dc904c8bc317e400090c9040a016c05584790f1e020401480a30b9f30bc8268c4288f334140518943185505ee2fc8001266243242f5817b015611e468680a307c6204223cc001266217ac2c48d31040a11e45ca45898bf2028c1f14479840a1e3a1f1c0010b960814014933f12620f8a0bdc001266217ac864820517ee2fcc60a81b900ce3f1c5fd82ad182205ec2f08852882313545eb43e78dc21d0a1f1cc3f1856312c96b8c3285e334a40db8d04831724c427440ab80fa0d8c1b2835919c207446724057837e1754344934680a70854390400180a600045b48d8280030f9c48e800100ae0f6417884950b121d443a7816d0146171464e80ab0f8a16ac34085cd0bda310c6948d050372255202bc3d90ea21d3c0b684791ab9000617884950b12014c102816d0d0600042e28c9d03161f146a98d1903d233d46b081b9042a4142000c5cf05e21a0c10285af07c617fc42a8fa7212e) (ReplayFast.packedGroup 6 0x6c40e58efa85ab217c2d682f111ae0f6c1eb844b0902409443485630ac20b543dd444b8896217a434c3db07ae2d2424047dd86ee35422d6c2f111ae16b46fd85ad0b4a165c328865501821bac008801f018a21a472a41c7838e16943a5872d8b2e19520e3c9ad05e2235c0e3872d0dd60d6429283d707b61204225874d138a1d2c4d989c10a8625041bc875910ee3d4c62b895b04d20d8c4fc444b87b200641eb87d908951cb63a582d78b4a165c32741c78e9616942cb864f0fba0f644d686eb038e26cc6388b691b05071e0e3874b0b4a165c16b8654838f1bac1b18359135a008c00c8011003e2db422387dd038e1a9c120913f16fd071e4d687dd16da111c00083d917161cb445f8c71183233a46c18daf1a9e122c0e3892c8e5b14b4292872c97171bac5bfc001135a0f646388c1919d2360c6d78d11036203ba5b6c4950dd61d2c3a689411382271417888d70ad624aa5b4c48b1b5d2d9606688a88ef73b7c96a8e088e5b1cb43bd4b63879633024d6c9ad16730bc446b49179d9e3b4c0db8df485bb0df448b41b99dae3b840dc8ed085ab141c16a82dc935b26b459c4b5da3f64ae25abc39726112d262d28597169219425aad2e125bd177e2be85070bbd2ce62d2859f167219d25a9c38107992d3613287be969315843274b3987b20f742bc84fb07b2008c00c83dd09fa1c6408e4b3786de4ac2599c37d13c92cc61d592cc965b237425088ca964f478c3fe4b1f9042211a58ac3b322c928566b18844921b12642be42dd921a0b7450a49fd8cb212324fcc7dd048127762a1854113b927ce060815a935b26b428988e293e33b8c78781ad1dfd26b600c801101061bac4d688bc93cb0cac1e648c593ca23124f5c3250f1d279624c88ca81830e3c2b280c1029a006442f90f307b20f5c22586a12691272624d8457243526b630a934892ab0c4c1dd47d583ae03343ea494389364a52493cf6926050306008801f0c7e1904060491d871e053248bc325231922661be8898920f15847b648fd86de49fa468cf7d027d226613d8325057121ee1b78c6890e30e9c179486991fa26b405389408e5b1cb47bb834f0eb60f5c6b3813507ba139426887bb93fa0b74483472d87ae35ac0008ce900760f646c1859f00320f7437582f109ca428c268880713e640e428989f90efa1cb43dd477b87b60f746d98db50a751736465901f11510bc642f85cd05e11c9e0668e8285e30bc4043889c85e31dec178874b0e4d1dee37585ad11791ca62ab83e38aee160a178c72907c61bac47482f111310f8e09a855907c51ca62d2859f0cea1bac3bd88dd10d226cc4e2865b0e5121a637585ad0ef716942cb877b0c99217e37588bc90af15d427d472987b23d043948f3a90a31bcc3a1477b896222f20f7c57509f900ce0f7877b00651efe1d4904284bb1efc12e483d8aae20be2ba85828fbb006400f80d28ef74c9c12e46eb8dd61dea3e2c41d086610a479747a9881e106c70f478f86fa35b23bdc3d707b221c23afc4271c491c9e1ed83dd0e4d0a9e2b6839d054d1cb61ec83dd24211ca64e289b3090a120c7ab42dd85e23ed416e83d90e5a1ca42078d808e5b0b741ec840f1b051ca61ec83db07ae0f7442887278b0215fc29d42dd87b20f5c16e849510a11c86210840f1c45140e2818d1a8dd7102c00c801101091ad60b4816b0eed1a161be92928c0f094c79e45898aa2488492b441190ca1a2a178c58905e21042301ccb724ad104620888d08b9b0f6400c801107ae12dc041844a882310442e688d68bff1af461d45cd8b9a437c42245cd8b9a15442be85690bfe144c4f545ff8ace180a2c4c5ff0b9a0b742a883d70c0e1a142c488450d6a235a342c68511a11ad6301857c8d0b181c2ff85cd05ba154446b86030afa4bfc42246078b9a15442b386070afa21143cf863107ae159c2e685510c0e15f4422858911a1181e2e682dd11ad180e1ec83dd0ad215ac41789f08c0315a44f245ff91c6173416e851311ad0b762ff858105b917fe1eb8f328bc303b468d45cd8b9a22f22efc56913d5173e1cc83ba8b9b12542d6c3d707b2112c00c80110105162e1bd91e28b131e7c43c8b331a35140e7c6925688230f5c1ee85530822139c23cc6bd01da30ea208c3d707ba4c821f1c74d0aee3dda17dc0a118910bc626884d318750b761eb8d671ad615fc7bb42d789662dfa131c5eb0d32431212fc4470d4e187a102c2dd05ad073e2c8859b0ca1073602d802d0b1506d62d8860283170de42a187588153477c0b0405789ce49ac2744053888a16f442f404f80760fa2015c55722890006299852d040a00042e59331005602a40c581b51a7a013c2658beb1a42014c6c381cd0bea015a0e6c1cd0a0604c460241cd99fa073c6b7933520d221ec6c785eb1b15014e054802b00022fac69081b51a7a4cc41028b690bca17a46b78d8f22ee33f2027c0a900560004998852d0a66013c6c38b690bca13ea027c0a9005606d469e804f23e204bc648404f815200ac0da8d3d00024cc42e682051b1a014c39681cf009d014e01580a9040a000499890c9050a062c6c685ad00a6362c42a88690d921aac6c785f10be635bc67e8c6b009d06d60c5802b0152000486482852662172c3ef82050a4a14cc15689311b1a13a464891ed09aa2fac38b8d21036a361c2d680531b161a143218d2105fe)))) (q (q (ReplayFast.packedGroup 6 0x4d43a5838f1f092c7e3fd851921612c664a4893d0d82252a4fcd15f0ff527ce38682f493bb0eb412249cf84f246ea4e2c7151151270624d9250895312a456784a1159112a6254849d15d126f657e8b010df22aaa375c5431621090612086eb047526de4ad8f74936705340ad47218f8a1c844d6c7a91c35256e0098009017d255659481509283154c1f58fad0a62139a496d1630f821fea492cf5b203d23a6087876a91c71c5438784ec91bb0dbc93d83bc91af0d9c359875a91a315dc78c48cb86da234400c48c589d23f7c27248bd963e1192454c5790ecd228e2b287db10be402244ec321260521a61c4875a90c715dc2ab876b021e1db2405d2f1203d1ed61b683210a4f355c6a8419b805a06c402c87b5033501b624d886280a7014c2f185b91016188c2f1867507de0ec403691710b72227443485270e621b2c3b586730a5e3e12293c75b0a3e149c3b58f8506b92276326864f0412082c81b8f8506ba1dac28f90a690d308241c1827490cf06dc85246e38b360c9c13d859d0b221b8a42fcfc30c8e18d4276410f8bd6188c08745dd8e0e1772027c5b709a6013a42cc6230bda13b2429c6150e7120c61b7825b1dd120667b4887a902f15d489e48138b724caa04bc625012e117a008c0111ebd2016008926681f3004407c47f9802242ba3e3c0112405189e00886268f7700447ea4673802219ca3bec01117c51da60088be0869b00441a6472d80223172388c0110e21024e008809286bb00441ae46eb80224d3a19ec01106791b96008928c8dc7004458c4669802219a2317c0110ff1181600892f28bbf004497545d9802218ba2e7c0110dc917360088fb68b63004493245ad802240620efc01103bd16ae008905a8b4b0044371452580222012087c011021d13b600885aa804b004401244ad9fa2166c22f43ed8af21c143b34061882e12b4030428f864e3fb2146c04307e90a2e1849062836b00040da8cd519c60a3c63c41b585160a341488c8482cf01640b341998aa23b9a08bc1ad03862fca056c00119da33440d88bf681572f0c5c88b8c80cb000467481171b0601942d28ca3015a35ac2db840f10ce201c81c80ab0efa3442055c0ab022e06d42768da2815b045c0da8da3015616f48ad80ac80cb019408b8d83083a16b460c4065836a368c08b8d8301560fb46d785d900ca20643e384ed1a22019c0cc874d16b2198c5a844ed8a5a14cc85b84fc80cb1df42008d1100ca42dc66543ed802206d46d187510e9e178c49285b90b5506d608b852d0a6613ec055800119d206d40d981cb1a2244cc60c41b5822e360c20d80ab07da3264688909d0b22045c6c1841b000233a42e9852d0a6613f43be900f036a00b460c43ed8836174c0008ce90b621c7c302885320723fa46889133241630620dac00119d21d443a58813102e3f5c42c8849036a07a4340864e822f0004674811707da368c0d985cc87db045c2d28ca30156000467483510a4a0d7c29985e7212a36d415e829107da35ac27684d712f616e43d243ed8022328c0008ce91b6a0a441af8351057a1d443a785250a6616f42d584e909aa25ea08bc5cf0a5a14cc27f81170b9e36e41f691d51b450fb60008ce91ad616dc01d80ab0e9e1d2c2e88725084e0ffc89590291b6a328c42a82af1f4e013c2659252822f173c1f685e71b46177c08b8433183218060219034822f173c1f685f50bce177c03c8d11022e180460c45df8a5a14cc27f43ed8b9e14b429984ff0b9e177c1f680ab00f2180460c81171ff6344208bc00119d236e46d185b1268a214c33e85d100b204b40cd81171945180603c910c87db177c6d18433085a30641f68d928bbf1d443a785bd0c123f422e7c5f10b9e44ec60c45cf89f2049c66545cd9f7234422d6c415081e364c1f68d6a8b4b000467485a51a62022c60c81cb0362368c0bf8d108b4b000467481c3035a30648aa8d108b3f2f249268ba48b2f03cc09e45678e96021c1b3448180061fd2225c3ab0ed1050e1bd80a702850f762f2883083eb05dc0fa43d987b20c6c1898b4e87b32cf41908b4287af1abc8d442f198ae3d5480f4011967215ec008816081830da44aa401f8aee1d9a00cc36d0b9d004606088dd00220bc446b89ad0032007c59688cb01a640544548b650cbe0e8473d84bb21f6192c4744023874e008a16bc3251fd90b561d191a0838f39b491d8f0c818303040e382f111ae0044321856d05aa210c7ac8011135a006400f80d3202a173216ac8c50af9071e00882f111ae190c4ee40c185e227ca008c2f10022056a011c3252391004616b82f101820f5c16b82f101820b5425e82d508f60b5c00881c700460e042b2814d0216318c06083d885af112c16b83dd038e0e0416a859f0046006400885630966021423d86a10d4a05348bf810b25260cac7df8d231139112e2d2872c87bb0bc446b82d7038e4b2c16a84950dd60f744228879089612cc47188a311d20de494e923d139d112e4a089c1137a1e6c4db43dd8afa177c30043d789760b520e3c44b0b2e04d40e3855f1eee0bc446b82d513ba159c24a83d707ba15f4422887909ca1af4240459788960b5417880c10975112e16a82f1089612f42d6924308960f662cf859707b2006400883d70106186422745ad85ae112e16a82f10896235a240c8a311d2150c982444b8966144445e43db98da) (ReplayFast.packedGroup 6 0x47411c85730512246c49a86f9022a3abc109821525510a260b7816d05121be408a8ea9035a3aba144c9490492259a11cc16f051208e437c8967032204547564289926a1be411cc1151d6904360b7816d1dae08e478140c5818a02b41d588ea818b031405683a9021a058c44f889b02de05b412481911d9a05dc4554163815a0e9c458410d92760e9c1d4895312a21d2400b8021023a045408687ab20dd04361d383a912a60c1413c837107221f8c3bb8b0f07863aca062c0ad07520e9c1d58391018a04344a58a1b13062664445896a821b043405683a9074e0eac1c887470ada058c4c2894d133a25bc1ba81d704f21ddc3d5902082c702b41d4816312a20e9c1d48953002e008408e8115060a0f0c75e4163821a15b43a2871f015a0e9c1c88163002e0084144876125721aac2eb866111561b1408e863b11261bec41d463b82de18ec77582cd1d6d18ee0b78215022a3ac22b0c659038e086410a8e66851302b41d39077116104363a28117015a0ea41d383ab0722251c504899512ca222c4be40c58d7a1d143ed800f003a02b41a4875b0ac2031429e8021248604341d483a707560e444388289130a26744b789df122227fc1b8827903ae48b405380f70f3a30843f742898042003c086828912e225dc47a80a70fee4c02144c3710e920a2448189611322272c0eb863a85130dc43a4816d11e2254c4c588f703ae48b405380f70f3a0a2471e48f186e21d240b68279111623cc4ae90e901ee029c3ce8e3d228638fa445c2790e9247bc3d58c7a90e302b41d383ab129a24f449f894511e243a43fbccf70f391d1635e80ad074e0eac1c887f700561d144a6893d129224fc4a386f9246247e444547458fee02b446f86bd00560ea41d383ab069221c43ad855d122a15ac3a2850712f51d161b886c312c21d144c84915930a1b0c4ff4871941226544b2887112f91fde05683a9074e0eac58c891507560e9c1d48379123e1fdc36089850ae648cc44488790eb2495c2a188f502ae24ba3fbc91f06f226043fb8a16923f265c36089708fef259c0eb874707221b0413c87f71122315c4f3491793ae25da48aca1b1422260c4cc896b10e30dc42b9874583ae41d20f5c11110e102b64f285990b52280c3a580ad0dda245c6da40ad940607ac056891483d7280c4f28117140a0ca405687450e961d340b6891f126e24e4499892106ea150c13c839f19d234c40f587ef1be12816501835107992796501835113ca280c1a883cd14062d2450180ad82de05b40568d11035a33a2056c16f140a02b25a4c325126a24842d4874d0b421c7449c86f91b71280e0b8817316920e0c50149f182de05b44f849d78d82275a5c0ce4d1b8a06c47244a0394060d9a5a4c00316923e120dcc16f02da06e25a4c38106fa2d223c1c7830ead2d2644a88e5115615443c19256940b003c00b80829407003c00b801d026a02f400249f382e205cc1bf89af80060d9a497ca0312fa1b04502491791be239436088aa836b0ca40da48ef8aa613047ae873309fd207e1808336836b05bc0b983a713e5045e40f8599001e05c401085a902e62e540ab810517861bcc08b83cb07920f145a483670e9a06d44c2897b130623d41d28573135e4c2c088811510e225c208bc8ab178600840078b9502ae041440f801711de0bfc1e183c70652020c44a80f1022e24dc4978b971241045e0b7817102e605b45c08367015a045c63c48ef8042003c082801701062f2448188ef135e245a5e4c00f002e020c078889b122f05bc0b68317122e3a4c0d68e90978700840078b9502ae04145e14b93896e2e4a438c16f02e621c25e1c5530aea13045e485831786139a5cacb95119a15d47f9881f1792160c2d385a10b32005c5e58fd1096219325e5c5a1002e12dc7e84bc98aea005c0109255101e205a5e1c5a1002e3f722ffc0f10bfd2efe819814520492e6613c919e972f09e48714b95903e22ac45a88e516d30e5c5b4884a971b154c2c149af81e603d447a481f935e4b743ed838f026a22ac2ab800f0042042c0ab814d119a22d435e85570e9620bc18980f506d202842d3801d092a15fc23d845f0a7612fc46088c70a8e115c2b8846923ba207c1a2922e935f22ac0078021020a2e5444a89af11992cb618b9262935f0dcc5cb85570e963544285879d1eb205641c185750b062e3459689ae971b05642d3859902e205b425884b70ca2083c5c683c516923e12596c571203e408445288b106522cb25cac5570db213a498d8b9917292ef62588582972b155c2cc800f0db213a45ca84eb0a520fdc5d8c4b70b052e6636c847709d52e5e007801d017a192c8554b958b4e16648be838d0ca12e46088906e971b003c0b8816d003a056405f83cb041d2e2e36c8f5c8ecb1d940108017023a33325bfcd4f1f092db61b9919096d3220c5b2c80301812d662bc91c08ecb008400b811d0ec92d3e182830912e51d96010800f167204145a4816f02e205cc0978b4f06ce0e44182830912e60ea41d58951130a04542b98c7b1d0e1ec416383c5111e3a2410a8764969f31f41628c749693003c00b8021026a2ce40828b49023a2d3c08a8caf025e31ca5a7c021002e2d2408e800f026a2ce408288f712e203c4641812918e52d261ab816f02e627ca59cc00f004205cc0b682b7056a1b840834b2d82de05cc1d689f29653)) (q (ReplayFast.packedGroup 6 0x18648798385022d0b0e0d880bd00a6034410f800f002e020c2d385a10b3205bc0b683db182e18643be8116843f014c100824702de003c00b835911d2344410f81b112e1087e0b78171126e259449140d184ea02f62d08599001e005c1e583c90179014e2d08599001e005c10f88df07960f2402988d3017b055c04180d10c3223d444d4053817a237c02982c311ee1b14162896f127206444ce42c591620b1c16290888d8b0f2c6a6896680a7014c16180bd0402091c3628895058605bc007801702da26241e583c90f7e24cc4904895848e080405e82c300a61b1445a801700420f2c1e487bf11ee04746a682c5198d1b1636288e491173d2408a8c1a8d8b44541cb836f077a1fec3fe8f5910f2237428c854d0a921b144608b2511991b1608b87552042247a029c161043e05bc0b683cb078a0f243df852f0eda226c5f7912500a644a2161c21f21a205bc0b986c5075e25aa10fc0bd04d6087c45a4287826a0e2c7c2421f843e1d3405e8201048e445409a838b1f0a0e44472836f077a1fec7ac891a843f23ac05e826b116a080412388e5114a3cf43fd8f5318ae231a0f5c5531761034659c8116817b08042d385a10b3205bc2d480d111be0f2c1e283c912e6239444f88a50e8e0de41d080bd0f7e259c7c288eb1a220b0c10f88b103d6342a05ec747113e003c0b6801d026a339c6a680bd112a31344458287115525ce6378c711f09237e100824711ca22d44528f3d0ff63d6446f4971810630624b5c71905e9259e1e283c916fd25964fc8d9892c3021c3df493381062fba48dc8a511bf407c46345678aea4362100c89b040205bc007801702da159c35180831981159e44d8965126622d42b3891b11be0c7c007801701062582499c74b1265159e4b2889b02e205cc0b083c50acd2596100889b001e05b400e83c9071a0e241c788b504ea227c05e88ab112a0c440bb8e4b014e18fc460420185fe003c00b83cb01064264594820112c2190419983ad04d9080648d820092c3237c45a889b0e96091c2d0859902de05b413a82730c320e346778f85066e0eb41d887fb1162419c475495d86de0a2a380d0f925c90bb631186a881230bb41748366800f017404880068db309fc07544c38bc647da17bc70105020bda1a5c55d0db218e4316875b0e720d2c30584c309d9254e2f185bf223525461cb9309163e4c1a1adc3ad06b60a041204765864e1d922cbc54b0b2d050e2a781428f5310743d4494d86a6447a4a5c24d1ae925260008cda927f154c417486780b2219a49ec55d1715245e01f8f7088eb0dfc69b42d7874e0b5a1a6c3550699025e23a809691d3000467442c3843e0b0a46cc74b18b1088e1cd8222867304d46144221867208823ddc38b225d1d961d687ba8e5b0e748fe4677864e1cb20d4c00103510a76000829c86c70e7463f434d86c60d322b0c57911c61daa1dac57907060eac4749012836b150c52a40bf913e169c2d0816f048e02fc1da837f00061efc0da86410cee22948e28213848e158474182131df906d63b288d9122e055c0da88d30a26237a48bc157114a22c447281150736234c2a1856d02a21eac455887906ea1d6246cc24706fe05c40b6820f0eca02ec00187bf11b224f448b824702e205b41bf820f017605bc00e90db238a0e141e1893f1a22084c638493d82e605b400e832b25ed245e4a9896f1352259a46cc17302da007419292f68f7f05c40b9874d07560d9a3b2c8e5048e05c40b6837f041e02846248894876b02fc1da88b48cc31d2c8e943b5914a093c44d40bf913e05bc0b8801702da091c05f837f0f7e41ac10740bf916a227c0b8816d048e0ecc3b282ff076a02fc49e91150716083c05d88e5122e21dc2d385990c9a198417f831d061224e41148920817f1d9417f83b3027602fc4a488d911c925261d98313120502fe32080be8ecb445c12385a70b320ecc49e9115071605c40b6820f01761934330876506de23924a3c54d18821ff249ec89516520eb41d888b111d605844d4893c928b0ec41b3476582de4c0c3b287fd13be286c43c8b36922f003c00b802102e605b400e8755241a1af42a1854d056e274408b89168ecb1d94981421996fa086495c41b982de06e44a28eeb03663c2a4a2c1ad038a3bea49fc9f3015924f648d88de8cf7094c33d92ba92770c0413c92148cc305bc0b88660926b05bc00b816d0fb2350a499c3c5010e3e12488c5570b05058e7ac8b90817f003c00e891102c6192c05f492f875a0bf248ec6970d4a08fa48dd083022d24560b7817113b924460b8816d048e24440b1838d041d24460b8816d0706083c05646918cb6126c348468d8d1a4ae2481d11512e523de0b7837f078a34446878f848cc30ec433048f582de05b45b1438582e605b41c282b491e71af431d48f1a582160a46cc385111501862428060912705cc0b69108911705cc0b682b708f20ad2438c5770bb520ee38c84fe8fef15dc96447658ff63d647a986fa8e8b15b4810452786da149a37dcb7d208e4ae2362c8eb114a0bc446346618cde08f231dc0ed261d175e1c393128513159448e4239986200620b1c8b5113e096446c40c5969e25c41898988815b08e4062832b02c602b41a483a70eca05cc0b682b70dc2055c466850911a508e605683ab11d616a405683ab074e168438e816307520e440b780170042) (q (ReplayFast.packedGroup 6 0x4843a48a1c90030db419084c110091f1e3e38571091e26c428589e28f8f123c3e3880111f6142c4824801891e0f3c1ea83d30a9e239c394849508ee35a441c47c7891e0f3c1ea83d30f8e23ec4828913094a151c3a488388f8f04843a488ec8243153c1b6839707aa0f4c3f98837109e20043ce9303024204fa3c2c8ff0f0a2734247850b13551e161b687850ae2271a3c2c3970f0a0ef43fd8f591ea60e5c0a88111204215d484f87c70e3226323c2c25b12511bb61d885a48d8b1bb41b7848f079e0f4c36288fb11fe4ac425292208d8b123c1ea83d325b615c44d889c7079e0f4c25285888a470dbc2a685228c4f200c3c29297076d148e91092b085f70fac31386bd0a460bec812446b904211aa293c8b7011223b2247c52707a20f4c3628729092a12c446188c90ae2123c45383b1258e169432c838f071a123444b88a11ac620a244ac38f0b4921ae1e883d30ae23f2c0a946c58d8a23b2337c3210cdd20be09d81588d8b20bc362883d0a4d20be293855710d620ba449c54f21422172435c4b71057232446d857307a20f4c41548638efa421a42fc57307a20f4c48089091057126c943877d8cb620aa293c5270962230c293849511ce1df42b888c890b301bc3ec45278aea160c2ac853d0a4224fc473852710b215c44f1850d13d121663a383d507a620dc28e879d0f66408442c902310be24145008d1b024641ba42fc74707aa0f4c41b879d0c62143448545278aea239c3a383d507a6149c38888370a3a1e743d9902110b21c3427f811120de2804318891290b323e431889928a4f15d4473874720462cc49668705072213fc088884f0ae2267c48089e3131e0c24293484f87aa0f4c28e87b302a120ee2b889ec900b4c0c3fd8f59072e255481081111076266a3fcc101261d1f1e4f0856725151efe1b793028f6f0c847bf47a58aaa2ef23bec747079e0f541e9854d10711d962a692da8e4f48dc93047118ae215cc4f746ed8aa2153447f46e587a20f4c2468659202e236c32d88ec8dc70ebc2d246c98d7a00aa362c4b11185123e2b880cd07a20f4c24a848f105a1ecc80f46ab86fa417a33bc145241e042a339cae109322bb2337c25b066d19a67928e2f03763bea327c8751976273a317c3d307aa1fc2313c55b18763d9407688811956454a30ec63300c5181630a84b308a5177e1828309173d041e02291a5020d11de23b8cc287730dac1dc45d98656490c08445cf8096444a208c41110fd17362e680f101ea2c6a2e6cb1701e62e8a1a5c5c10c4a018a007c00f06950ed600783b48ac3003c2b045b1801e21622d6c00f11c5043e007810e8b53003c42f45a7801e228a2d2c00f10c5168600786e28023003c0084599801e1e92292c00f100903e600780f889db003c3fc44d5801e1f1a1edc00f0c4d0f260078764870b003c339435d801e19da16fc00f0e210b1e00788d88553003c1ae429f801e1b92148c00f0cd10956007862e8373003c3024171801e177a0b7c00f0bb105b600785ce821b003c2e64105801e16c205fc00f0b5902b6007884e811f003c2d24089801e1492031c00f09d900960078024809f018c85d403782ee1eda010c6630fa900760e18e04802f06dc6fc400f803a003c05681e9058e226c05f8934801f003c44d80bf04aa22d2007c89b003a16842cc816f02e205b401b8089001e0cd419982a91a5e34c40dc8d4305b60a7c30e843f05be1402007c089006e226c00e85a10b3205bc007802102da005c0dc8d43009e1cdc30d8445020a042c2af923e802f226c00e81b9006e226c00e816f002e05b430a90ff1a85022644d801d0219013e15782850e3e0bfc44d801d02de005c0b68ed71dd606e46a180b913e216d487f8445087e3c442058f051e0e13440474037913600740b7800f002e05b474a8ed7037204346a18037009e1c7c39b873513e23c4414884d50b6a1aac364886b1fb20224205844521463c12027c89b02de00740b68d4303723bac76b85a10b321874867840b087e3c147838cb1009d0b361d18f60858f00740b8816d21ee02b2162c9251e790b0e32f8726850f3b6470a81b11ddd087e0538c3710b9080696f8b551e7e10ac716417399663bcc76e81b11c3103460d78efa818b3c9477981b31db902f62a688dc80a70f6c6368ed1037e3b8200ec0d1018a014c1238017003a02f41b788eb118e36641cc856f0ff63d4c3b1865901a6245414588b0822f15d42ed40bd80a602f413488b481a3014c05e817102de19bc1d88245002e007406940c58402239205ec20111ca02f4029816f02e2031406888b511d60f14132915f113e21dc0c540d1818a22d41e489611135031658a80bd80a608042d38599017a0314132864e818b014c1d8874d040222d42d38599222a0a1c32740bd91d6080446980bd00a6034410f889b018a05cc0b68ce70b4e16842cc85a9050e1df488a81170dda240c4d189a10d823b8a0b9c053075a05b400780170042020c08e8df9024e3aaa062c8d3017a014c068816f001e005c0b9816d05860b147798cb31ee243cc83d838501890b1646985a10b3205bc007801702da020c1ed8e050c321cdc08b832711263eec0938eb08587014c06885a10b3205bc007801702da06bc0d881b305860eb4162808307b6186439b90ef022e224c7188fbb1bde0b3445842c58b42166400b8f251c32) (ReplayFast.packedGroup 6 0xf543c285450ada1fcc440812124ae0d044ed84c122390d0624783d307aa1e142a2856d0fe6220492b862f108a04841a0434793b60d0648689ec85f704843c2856d05f6123c2a283d507a628740aec74706f64a02090c121098215740ae857925ea0d043ad86d1021e22a44e28346821f043c2d884fa868315e41a4834f0eda18a42b0415d824215743c2856d05f6057450c850f13860d040768c2d13c20bec3c286e51146283a1a0c48f05f620fc4c383730aba1e142a283cf07aa0f4c09f879d0f3e20dc3fe83411ad232848b084e3228a269a0aec48f05f6048441f898706e6132c3a98785248624f4362917d134e03b41c68397181e09644a74121891e04ec090815d05f61e1441d889a85f71e142b5848f0a8a0f541e992ef108a15f424a85130a2214a444d89bb13d224341df89d914160bec31f8a128a530e9429447278e1a008a294c785091e15141ea83d30e9215ac2888509112e1fcc4408529136a490c92b89be8a53123c3c285450a521e9c43a85091056201444f87270a22218c4f186e112f1227e4bf89d513ea1b847d8480590560f541e98785091e4bbc444856b0ec21bdc2a287490a2214a43d388750fe62204340889f0d7a3d94452880490570f541e98785091e4bbc444856b0ec21bdc2a287490a22142429487a710ea225c3f988811056227c35e8f65114a26d492189be914b225c1ea83d30f0a123c97788890ad61d8437b8d9d065622b244fc785091e151428885290f4e21d444b873d0e720cac30a8974912f22dc3c2848f07aa0f4c97785290f4e1ff41b68399077604bc7a546e5891e1e142a283cf07a61904372470787061492335c6e1113114a624787850a8a0f541e987490ad6147226fc7071ba214a444b84df0cd605c244bc28117cd1b964a780a710ba11ae23587a287a30f4450646c594022874507800f0c7218b433cc7090dfe018a2d3c48f07aa0f4c362427d898e09f21a3c74d0eda0d1c1a482c7a2420b1a247c785112e1b9428488ce87b70fb42f6838f07da0f6c0dc86230b4d02de2d6856111520ec42f68678816302c405b8024891b27b4250848d091e19645fa896c8dcb227c37292dd11cd228e1e783d30a82129c45e87b89143144c509489f8a26238244dc5090a2627da41dc50916622802413c3130f7d1b96372883a891b0efc413848c9077144c090816111da2cc447046e58a221424289856b0a861d1c1ea83d30dca46242be46e5919e20ec24a84c11192126447088bb11b6230c7d883eb177e1b3436e92e70dc90b360eb82cc91271f6c316808f0cd62712435c56509821b9c08084e890c7271c4f18fb11361124e59889a487a315e40908a0707a20f4c96483ed13da25b41cb86590ad203342498fc902a512361e883d30ad2123242fc66b07d920ee25088c884430884168447f88fe0a2402688398b860fea402c9b9135618fc4df4785824223523bec19105a51c460eb84908a4f099416e44a58d7e050a247c3a10e21119e95c848716f9048609088b702ae149c233848f094a225c1e783d30b12153c1ea83d311da239c46d87490c8215cc40288a0894b408c3be448f88ce149c44b854f08c20f3c1ea83d3094a1d242b9883888cf149c24784668efb123c3be846788ce22ea3bec8db0fee22cc1ce883a8dcb116403145278aea230c8b4848f0a4e1df44674527892a15d42ed86e50a2a149a372c48f1175149e0ab889711c2232492185710dca149c47346c59a3615448504527893e20a2252c121091e230c44b8527094a1e144734121891e048445d449f90f21e7c68d88f31ec9048628a812088cb15d484f412188ca048408b88c288cb236c24788bb11c2232424f885f11da17744598393091e22ec464849f07a20f4c41d857108ca408447687af0aee1b1242fc56f08cb0f441e988628243048423288da909f0fdc98b446588ca15dc964848f11760e5c46488a7092e1c4241dc8c90e22229a232c46511d9148e1b4892c88cb11942914805814e4772400c54f16d911963a48465100a123c32085731176228441d92dd100120ee1ea83d31126225a232c80511da123c45d846508cf125c464446588ca206c3fd883b07660f3c1e98467014205641cc8b3f018222b2232c74910760f541e984649077153447348258be20afa402c8cf091e1df628588ba8ecb156409a85750fb6170431685ad003e19ac0b8816d205a025c22f91970511148e09088da88cb15cc41b412188ca151c46785230ae61d943be846102424b7424788bb100314544704465879e148c3a483d307aa15cc41b881b100211923b2c3d507a61d923bec523072e1df44f645239002148c4738805100244541cb882511da145441d4825a22a0e3c4008397091e0f3c1e8908325ba1f6c365858d0b823cc42d883ed079e0f4c4c38a010a8e11945b2882490770e3c37689e90e2225a2402c8010a4644541cb848f138626fc1c786ed12b21c444d84523879e0f4c2914801891e129625288ba8efb0f441e9849b0ade1df493047c789361232393c74907aa0f4c2b787268f0b0f3c1e985888e23033443546c58f0227f496241218d8a123c3c287c70242243c38889130e521a0425c47118d02217a090c801100a0e5c2a7883f10761c44090483b8e922db44c348058d02123c25c8728900320ec427857706da200450985dd0982266c1848804909f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ee0ad896f8e2e02ec4b7496d83ba351c0ee896d12f5158633385608b9f156c1f884e68897408c225822119ae05ca109c2210b9e05ca08fc11f1d79071e10981c6932339b46ec81b71ccd25ae4b58f088c3341c48d345e58bca18624c7c0d913170eac311898a8ac30eac2b0498d874e04824c5c0d91b22090a17cc19f05f1236628085f322d623624c4d16b0a01179620185e50a0118862bc8c648b2b16543104987963a31dc49e850085f31c6c17c40858982261c0358084930f010c01f84e680d701ac0379254930b02d40a286d982321b6222ed08f12b611724c1d0bf205519a64c084fe88bb469408e42a58e8211743a140d18d660a9437940c5818a03440de81c91da1088633482211c3206fc77944ed9f6218dc27645cf8b9e07f415140ef9dbe3c8477c81af01dd033e6f180ce81a303447704981a3aa13ea4bfcf29119925f613281dd06fe496a4bdd19b041d25e62c8917a92ef14d435c4975a3961402071c13701c521464ad90ea8f770574135861506fe214443981dd0c8618f426a8d3b0e7223ac84287ba90a30ea40ee826b1eea40546a384050d2e114204fc78d0abe13042028403086a139427384ed01f6027a176c61508a2100c17648059ee2020c037867f89aa1402176c6a905da19fa2d5d09110a111762e4867885ef0ea41bf9015169a20147c88f8f1f9a16aa08dc1350e1a0bdc39e87410f1a1b344608c4504fe027c08d840521e9027e0f0802508ba027a402c3a903ba3dd480a8015100925ce20388c125f614024b8c6790e8125be10783d712610bde38682f692db351c3ec43d78b8a083a17bc73d0e8216ec379859d07ae309c17b496b9df206dc71641bb83763be24b4d02d2205259e0ce811b09dd1ae629986b906cd027e01280b5013d259613c80f123d522a627688a887cb115c06683e492c313048ba4959894e0b524a7c449008611424a2c579259124f608d8119016524e636f86110e8524de1c9839514e9031e84780c6926b17948a3493391fe1264497c51315d524b6571849915dd24a626084fb00f2427a454c7050e72185445449258d7e35f2491c71905f111e67d88479208922a626085790e0a2d644548f7309f524861c68521098e22c43ad48e7a0aa239c57a491f94562b2c8748a8e92372be457982d514fd077e09b8ed48167077c0598024923304ac51880f11529245648a84a109322b7248acae9094e2b5a452c74d03ba2512188c311114a2902188c311060e2a2a489ca4b147e141c524490f86424a22482cae110f62a92481c56d2549177e48285df12062eb2485cd910ed924162ef89049213046c08c8024920b0c841898b9c92070c6c5cd4901863e093c19b48ff8a262b7a47dc2830b3a203247ccae505e229fa47bc5110f2923d654382f115d923ce56c849915c923b62848af691d714848da48e796121b1c54d48e58a12144c57a48e38a122b92470c50915f1177e18785de91bf09ec17e48db8c9218dc03148d9815a113a0efc1df004923562a1853f15ed234e22d810c919f43242274221844219a2077ce7d1e823cdc0778ef880a3022c02848cd81b202ac7a048c98e720abc3a048c7988a1932151c0010545230e7f5803f089d2306307861300c522f675e81271c3122ee26384fe916f12b429d45b78b221bca0efc1df2281066e2db819a916b00fc14448b38216009405782888037006c264921e816b02bc05a48b18c8e1bc238ec27f0cc1168e22f85a30b361c72456c1dd04ce083a455c191059d112e93492c30895229e1828b98914b0c0452148a380ea009200ec01d1da122861028121052208f244fc7db03721cdc33686a891370054004810a823f047c74c47bb84ca07743dd4897833e24ba445c6590fa9218e7c3819f0ed11c0e0ce8f868553191c15440b5816a009237ec6470b523f0c1c287032259131637e8384869f13141a7483b8c8e18d4031482b8cbe2702402cf9105051fce2ca91488ef3256c835458f8ef2163a3c8c5430afa3e8c94e422183a641720a7c397061204540a787af0f5a3d643e987ed0ff608823c2c397111504863a78ff0800f0484003458f8242163a3bcc1210ef11b962b886c482bb0dfc0ae46c5873a0454079930a8d27155425883e28c0b0fac30243d584ca0f52332c30916d518be13d866487a30c941e845a78bf61a4a2a2cf5318bd141e2b885068a530e342d2450f81e20c62283c65f019a407c7e489c089c715ac24c849388ae407c06686632491123e7c19020891b0e641298f4f12310f561958f9a87a7128449541418f3e21e4090837b0aa2346c0a092b101ba00c43c842cb874a1d247ac8f5305961fba1e8c37d04f6199417d43cf833e0a7a1dfc87724ad0d3e07d9032868f28543dc43418692314a17dc7ab11121dc483786f70222008a0aec26b22fd04863c2856d091e15141ea83d302ba0d0417d81210f0a123c2a289fb0a0e0d1c509434182421e141a087471142048417d8785091e15141a3c493091a0f421a0c48f07a60f543c285450ada1fcc440834f06821af47b2851d10061ecc17d8121068e0db41cb83bb17aa0c840888b5914250d1e090848f07a60f543c285450ada1fcc440834f06821af47b284c10c5e211417d84931426143c4df9033068d0d3e24787850ada15141e983d50a3a1e9c17d812101da169c7a585130926284a1a0c48f07a6) (ReplayFast.packedGroup 6 0x16dc8b283830af607f4921804f09c618540ad85650fb611fc0dc862d0c721b2c201870925ce432c22789731dd907f62db8541042e15040fe44e38a82138a10bc0d70af6027c73e84bb0d4a1a5c7368e831512085c48140938126288a315ca2f10ba299230cd3151445182651d80a714e117be32d8a828b9318ac1b345b7a2ca0ed42b291668b430e2c4b7452d89822482276c5411219135e2ba88ee81ab035463b42b186e62592151c2b105450f4e2b483d288970e9c355441f86d6453a174c2e9248d0ffe21c9158878b09947cd439f875a1682180c30123450cf61cb895484470c341114339884e0ffa17bc04f14c50b5616a83ec85db03c498542d590be199c45442c384b62c82152d023175d097e06e80068227044c003425d849e2c8210ac3950496274a109cae914fa1974577418d842a0b4a049c85d14b101d668986df00c5014e07c8288808f06340258047051100f601e88b4809f15ec8b28053009e09941bf83a9079a07744bd404fa2ca014c2bd936104ca0dfc1d483cd009e251403a815d05ba084c4c9407580a6013c8b2857b26c209941bf83a9079a077403a863d053a2e0c4cb407580ea014c152916480eb014c02791650d0a024c4398e5f12fa41ac03a867e8127014c02791650d0a0dfc2bd936104ca0ea41e681dd202a2d347ba866d00260054004825f12fa147c29690db12b60d9c8f98f5d0d2e1eec94c404fa2ca014c2bd936104ca0dfc1d483cd03ba08441d981e9012625b425d89151b263c241b3820505b60b6477c896b1e8a3b0c12e804e81274594029857b26c209941bf83a9079a077425d8915012621cc161829d12da186410742c3a2ca014c2bd93610585024e8b280530af64d840498915097609941bf83a9079a07740f49015169a17bc161829d17063dd48b8820f1dbe188c304833d0026170c7a190db1e663c247508f3f09ae257a161c093054b09941bf83a906620f32049c26506fe0ea41e681dd16620cac17b87751cbe25f40498f8f1f22188c14186610c99097e1d4832b0d723fec87c84fc84270ea413282071cbe323c0ce906b12f901ce51182f1145d014e8b2805301de09ac2bd807305ba026412f84c10e9a15e4809815b06722cfa04cce8502b501ce8b280530c8201cc04c82070426190c49981fd8442269204cc26b06fe35b4811833080e715ec0ad916501de026402982a5166209ac039409f9512033457740738f1a035c03988050c2a0bb404f81fc854b4594598805304d6026404580d700e623dc4c84263965a295212fc9a7040e0bc455389a915d50886289811a8427150c47a42078a262c2a0e3cb0d156226a458441bb947e198c52540ef81de238428488f8836b266c54441a78a1229fa08dca85019a2baa077d16501a32cc44724073947e292c1788a5680a74594039864b00a615741da80d70585014e039864b122a014c9568c772046138a039c0d722ca014c0398c77163a026481180d10af60b0c7d8863702b61e3481e893d11b1035658e90cd05c61402068c57b0c3e022c25484bd119a031679b8e2d083e3cfa04ccb1d18ee43d4386832900ee460a039c07311c902460e58ed680e7014c2bd936122ca0dfc59881b5013203441d3917f0e1a03540398cdd0122031206ac0d10e1a45941d380991662014c1bf857b02b64a644d0811b187a261a068cc7700a502668b28053065231da048d0e5230a252404c8090818b42340d385b70e75014e2bd916501a20314029864b0976245407781b511ca20fc1618ca701aa49643bd40ef875603ba029c0c501a245941bf8053079a0eac1d380d901ae071c4d34053837603440629165078603bc06c81b50426014c65381c702e7144c542405389820a948198fb1055e47c4888805281df15e44c7876c818b15ec9b080d122ca0f140dd8221079605cc0458ca704c60364103840b0982031412f8445087e03bc48a90332632245c4c442638af21dac131876c82e7459422581728443144c52941bb91ca03468b28b3101a206ec8b28b3101b20dfc8bf8221194e071c5418a7514fa2a24543839f0942196c3754221a2ca2cc406c81b504260b5415284ed04410a962bd84bb122a25aa110c0d911aa23841108495123508862848af320222b92109c57b011612a425e896a83fb233c02940d1a2ca2cc406881bb8c962682068d165166203641e583c50af64d84068817301160b5427689a082e706d48b2837f0af605cc11082130b7e07f482284bb122a38b40dd8f2083fb15ec25484bd0c36179c4bf40d1a2ca2cc40da83cb078a15ec9b0837f01a2022c1528613087e07f431b88c10cf2268c643850083fb235448a891a81a3459459881b506fe05cc1108213000207f42df836701a21cf46f180b8836b06d43258958854b1d0c06282a50b920344622499ba03e2bba4acca51147e292452b854112b10b56201860f133506d65288a3f14ae06d482082d4934f29d454289a915110b0e06c8915058526864ce891509c50b0e271854115ba29ec1618ad6933b4ab49218ee489c726844ce82d515d2138c56e40eb816a051407549a5874a240a4d1c71323512686541899f94fa1f0c544499d960e2bbc2838ae293371c242fb491b8a12246a30bc5b90c2d26660e881b71df5265e14885851159264e80a866d075207741bf8993053d26560e881c31dc1264e0908b830661)) (q (ReplayFast.packedGroup 6 0x43a47cf831883b7408424787ab0e461f8c15841d983ca3e520cac6d304f9064e319864505bd05563fd851b2541011e1898f790ef900662e28046800f15cc1b683990e92006459d87fd0cb61ad400340dd8a8a1dd2052c5e50c3d001e2b9836d0a9e0e6400c8ee7067a232c3fd80a501ba3d64003815281bf094432f849b08ae15343a38571074227042488829105a0cec0ec81db103a21e43f887b30fae250c939929f02aa089401a85b30d5a037c0c981950b1d0c1e906825b060e3dea415c49b24e51bf62d885008ce3033441542a987621bf428f92c50ed619c4154455d898215723f7c37b0d8e4acc874416b871a18d4292416982d205ac3f745a58cb62d721c4c3890b49193624d85710c992356135800303ba0ea41bf83d7131a1614467c66d053d19ce2b987490ce61f02466c1911b9d224e36981708ecb224c3b248b5a02a161445a41f1814e07c442e489d8a9a2272150c54f014e21749118942848300ac2e083830aae1d2c1d4826503ba11d4001866111ae055c15082410ef222d672f897c9157092c0104333866a1c1c199471d83ba0eb438e48a98f8a26b2452c5ed113f3ee411f45bf8b7e0af244ec24b072a2372426c1110e321192423c6bd0ff1211609a838b1149007e382801e900b1c3483787bb822211923dccb3b0cb62b5a3c8c6e720f906263208188804b078c012462f864e18ba3bec31306d20eda3b6c7ad0fda1df239dc37b03ae07da164c279059106261c486db064e09ec0c446f590ea2a72375c325230d0e7e518885d14cd0b261cd82c886cb078c38340e381c6042a164c30d115507d694e8a3883e70dc412b831702ee07d40f980a106861cea0fac25703e9003e00786390c5a0952151c36f0592495a08cc35d06ca120207ec70d075a04d41c38327073e09ec68986f512ce3f340318119079236dc07e8025056e078c15146658cb6342a1a3c3970cc9071e2bd81c702c10bde1b5889c83fb354456c41c783fa1bac59881c715c507f60e381fd0dd62b7456b899d0f8507f617b834703fa251449642f7a2ce0e041a381fd04d2071c375917f194a0bfc342856b074a0bdc552876d15ae2a4452481150f561eb424e87e30fda2b1c30a84ec868f07f44a281c715c615ec37581fd04d20d1c0e3899d0ad615f44218f590edb408455246eb838e23fa2aec55d25e90cfe12c833e8cff029c9124673897e20da31bc36b06d2296a310c6590c410cfe1b5927d067e07da2a0c4c717cd13b61b889cf04f205dc37b920505290d1e7fb917e838f071c0fe857b068e05842bc8b312592144c5e844bb966205821a3c1c70af605842b685410afa210c7ac90210af207f496484bb09da0d1c3c88569054a18368118a268ad3408c55844ed809e408c52e44bba0461baa253c3992611071e0e38915094e071c25d804f0ada15042be884d1006211443c8b070c1a29c45ab8ac52486238225dc57b02c2071c253804f0ada15042be857b108612ec2768f53250e18dc92188e289db211443c879f0ad21bac2718c6306522a64790831714a1129e0e3867f0af605840e3891522ce129c421884710ca013c2768b07161629c42d38a5689db3d642b690211ea6013c0fe857b09da2ab49438aa689db3d4c3b886f7257219647ac8b7d019241bc0888381026a1d2c7c387db0b82194469381e5242612ec78f903e894f15b4422887910863d4c027860d0ad24a1c2538636838f071c8b3804f0a8215ec2b6876d09da15f45328161092a15b40fe83a904d20e048bf8ca5113e19cc94e88771eb24bf494e887706f2347c553476d838e459c0fe857b0eda05823bfd2f915851db62b688431eb240847a98269070245fc3b647759ea63d6483786fb022231523b6cab320de1dc437d81110dee31520e3c76d0af6071c0b04707875a417a0e3d16710863d642b69021038e081c31681fd0702329413488431eb23d4c37d88e5107e1c1c0cf8330838f07f413483a9108a21e44218f531eb2013c0e3860d0df631440ce81e311ca0e042af810d0db20534012804925d91db62b684ed125d16de33685b68e7746b414446f5864e46da1ecc3d9062e1bd2355c6ab16e91bae4218f5920422ab235cc2572649169e12b85a68d571f0c5b9467f8ada1ee4276851317b50bb608a839d05d90f5e0ee88ad00060f5c00088a08cf309dc3bf464d849a075c1d084570cbe489a0fbc85d014e07da1dac30d0ef908861d18749221d07f60fe822114f50a962b283b4844345940fe82a50441128e1e58e72854b14f477283b5054a2b8a24cc70d0cf108860fe9165054a08844968b3111fd0a961788ad6844315b41d089030afa03344218bd31eb2408415241fd84422454326822103fa128c24c8aed15de4a7443b90231eb21d1455344a38ad619341108499094607f48b28aed15924a7443b89331eb23d4c8108771154e1bdc33cc3291b3919361108499009e29922b4cb05253a29aa110c04f03fa08845438a590f2215a453e422183fa08848b28b31009e19345868a710ada1e42326c04f0a8215ac1d18b110cc618de532879115d9071e0e3929d14b91836586929d14e108862a083a10442240a08fc11f1c31172603b811c842f172422f41fd842e45940fe9243253107f610b81fd094612642898bc48b6f183435444e3946a21745354217a2ca085c27192430a1223ca271c933042f) (q (ReplayFast.packedGroup 6 0x190c52d83a9070219541348a9d0a860de42848a951be205cc68f8a8a81bb03742a1804f012215b454f8467153103762bd8c9301ba013c0488a8d153a490c30240dd81ba013c0488a99152a14fc23340dd809e02442b68a9e8163421c572404f962a093407781c7009e45940c58543040e0dd4289850904d2190c1c083a90ad60dc426083650162329406e82ff0fc2210c2be8511092a18243ba8a6102de09e40bb91ac86cb150c0778365155d0dc62a180ef04d20ea455483659a3e37c2126c0ef009e45940c5820706ea144c2848269070245fc2a181c70ac603bc57a8173098221dc3ab92d10d7a3eba0c5d165009e195407781c70c8629bc1b882690752081c3a483a503162ac418282790e8a04543d587ad1a161ddc3f6865903aa48a4167418ba2ca0e04027865501de09a48bf88b482e73d4c7ac856316fa41bc95c87710192044432c86f720a61c0c08686d906c9013e0e382070a12013c24e848706ea150c288856b03162ba45678fb10d7a05cc3ab418b838e013c24e8543040e1424243824d0ad624ac0c583d3095221f48228fb10fca03b435e885f1495121e2a188c3090e062a24ed165038e013c2888207093a18bc9218b0515a629bc57690451f624a1c07686bd11121f8c42f8a548c5f013c28981c725a22c0c5368aeb208a3ec494380ed0d7a22243f1885f14a512760278509040e2bcc53383a515ca293412b8798849b15b43174207840e14242b681c715f21ab4058851115a9081e10387530499081e2b68ac5161a142457c9243040d0f3e0ee83ad02420a440ee83ad02420f3c2e7417390ee05cc44044678f862a4a126c56d0f52013c538417388ce4a0a077d16701de05cc1268513038e2a14058851114f1093612680ef02e6071c46b80b1093a0bc42888ac8893b15b45868aef093a2b5246bc6ad05e224ba356c56d040d09360e3863f02e715b41268a891506013c52c88d70a7e150c53e841f14ee1ab40b948d78ada267a126c8d705e22ba402782f10ada197406c8a65049a09c478648d78ada2c1c0278a7112962bba469c90909fd0b1612982c491871424533456d8ada459245ac513161122a60ee8265116922960668a2e8c4f28d48828b028adb2cc4048856d0c0b144c54d456d8756408c2bc876b0dee15b4289848f155d12ce0668a9287d728bc0668a22869f0c4c31340b18c2a12cc30283eb069e112403780b1204a234c8834185a10206140a646118c222a1a450cab914be28a455b82a1157d07c60eb885d03e21e740bb8f59203e292a2e7c2671f2505be2e7911d0d9a05ba42fc37102ee0c5c14d482da59a0d4c2a083490e0a0fb437e88eb0dae1d6a338c6711f921792388c4570e2107c61bb81f0901715c440547658c7e1d92124c39b04910e861cb83a090530e0c652471d826e1c722a0c6ff0a81208e1d688a08cef19dc084481d9186042a3f5c5491249006e09b801a8f8b1d3c46b462f94e218bc53544878ada21dc4408f591ea6208c5be92b90afa121c57247698c7e330a141c2830ed11ea65778b0707a62c321d0c3a507422e22355c0a714b918be3e18a6488cf3d647a98466893b150c1d080cd093a240a304caa7093a2a8a2f7c60915c5156e10986630bdd0d061a0862e842b3d6c10a43658162053209cc13906c90e7e72f824481330e7c56c40918af6058404882850132071c2bd83c504ca16840ad44bda0e60a22048c091038d12861d6819d11bd0a9e0cf88de81234594048828501321a148b388e5020241149684091a2ca459c25e8091050a02645988e8501fa0a9c2848af2854f23b42a182a70f521aaa153c115054e142425044bd838e241c048c091038d0ace87c8c9b0be614020e4c3b1070a08b45c140918af6058404883cb11ca056c080855b0982411415984bd0952187c7038edf1e42072479f40918af623940ad81010ab6130482282b30116187c0488e068f530f4c553416f852205ba3afc8a90f8a1ea43af43c99f9a0f222d0c1dd0b41024604889951a05024678580911c191f5e67f8999249e3c2a012c0251ee912862508ae48eeb15ec8a58a468ccf2bcc3ee8a3488f3002495a44739d6e0f2c75e41f590ba07d20d3d01f01a342fc3184099a2ca069c06881a708e6071c31f857b0eea199c23c809925a111e6822847902021ece0398a3a8eeb069c23988e506561dd424c92988eeb4a644708d9d05e21bdc5538115211111ce0e3857b166215e480985610eea2392068c57b02b603442398e8511c20bc4471447381b2035c0e3857b11ca040482284a9097a39f47a080cd042503460e3857b02b64d842bc874d01a213047b38b3f020211cc7d9416f8d52182c0b747758ab61ba41f88fab0202056a274c6e909d109260eb824925451b4e193918a8ccf2bb41788b0c8c23033457640759a261c1442f83ed0cce01d403186110e71037e06680de8d6b297c4a58ab88d5b2a1c9218a7e8cab18fc0e341a794e605cc2bd815b1d0a069a08fcde3023d18ce13c839b23de1faa2f2c3a124b916ce80f81418f561e7c87840cb837e397202ec0cb00ba05022c7c04d07ed15168808bfd0de5146e72781b11b8d124e2e092d30ca912462f58062874746fc63d433ba03e094c605421991121eac10c4319914a3f420fbc37703ed0b7e63d90c1127509f62b98492844f0e8c11342258982231207bc6c301ee) (ReplayFast.packedGroup 6 0x3dfc5794233845a14fc2bb81c916062a648118aad222e2afc80988d104661abc54183850a1a1ba4579422d9532097455f853f02ae28d41168111039a2c140e48b0320462ab4574839d0ae21434985863b15e5097629f8a99039a2c140f6c39703922c0c54c853f222e28d41908f7f03d907362ab886883932a6429f81c90bba0c9c12e8b0702221c348db8a8305e22ba20e4caad039a2c1c0e48a50839b14fc8418b05039a257455f41c9839a2afc29f9083160a4b3c0e48a831eb21fec0f8425d839a097455f41cd852a0a4458383a50ae60cac29f8299039a0ad60ab8a34839b14fc8418b05261603b40798af30dc20aec275873d0e8607342e5844521a50a6608a872715590a560888291160e41bc3d5879f074a15cc29f9083160a055c51a930b0c6203b457982938dc24c3a148c53f0e0a234212ed023160e41bc7ac87fb0a7e09741488b0284bb408c583906f1eb21fec2b985390642091c19e87bf06d62c14535874b09022a0c12e8a508523420c58287bf063a2942116c22d150608cc8118aac846714fc46886f7022a07243d687ed076a2942116c53f02ae28d40448b05075615dc809837d15d215c411682dd16662ab4581839d022a0724362930b0f562bcc076879f0812028428a8acf12822b740e384e2845b14fc52888d10dee0eac2bb901306fa1d341e58233045a46cc556839d022a07241868caf0f5a19e41b341ed8ff22bca0e4d0210ae22ba20c1c4f50b4614ea0bec0f3094905d684192dd02150556193827b0ff60d043fe4153822a207c0aa830080a7195c955404f8a860f2c0298487010e013c191825f061a0f4c2b183a906fa09ec1e482b6809f121c02784c504ca12a41e580532179013e132826900a60f2c1be817502a6013a0bac35f0e961d440c182b6809f013c1e783cb00a60df415a8277230e158c1d48467073a04542b890210f5a1fb40be82d0809f014c1e582bb0d7a0df48c3856304ca12a424382690a7e013c36d809106f21d5467b8876809f1d741e9804f0bf63cac49a8f2482a705d41e98487010e099425482690796014c1238153120e1b6c41f8c630a26030c0e786bb20fe34cc24e80a71ab6112c406851a82a70f2c07680530122054c08081450a12152413284a906f20ea476e8e510eb207b443b8879259a0f3c16582fb0ac505d607681750a1a1424080815282eb20fc051c50d0a11014e13292a703920f3c243808704d2099495a80090b8a00041d480530122194c3f98291110a0a4c61e834d046212748af83be80a707241e7848704ca12a4134853f256a002400580a302ea091c029849d1ab6144c48383d30bf61a3432d84668393121c0438bf90b8a028c1be81c9258a147c4d9429387521fcc148834d048a112c406414381e6050a148c5911f41097e2628317090d07360e68131025e376a0e6cde7025a3a2a0d5cc350a5e14d40d584fc829b4d546a640378702158c262839d04f200dc0488565022a0c140a683d3248614243ad80f50d7a0a941e78c7b02661eac3d687e30fda0a642b682ce829b1cb415283ce806f13142b180370756073201bc25f0702158c26288a70a12157c182811506ea09e41ce83cf0ae641bc24787ab0f5a013c3f187ed059e0a4c076814d1eba028435e86cd0dba0a540c784c5060a121c16481ad0a8600dc1d482910b9d0a4e13c8115073a0c1483787ad0fda0b3c3d587e302660a4c2b6c1b1090d097e2b181150a7e097c1e7866508cd15ae28c925e84bf0eac2b184c5039b119c2b8848f02fb1bdc1214169860a09e43638f9682a70244281849c80630dec92b8503189221dc0188f5902d2054412f815282cf107401681b102ce16d440881cd0f121e1c7eb867d02fa216c31990b8854f0eb438d82a685eb09ec16e83a7064a1c6c17a819f04e1013e02789bc80c3013c0304563809e2aaa2a1c04f150114fe0278afa8a2f013c55e4513809e2b6a257c04f095d144602785168a13013c57844c5809e2a5a254c04f14d112760278a32890f013c5274467809e2b9a1e9c04f15f90f3e0278b0086e3013c5664365874a15cc24f88890f560cee3b8815106231bdc3dd430786f60dd4512426f880a11220ccc3990331081e31e8003079d071e0ee91d0834b1c6446941918ae219c20c3c5b9226d037e2ee860f0c26071c0d286930c2a061c0c8815701be28fc53d8a87150629d453b854d04b60e7446e4191830e17743078613038e06943498615032107c61b7824f063a449a0c8c1c70bba09bc06fc1f101be29442838a4a81bf17740f880df03222cc413982071dd5037e4578ab1155a037c553426f838e177451f8a7b150e2a0c5118a750a9a0dec1ce826f060e29da137d137202d081e128824f157d07c606b8a49154a2b7456b819104a203347318b3104e5061e2ee860f0c26071c0d286930c2a420c12680890e52081c13780c3030e111c59188a10c6e0c4449b83b70ff61ff47ac879f03e22e0415f901f0c3229ea15fc62b15ad07c65208a1f149228f40f88a3e840f15dc12687db24f21cc43b341c7838e081a126c5570b51081e1d89200838f1314963405d80ba05420c5c39706da0cea01bc04f0fc61f2c54b8a69006e293a0b9c2bf113d05be0b78b610d822d020b7c6bf0d862d12077c3fd09f903762a4930681232bfc027d16701ba15ec0b080910ada013c54f80ef038e)))) (q (q (ReplayFast.packedGroup 6 0x1ccc39b862d0bb2490c1c190830bc21d2c3b4808b00a215d400d83c323e603541e58025135d03562fb81b9080e0472012c0d5046e068401241e7818605e472141b9821206e448c835b1bc2109c6ee41b9818604240bc84108313056404bc0950ea6003c271908302ae0cb204ac095031206e435080968313056404a8753001e138c01586390c5a1a843658063012f1c243a040958ea6003c41e84e280330c5c1868b9a801f179432081890b8e055c2da85c70372178430586390c5a09543a58135071e17940c48641001e0a243a080190bee155c04b84bd1dda055c591826d0d5233ec2bf8fe08033067c04a8204801f171c31c862d0372182c12a87410bca06242e3864102ae16d40c486410b8e18b42f281b90c1612f400791970aae0e3c776801902ae04d426f874b03ce2c8c13682051a7e295c51e8a4b004228fa2e3c6390c5a171c12a933b0e81171e31686410c7e430c2e3421f94562ad45308ac7043e29e22f2c161065218e43168255248a1a8c3a045e18ea617842718699248a05822f0c6971079171e92281588b8b369453245b5875a20f40ac86a5097a06e434b819f203a08fa23dc4b910790f8e2ee83b30ab20f8c1f6c70507da01d434d846f865a1d02162c0e5058a4b3c53c40e58ab20f8c09a85dd0aee1d3484192dd097211bc23d853b0512039444d811d10590b160e48ad3058a2b222d4c111022a089c55145a5902e24a489c45a3872e0dbc3408f6b0779167e22b880a8afb2b042868aba8af70fdc99483f48adb15c45e3456b95ca1434575456595b2143456f40ad9e9a171c05684d908b20fda29fcbfd207514e617884668a5f15c4233452386fa1baa28fc5fb090d146e2f0866a8533154414c44f5813a0d9a25ec38f22fa18fc44d84bc89d746e415844e382c202440ad8565006e20fc7b68509094b14341e94037806e056a0ecc3d313520f3a0b7c16f094a2d9a00ec23b03b208fa00bc01d1a8606b400b44a58ea605bc5af86c716851276231909722a212ba225ce45024e371a222cb8502ee2ea2208c411025a048c6df44119c76049c6de43c98792213a204c59f1d490f2698b804d261d0d6e0938433025a3a321a6c657021224641a1c8e71d490d061a08ea7024e37d21a0c1290262379215ac90f056a2b02180c75b0f8a22c2073c81701ce495216fc38b23d101469538050803b007477542d18c8a187215dc41124ad00c61bd82bb0061001e33d8006806315cc3a4854f06f6169401842cb9d76049c70841b185960362065c0cb1baa39940d88e608197032c6e781b31b99032e0e580ca859f3b7c77b8e291bfd0316062842f085a1054712425d86de0972165cbfd22da0b2606f922a816f18a405b42bb8ae63e220bdc17b063a0c345d542b5863a0c245a542999392495a138c5071769097659388308473033492485e48413082446342339a9a07b2113c57506521c3492284ef122208e487a421b99be113a0f0c57706aa07740f0890b2401072629f821b157e0ad41198aad022a0e7410d8abf044e2c140e4853f0aa203c4327930b0dee15cc4688b06849f1304264810a8467086c55f853f044e2c140e482330e1a0ca40ab873d0bfe28d2119c21b157e07241138b050a7e055c313421b8a7e15d41138b0503920e5c189821b155a03045b487fb15e613043e08b070bba1c645818465022208b210dc1c9044e2c141898115045a2c0c13c83750e8e0a2c6348b070ff64b3c10d8a82845b1b041484227845a2afc1cb81c902b204d41c7825d16064b743ed8af30d7a1b5c07a8233160e0b7c55682270ffe1eb43be8b7d048e093c13880c906b5089e116815904ba2c0c1c781c9157e1f6c35e92dd15e603d41198b0705be2ab438686d70d9604d418983970e961f9490a834304ee09c43be87fb1eb21f448378b7d0222032437e82951506089c5744295875a218a138c74b049e0eb41b381dd239d093e55f8a83049e2942119c22d02b20974581853f071e15d448884950fb61b5c55f81c90bba1bb455682331505097614a853f0aea08b455f81c9098209742918b0684bb0e3c29f822d157e072437686e30aba1ca45418aad092a08ce0a9823326c508b629f82b50a7e15d40448b070ae60e0c0e4822d1606490c579891121d21e747ac906f2042044455690f522fe0ca438684ef04731d0421d817e845b072429f8089160e1cb4556850d15e607b40438a5083db24fc01586d1098215d42ab874b0a7611bc1a5871b102e100c25c41c983da2ab41168b07039226a458141ed94a22a641168b0703da2afc17d879f064a09ec29f82390a4e29ac12e8b0502ae1e44333425d83da2afc54c82390a4e29ac1168b0705f621e4192827b03922c0c1e8879b146a37cc579423983da2afc54c822d160e14fc0ff8b0507a20ad20ffc3a704f60df43a582dd010e07fc13841ed845a2c1c1d2857303922c0c29f81ed146a0db4528831f04720cf437b811108ca1ed457941ed9532097458281ed03920a64581425d8a7e08b458381c9160615d419083a51efe1efc57987fb09821f020f6c53f15320e1c2ac81ed0eb62c12119c53f0aee192c31a8add0b5a0f94574422d845a1af40e48b03153214fc1198a3502ae0e1c55f832104ba0a4458282998dce0a562868af285230dbc3df833d0ad61ff212ec321072e14fc0888115155a1c643718465160a) (ReplayFast.packedGroup 6 0x15ec2ed846d10e601947b3835706c236b412280aa826f24fc2a984c109ce15d42328929211e04742bd813708da01947b3413f8aea3e2c2d240bf86e2154c2bb88d1202e0a4c98784c10e1e1ba42d680bf01ae18a43ca8c6e813b02745478371027e155c044879d1ea61e7c7b68ad115aa1dc417d86f9154504fe56987a71106087c5158f650d7a0dc409f88d10dee405c2bb81790aa605c4568879d0fd23d6449f9023262e2a8c04284c3061e408408a857105a61cac0c78f2507961f5c5a8413f95aa04fc0bc8371043e0d94515413f827e2f320bccacb043e28ac5698171199e2b4209fc17115a202743cf813f174905c63ce8f59166205c41258aa282e30ca438687410e7a16ec0b882dd05ae008c2f48c2704d2186a0b8c70d16620dc404e879d1eb22e9c837811108ca07ea04ec21f14561e843f2809d154605c456882b106e21af4360802b15a505c6598809d04da2a8a04ec3710aea0274142817106521c3439e87410b7605e42aa82770a6214d426091d70f3a3d6411b837082f30ca438687410e7a16ec1d382850b0e1c343a0873d0b76268c0bc84b9127d05e610f805d012e1bca0b8c28502f2408c3ce8ad5043e04241b8817115a2079c32b840883cf15d401585c10de21ac43e041798982408c1b885750f3a1f0456a409d843e28ac3d3888306e20b1404e81790aea13040f3827786521c34334874082f30a1410f810906e205c4162827702ba0ca408b81790186390404581311b7909de10f8a2b013a1e9c44181e79f022b4204ec09d03ce2b4a0fdc57506521c3427f81fb11d614d419d41e7850a087c084837102e2190431f81e6813b0b141d38371043e28ac1b987a10fca154c569874b00560e0c007863f0c5a1af4568831b01e20a5c13b8575107a1304352800306ce14ec04e845e858b2a8c1b8879d0fd209b446886f706c509b63ce8f59049731ec2b69020801b00348d8413f935204fa10fc19302ae0dc20c9c05d156904fe17d8aa281ab1304986405d81aa2b5488a813f0d02324c162813f00ba3e645688321066e1fec7ac8193203e2b220c9c05d14f104fe02e8c93043e04fc0c98871171d064e0c98ad10642092c1b7839504d9092e567821f0c7e2b4a10fc05d01aa2b5453c824b043e2a3c0a990231545087e649821f1456035456a81c905e21d9456942f19926064c10f8a2b0496017453c8395158e2b44190854d1efe23f44238aca8497017453c83950392064c5688321049629843208ad306de09b659a8ac8843f01741d98e0b043e2b4c02e8a7903262b441ca8c930fd63cf4565849f0ff9087e02e81c902760ecc320821e8327445409f81c907c6324a02ec193192604fc3fb805d03d20e5c0e48951260e168c08885190a921fec5658f5908ca408438c8aa2832704fc1d88c9307662b4c44a8158827f035456a405d81aa2b541d88c9300ba22543a6839714c22b4c1b7813f01820ef46348a8f048e1204551413f908a09dc64983b1112a2b4c3fe87e310f22cdc56392cf0e2e02ec56880ed064212ac5658b3f151e1b0490a405d8762324c2bb8a2b06da017429483890ed62de45b883970ae20d1c4008aa303262dda02ecc930fee01743fe8ad3027e072202eca2b15a6324c3fb88b903922b2402e8f590ff604fe4188a4680bb15c41cb805d165d035609f8a6107320354564856f0ec22244401932313a5035637b82f1027e0e643a48c9314c22b242b788ab14f203545158551077e0a8c7ac8f5315462df483787630aea032424481110cb23e1c41b8fb924dd0356178813f01aa2dec1368a8f05162a8c07e835b15a109b609f82f101aa2dec1368c9285e30354569413f81aa324c569836f027e09b65b48acb03430e6406087fb1ea60c4c2b9877106220cf209fc0d515a60dbc0f483b30ae60d1c551813f14f20bc456440d59926068406a8ad107662b1c286826d1595068631f8acf080e068453083c3148e096c1b78f511591101e523839919262b1c12e8ad301aa2b4433787fb1ea6498456443c38c962b4a1adc37107320dbc19083bb0ff63dfc1388aca86771cf44b48740858f2dc43208a98812b025413683710aea13043e0879d058d0256136837115a60d9404a42c7907e055c51582a98a9e21d4547426d95a209b44d48aa284db2b441b8826d04e21fec55a8901148d09b653c826d055204fe1608a61151e04fc55a42a995a20dc413887fb233a2ad2138c573074a3d647a9833a84db0dc413687ab20de04444448573074a159c3b0426d86e21e7c42e8a2b02ae2b441368f590ff60bdc55a426d84da21e494e8ad284db1e7c42e8a2b06e20e3c3a5906f0222157c09a8c7b154615d426084650e360b1a09fcaa300ca1fd409a911714550356007847a812f28ac84185cd0212025c5db8ba317820dcc2a7826d027d025e515800f01aa025c1548bb9176609c45c342a9a1d209b63ce8f59046f022456a85a920dd035638f875301aa28ac2a5855721d21e747ac81e724ee191c1268fc304820aa435e8bbb09d62df48378aa301920444385819f0dfa3e1a0dccba121d22f020d0c41f1591025e38f809683134b740ac417182ae173206acad3012f2a3c8418ad0812b055c51540518a424c6a012c57511e1003e3a9800f09c6178404a8189004a0f2c5c940258ea6003c2718557012a062401586cb02e2025c320863f0186)) (q (ReplayFast.packedGroup 6 0x362431182d71b39052e0a5871305a10c561bb92bc86230dec1bc8a20861f12c48124303814e11a2178c575002d0b5e35784908323005c8118aa1105e28a43b2889503920ec408a8a7705ae2adc0c88ab885af005c44a83b114ee1d940e4864b0d69015e2a9805680eb15d403a925485ab0d541a4925a8103102c04042d3881612ba165c40b07d10b262058510858f102c200405d88520172162c42b00b90af6213805c8563125c02e42a98a2a0172152c42500b90a5e211805c850f10bc02e426d883a017212fc41b00b9094620c805c8497105c02e4243882a017211cc41300b908de207805c845b103402e42258866017210fc43100b9086e216805c842f17f402e421386d20d3a103c315045906c634e81b0840315c411c41fb84ce081a0d2c579034907e63ae855a816f099c05b40e78aea039a0f3c4230939061e34a8186839b073400b41df8712005a0edd083002d039618184ec808f0da402340b7875a0f5a056c5bd0b1d01d62a9857508ca130498785f109ce3f4400480ac803f1c1459880750976177400f92cf03b6077c4388693016e44045fe80e50de60cb439e41df8976076c2ac92cd06920d4c967801f0bba15e40f381df22fa1f6c41680e507b6150436b810f08fe0fbc264821a83cf12ec2bc81db0ab2160c2ee8b3107d9077e25d92cf003e01d438281df00ba037c39c80b70a89077e25d857903b615642c1840b0971076e5988158816f12ec9668357259e007c2bc870505aa154c40b84c117fa02da0ecc42100b907562b882ec80eb01d400b40a381460b2a0dcd09f098226020d7cdfd17c901d638281af1192037c00f85e300ea4b3c88c41af835e15e42aa85830d2601743828b31259e01d49668353069209cc1498357003e1d340dc873902b2022c2eb87170b1a11c49af875f0a7613cc67d41b981be178c30d86df0b7d06be966834906a601d400f9083035e0af436f9136835f4b341a4835300ea007c38281af1b6e0b243a041af855a1ce406f85e32001065e285805c83270e7408a81930a32076a0c9c4eb0e46193a0c7c6ff1175040608081c882f3085c29d417181c2203a03cc171122e05e403c8185889e0244258826080f3038427c80790e820ca408e41798e860cac0bc417182e21cc4386815702ee031c2a9893f088225820b8c17106561cdc0bcc15702ef04242a9822482e305dc0b884750c2a055c0bc81092106194a0bcc93f0876205a0bbc5750f4905c63078c270e7a47c448b80df0c2a03640e4810112260a1c0988e03035e37da0b0ca4b0cb6295a0adc017153a2a7c1b28a248297065416841498aea077a09fc14b018504de6098a24821b2b7c1908ab68203156c109865f151103160219056817f0aac90440a38262028a055c20108a60172054c54f08d604f2051c1291bd5026e2ab801680ff01fc02e409188a2031402e408f889a1c8402e404f8ebe017201bc3e100b9005e0b0815b002e00dc19283a7070e023c02783cc811f023c29c83ce811f408c01bc563006e026c5988517011e02441b7852f068d027640c8b36813705841e984870ac6045401b809b0e1e4adc37b809d0f5a14bc810409d8ac600dc00b815b0fda0ed428685430a120e14080855f098213a204dc037012f0eac1214037879e0584047809102b6005c2b1809707a63a14284854918f61eac43c8037108212a201bc017012e0f4c1ea8036812f26a42b1408f8ac6023c0ad801718c60762047c15b054a0582029c09b1145005e0b080ab079e005c01bc5390a85005e01b815b01520724134809d07a60e9c1c084c5015632941e7801701221b0404b84a9011e157c0a480530a11025e1eb8c8f255e2612047c09d07a6131400b80910d82056c01b80a9039202ac1e78381090e329413481e902ee06144748ee30cae0dd409a85c12062208c43b887f03aa078c7ac8f530f9a1bec0fc92af0142025a00bc15b0152072401b848704d202741e986410fb64a9c3168017011e028a00bc66d033e08fc0348016815302a4284809d094902a604e83d308ce02a4289849b01560f3c32d9287111a219428f868a8157408c01b40a988ce131404e83d3063602a40278211019a035c25140a988ce0274054854301ae033423385430cbe1a041e9848704a217ec735853f1cd102a60ad855f0702131405484870b4212a40c2926c8153056c01b83a716a5027601b815b070245fc0278211006e0ca423380d7019a097c7394097821a02a202ec193013a02ac05f805d2486025a02ec0ab013a017404bc21f123d017656880bf00ba18fc1b8808901562a3c56a831b0e5a2a8c04ac1ed00060f2c6a6405d86e202fc044805d012a0dc405f805d026e00ac055809d043e28ac8ff81b90d02153c42e8875058d017610f805d012d04de1b880bf043e01743258137012f490c04b4137817e192c055809d043e28ac09b82a9037104de05f83710c96022404acad5012a2b1a05fc0bf01562a3a05fc09d043e28ac8788ad2815702ac05f83710aae3db4568850d159502fe055821f145602745698631159502ae41f8ad301560b74192827b06fa027410f8a2b1a36146c0768ad11132148c6db86d507a20dc456a9017070a254c0cb87951ce102ae10f8a2b013a02ac0768d1b107e2b4a055c0bf06e24c3c36a86e10aa61304273930f0aea24fc09f8137228e35c42f89255211e) (q (ReplayFast.packedGroup 6 0x167a0a0c0170c82055c0a7829d0676088454f8a3b161a05040da4221853a0cec0a78017096a055c320831706e201fc1bf8021092a04cc1aa83a705aa1e5c1ab86a1211e04546f482bd1bd904ce1bf8017096a00841b88495079a04cc1b9822082670bfc1988357026603b448c84c109ae423c02b4357954e09f453a433b87521a5c454431786fe28b4571840915222cb465280b715490a761b88017096a0084001814f05ba060414e829304922a944d48ade85270aa45854249892a0886154815f950a09f457540e5802e055c25a8021029e0dc42f7815f00fe092407282dd07ca0c3463d81330f5603b415481970f3e0f04149809881cb005c25a815f02ae04dc18b824906e201fc0a785ef074a15cc010833b07ca04543968b2d18f6123c09983c114421eac3d686f7123208843f187ed102e288c1ab80e487cb1aac513433b82ae12d41b8807f182e0f9413bc371001e0ca42bf858104ee1c3429884c1067509261b88017096a057c0ab814f0bde28b41248137165a065c5528ad9055215d4260827715bd092600b84b50492101c0ab83710d0a0f9615483c08493005c25a815714c60dc40af814f0bde00845be87ab0f5e1f4c1f28a9105ba2a94154824915be1a1453d43e58fc61e7c5318157145a03c4878885f0d9206320afc017096a055c0af418d95c228e40538a6e829f25140a7417d86120c8455385dd15d5053e0a78371003e102a0a7c14f184a407c207414f8822103400b8f590ff6053c811876514ea21ec543414f9eb21fec208840d002e12d40a790230eca24120a7c0cd0f5a1fb42088017081a055c2bb84950b3e0f9432c86f718ca007c3b282b502fa2ac408a818d029d05f67ac817c8823005c206815706e2007c1548ac0881b10340ac440fa04629d2206c0170d2e405a205c2a915d5102656b8a9114f616cc570440795ae033453d4201822a080214ec37f03ba0f141d4829d1159100693c8652879f15bc3484179879e05e2104c5c104110fc6236804d09b60fe20dbc1b700b247d443343ef8552046a18ac31504da017479843ed87da38741368f2c87db017411b8e2287d32b0454282530391015602a808087c7163c26d83e18b220f6e1e180131fa10f5e1ee81b8858b0b141eb82a5052e384a162cf131c220b1478e43d79c1e087c78a43d38aea43e438081ee879f13d429d43c38b260fc422f4395872a3ccc1438e20872b076402e8e2c851f1c341474389864e1b848f043858a9e48721bbc2cf04da0dda071c1dd075a1fd407141ab84ca0ea40ee837f202a16140d58e5f041e0a7492c438188da136a1bbce27044a3ce21b9c37f22fd0dc625b801686c70eb40ee8d4686c315d4908435b825238d21abd0f90407080c34d823e869f1d0c7ae80ad262d006600c8b47060a2cf21a4c0c303ba26da18ac3151c410cf68ad87350b290c5611b8e26860738bc15e8e20859f38bc12f8e26859b224c0e640538aa6130492a80530a7509ae2ba8f668087010c1fb8591227509a602881ee842f051400641b184e21fea0bec7fb0f7d050e0348c9e819712dc41e40c582fa2a1a010c01704d200840628143019628fc53e8a89202e196434f8117059e29ea0a1c021002e09ac134814302ae022480b8a5503621a7c4388a6f15da28e40618ae10562029c729821703ef007c5844143818a00841348aef14ae2c34007863f0d461a9458580d7013e2b8c10b82b11cf1032e35181f7018a008400b826b04d2091c1668a7114ae050c57184b501ae027c065808b011e1f7c1e586b68197022c58e8a5701961f7c05541d782ae005a0a1c1d7002e0ac422b830302850b3e1588314859b005c80b865903ee09ac12382cd0faa28f2166c021011609a406b81f700fe03346ec41f7818a005c5778699202d031600b826b04d2091c08b80c514ca29f40eb815703ed03162b98117004209ac12380c5019a198c16782cd14c50b3e33180cd074a0ac492040c5818a045c135826914f629642a68379059e2d7218ac08b00fe1a6471542cf8042045c1348a7b0562035c00b82cf09161a9449f8a7f198600dc73a42cf8d4a1a8c1348a3f018a1d4c08b802104d63c04045807f1c462c747e88479059d031613481170042031451f8a7d14f62a1c158800f0d461a9454282171e7d03162b983a5022e00841358269048e03145768ae114de184418a40c584d2035c08b8021001e1a6435186a5018a292c575808b042e01fc71740c5819a198c73f8e7b052e087c73b80c51bad0c5633182b10e210c0e2a683150f9e0c0a08bc117002d008600b85750041050e0ab8a3a8043005c25b891104d2005c06b83cb02ae0cdc0f5826b048e050c19e8021053f29b42868a66804309a4135817d002e091c0eb81f70692405c010829e8693091c445417d94fe288c5428a7b02fa29620a1c01f0c2a36243a0829f0d7a1bdc1a4834f144629ec543814314b10d3e2e281d7004207de51781f715ad0d265338ae5004229fa19ec0c316122b845378a3914aa18440538d78866f176c00b42d78ae61b1215cccd314410a7e5718a7114762a2439d8b0c8303005c0ae832b04d62ccc1a9818106aa0dfc0ab82d10116190c14f82b90dc247c416b820e85730a7c32192190e861a8498e808b0c860b5c107829f23e2135439e429f85721b3c14f42d788ba041c08f429f89aa345c14f42d19726) (ReplayFast.packedGroup 6 0xb5c54340c9803e032407c813b09960424095801f0582005c04a854f0e96155c007802b0706170435e86cb021a0ea412080c3039e0d2c08c8c1f02920a0a08cc4eb18250436007810101ae395c27584b314e503de2658cc3006e3a72064c0950a9e032407b40f9803e005c07c800f0056188c2e086510482036207cc01f01ee007c04a854f0193032427540f7953a0b5c54f40c98d8e098c5864095812a15c456b4095812a2b8c00f809515c603248118aa48193005c0648ab7012a2b8c0eb8a2d01122b8456f8cd315b2408424f87aa812b025454880f715be076c57080f9154a032455b80170ae6075c51683650d8a2b6207bc0f715c203e44d48aa481f3025454880c9156e075c1e88a2c81ef025454880c9156e075c5168017107e2b644d48aa505ba008417d879f0fba298c12081ff149103261d98095152203dc57081db021a03e40648a2d06da005c98187fb0ffa09c43cf81fc81ef03e40648a2d01ee0a8c55240f781ee2b7c07c80c9145a0db41cb8095152205541de82470272437c08c821914f504e60648a2d06da0e5c07c80f715be02545488155077a091c193928504520efa07cc01715c603e42ee8adf012a2a441d781df15c203de524831f01ed03e657180c9145a02545488aa5038a072400f8adf061603dc57081df076229ec0c58ad681ef0324516836d26061ff41cb80171efe127c56c40c9802e032456f80f715c617740ea8aa481ef025454880c915be076c570836f05162a9413d832701ee3d646298b7d075a101a07bc0951522032456f81db15c21fec3df831d1491032604a8a91026a0c8407b8ae313522a940ab8ae10e9603243fd930306d6298c32087f5039219ec53d40c9812a2a4419080f715c6055c570874b13522a9413d8573070e04d47ac8f5320de2df494592b90222032437b8659032a06c409c870709420794153829501f205b462d41b181ee2b8c7ac840716f9055e1cb80171efe1efc0d88ad881ef0254548801706420e1c2ac8135072e1d342bb81d5154a09ec1d786e315c23dfc56c84c102f1025604a8ab70442005c07b8a2d02ae2b640d68ae303aa2a941d7889515c2213410341578a1a088207bc82f012b088400b8157145a064c119831b154a2b8407b809504421c7c2b240f7802e08840ab8a2d04662b84320800d14c624fc52480f715b108ce882822184922a9413c823315c2005c110802b0d7a2b7c9218ad903ae0c1485a8a2c849308cc5708adf0442490c56c801701122b8c0ab8a2d21d21e740b1822684432b7c1198ae1001e072455b83690442092457185730f71092600f8ade84672b7c119801f15c508ce1ba801704662adc5b481a115b108ce00b8157145a0d948c98ad884432adc086831303b62a420eac1d515c20e4c1d982c1002e007c56f82b51efe2b6408a8291040e1af43fc8a9083ab005c44a83b114f61d940e48253080e1e120e2c82f002e1fdc53d88d10dee2b5c80f87ad022a1fb41da8a488383295c0b0868c8347292401b8a4c8297039452f8a6d002e052c94881c114ce0c840d18a71073206c41dd41a3a046297483087fb1eb2068a0e0c50d14d9052e072814b02b106b60d8919c8297005c2ab874b01ca297c2ba8135071e1f6c2e0829f098220fc368810f0a76296c31b834b138a06845384133907a005a072c01702ae005c0998a6f011229c41c18a6d01ca26a452e81ad079a00840a58a5b03820c6c119414b8706005c07283cd00420724123808914e226a452e83a50ae60bd40a58a630d2229920e0ca2114ce03cc52d810906363a620d6c017026629bc5108a6d011229c44d48a5d064a28f452d80f1035a032c0068197127e299a0d6c0170796000c192802b039207b42fd810925d23fd475141338266299c536801702ae0ae2099c017026629c40ab90231442297424f87ab034740842b88a648267005c0ab8365144103961d38a5d075626a453840cd91aa11d2049caa7019a29d2006c093002e003425a81d7018603940108371092a04cc04592a7034601fc6e28c171b820aa40cb81c1035a371c13b8dc3088a0b941718464834728f450f8a491496153c42e8457244904ce00b800d096a075c0a78371026601fc0a041338126005c00684b503ae030c0728021029e0dc404592a7028237146e081c1035a07146e38dc31b923ee485b833d0a01024e00b800d096a075c06180e50d2e00840a78371092a0b7404986850116050403f81330552065c0648af5047e13041e94141948628f450f8a492116295a099cdbb10e60aa46df8115155d024e06180d70266024c71b8131025e0d6c6dd91311c65024e04f840706ae31ec3d5879f0c5609f4049413381ae0cac04581bb00fe0fbc6dd400d802e055c00b8141044212d43bc895b05aa050400b84b50ef2053c110864106e212540dd807f03460a7400681d5074e04cc54f8a3b013e03c46e541a386e2005c25a8495029e06ec03f814112b61de4110802105ba06040d182930492101c53d88cd15490b561bf802106e2077491a83190f2e1a6c0274221896a0dc40ab885082830dc4045814081cb0dc404580a101ca05061108017096a053c24a8141037508861bf8ca50d2e06aa0eac22115de2a7c51d8b0d03aa2aca14ec409145908862b98357044209f45178a9305da2bb2110ca23150e0bb453941bb9492292c52b8a3f0376))))) (q (q (q (ReplayFast.packedGroup 6 0x100c00b808f0022192c3a585590aea101431a801b023a04e2047c01103ae01c419785df0c96190404780d30c2e05b2069c08f065e177c32085e702d9023e23f878d20ad01c60088071002e09342f885e703ae11ba038c017049a166c32592dd08fe15647e1864100e2013c460847a80e3005c126859b0022075c196808b0c1e0552008c01703ba0eb4008864b00e24b74126847f011e00f472f82450bc617b4027408f802e01c4008824d0c964b7423f871d075a0e2c0ee817511664c4c105823d1f9e0d8c2f1804e80e3005c008871d075a04d40ee86610716023c0699313016a01c4105894c81a7005c1d6813503ba0044330808f05d619041c5855901a645bc2f388170601034e04780110c9604d40ee83ad07160484069878d122e190441d8017024612e493a84030309048e055905920ad034e00b838b0ab204d4180408f8022075c19a838b026a07741d6812105f220ea008c0170022075c04783d9066a0e2c98980af0ab20b7c74c89090177048c75e408f802e0e2c00893130e2e1774047404f889e013a047c3ad03ba07ec10589791f8a08f2008c13503ba0eb41c581210022023c07f925301a605741d6870d0a021ce42f380ba82bb005c17382d906ce14cc1b0873901c716e42cc40d3801213bc0b8873c8177077446d8187073d023e1d6838b026a023c0ae8011011e04d40ee83ad071604840b180bb11b6055a05dc0170e161cf43a084dd0bce0d8205bc03b238d023e0ee838b075a04d4047836705b2038c16d8465002d023e00b808f017600441d681d70716156409a853306be034c27290e7016e082402940d386be41e438682fc811f02ec41c801101760eb40ee808f0ea2034c2e1825481a704d41c581210ea2034c130873881a72304056408f802e04d40ee83ad07160d9c16d808e8177004409a81dd075a0e2c09088db0e1602ec071907906be225a05dc01703ba0eb405d80d30a6e05da069c017026a0e2c09088db0e160d9c047c2d908c9004600b813503ba0eb41c581210582075c0f480110016002407f804b007e01340b1816f0c92034c12291710b62023c258831482df195c19a897907b245bc660816f1de23b6c78b8e171e4617540cd415d81c641e41af82f28023075c19a815d026a0e2c05d801100a608d400b86430ab204d42ba824f0c5224f417c89230ce9014e0ee925a8023005c19a83ad03ba091402990790022116c1358177861e0192029c3ad05e60d7c13f80e3002e15d4029415d83ae0cd409a81dd075a0e2c090816302ba0bcc1af815701c505b625c82c482c7233c2e7415da0f2055e00b8559026a15d4127930c82ab46044b84151801245720a4c4c903dd05060a581f5012904e61c6927510761abc45d412b8606089402e8f3482070a1c12181d91c3503c60788d85044a300a078c2870436301a064c39d022a05442b88ae48133031c0648099004603c407bc50d15f103c600b87f701ae005c3fb80f701e204545548aa7034e29d207bc13b1232239c32b81091cb203dc0c9809281ef143454a40f1802e234437b87f700421e3c17f850d15522b9453f8a4d0eda407a064c0c7002e008c04a8b0b155e15dc80b87f70cb22a145758457019207ac15882008193008c57586e515e9031e06380370392008c0068573002e032455786c5127e2bd2064c0171352334c49f8aa8818f00dc0e48021002e008c09d82dd001a24fc1a6403782320252011c023248603240e480950a9e005c01b80c7023203dc54e80f120561e747ac880481ef0ca41be86e104f60b74335810319b20ada063c0370652005c2ee8023248602542a78b0d06f647841c486bd0f062a7a01bc023248603240e48037012a2ac408c801f1565008e06481c9006e005c04a8023018e2aa454587ef1562022455980f70482297435c8a4281ef005c41e849506ad031e19480230192072409d8095123203dc92280c681ef005c04a80c90392008c194813b1232031c12385dd0e1a089c3a08111004604ec48c80950a9e03dc57c8a95130641ba07bc5f9002e20f424a802b0d96008c09d8919021203240e48095025603dc4608aef0c6a04de1508a70825704ec00b906f0f561ebc3cf88650b2e43a434781370cba090453940c7802e17742a7812b018e0e9401885750e1a2a7439e8741205616ec379879d02c6063a095caf915ee04661d280308047032408c83a703b61c3414786d3004601dc7fc83d50ca504660ed803701f32aa43018ab0819300dc00b80210132032408682dd0231032604c8037019203e408cc197155103e604c815d001e124c19491e08193026400780370c2a0324194815d09261d0a064caa91516464c55840998132005a01bc017019200dc04cc00d127d00de00f80370192003c09d8af915ee0e7408a8c7b0ae64c2c3d589190f3e060404c40c9802e032492185530392007c04a80f906561b843a19317127e11041a740f9802e154c2a7813b073a045407c8031153e13ac32786bd0dee3d740bb846481f32c341d18a9c8193072401b801f012a153c57c839d00622bdc63d81db0f5645cc54a40c7953e1fbc5864037803e04ec04a80c903b603cc01b818107aa072407c850715de0e6c018822314a900de1608141061a045419584cb012a04647008037018d04660ed8017021a194a063ce97018e3ae2086c021065624e416840f99512) (ReplayFast.packedGroup 6 0x4ada00bc01f002e12640ce4017822e0dc400d81e10a7a00f400b8095031a003c0b4813d015203cc55d8af705462be209ecc49156102a61b881e10a7a06340078117007a025400d801702d204f43ce8199161a2bdc57687490ade115c41b84cd015106661b881e10a7a06340078117007a025400d801702d204f43cf87fd0f3a1d1c67586bd1b12214c0cc8ac515762ae42b78457106e133c054419985fe0dec0c6819907260edc26a92e282d328a451d8a39144e0e641b78309128e0eea00bc00f002e008c48c8a251472289c518837502d106361b881ff031a003c1b881590c86008c00b8a3b1472289c5128c7b0f5621e400d884b1461063608b800f06e202540c6815900360f942a683110046005c5128a31123205a2100c2c9106a0b2a0cec3711fe607820cdc19b033a3cc20cdc237033507d60fa81a1040204641028a2f041200ac35e80230c82052c15f879d0f423d643f2906f237a008c575802105ba292c2878a928413031c5764205840228bc04a85730232125455c820515d6003c576858b11121eac945906f0dee04440124205812a28bc55c871f0a9e0e945b68207040a2a4a103c3a515722bb4575836f06423dfc9818ae502e705cc3fd41198232026c24a81e0840b0e6419087b50a9e2b9446586e701da03aa0fec08902b105f60fe8094823302540fe8495040207245768a2f02fa04640c58aef004602d45758cd302ae2b92100c49503ff00f40f0417d8a9a0dbc59b8397110602f440186870f7e2d740be8aee83fb126c0e441fb9d860a5c76241f583422bba0d3c1a71d8107be74d8ddf04723a7a0f6c2f107ad07ae01183ea838b0714585400186fe09940ee820f00020ea45ad83c483c30bc404741df81e629320eaca4506460c7456041c5946e031c58440ad87e202b20c7c4630129018e178818f08b216e4031415d85e207140b1800b00123f44256859107e613640ae41c587c640320b3ceab1d823ac46f78cc902ce3b220e0c1c1050e09b479b41c19c4e090c71641b1a0fe469a0d6d00306ed069e75f822d1d85054653b8a8714fe0e5c3db40f19fe6023a02bc05702a21ef202bc0db00ca130417880bb01e214ec1f083f70b1e002402b40dba0060fcc14683f50b22036c04841a185620252042c2f101760212081c08b02060fb20cfc3dd0b7225d20cec2bd1e71066e12f8f34832b23d458640578176015c078800b116d062e04a81c909362ae206ac2f101a9061e2e08fa8821b13040bd40a58b72029206ac0bb01a9005e0868016830b06b400b417d82fa005a0c1c3d3002d060698f80168197032c00b417f83de005a02bc057002d05ee827801682ef09ac00b417586c2005a03cc079002d01d603a801682e709c400b41718342005a0b7c7e7002d05b693a801682cb1e9400b405180a2005a0b1c57b002d039e073801682bb0f2400b4025804a005a0abcb8d002d05560f680168293078400b40df81be005a09cc241002d048e371801682431bb400b411f83d6005a08ec5d7002d044e43880168217177400b4105902e005a07fd317002d03ae9878016805700ac00b40e3a626005a070c105002d022604480168177154c00b40b58aee005a059c4b5002d028e2588016811f160c00b40778b02005a029c57f002d00f62ac8016804f155400b401b927e005a00cc5e702e5005642b80168023005c00881d70716156400a931305be40f400d819d00ee0cb400c401b802e02d44c284c907a5005600b8011002a002403d8077049e07ba00ac017002a00440eb838b0ab204d477680b500a6099c118822f007a006c08580b302ea055a00dc017026a0e2c0eb8011002a156477680b500a608bc2ba801b007a077401380ff00960134047822b0cc214cc3a783d309fe13ec92982e301c61cfa047c01703ba15d400d9027200a08c4133824704220d7c47d828105d208140cf90f51076236c929873f068217e40bf843b02ca028c04781c9012a070424d831d1571023e051844b03920254231849b1d72044c737403d866a00f417480d280a70e2c0ee805301fe19da01ec33503ba0d9c1ec8d4e80373f0486380d2802b004400a90b30992038400d880d007a0b94069403d802e15d427f401b802e15d42f985f50a090066873811e8023005c00881d7007a0cbc2ef80190036033c0698e191f76492c847889b1e3615d449f826d0f4a12dc0ab403d8032023c0678017002203ac84790790aea3eec494808f0032006c2ac8583007a02ec0ab40eb811e0064069c8bd0262322a01ec017096e24744398e5f023e00f406940bb8e121bfc46d408f8022075c196407180de33cc6f7406f825a049c747403d802e15fc48e8873104a093c27f4019802e004464385590aea006401f824f09fa1e4c2c14019802e0044643801b03ae0e2c0ee93130e2e00f412387d900de07bc4bb8391065a0064035c0bb1d31006600c817b063a0c4c05e8b44807b005c1c593130ab2401c38b85750022321c00d81d703ba04d411f823b20160d4c1ac83b101d614ec037806b098e14047c5832d0116005c1348447096e3e3c2d5401b802201c400d8017007a321c041806f0a5a07ba00dc01700360044038864b07161bb404740d3802e15d40a4811f24aa042a047c0170c8215d40478cbd0a5a13ea047c0170aea1d2c2ac8135009e11fc40b931f0306004c7b1401b811e)) (q (ReplayFast.packedGroup 6 0x3b1401e80291d86110c75f85af0e5613440098e8f00720802009c02f1d8a1cac0148ec3007a002c6f784431d7e134435e8041087a42cc81e8eb1002620741558ebd0e8606f45af4013805e3b1439580291d86002c6f78041207a3ac401e84431d7e21bc72d805f1d6e020c00986bd087a3b042e9800d0176139486d8e47006a0ce40de8ebd08e60aac05f910b002209ca005c07d00e200bc76280291d8601f40058ec100b6013c01e82611d92010c755802d039602044364043805e3b140148ec300fa002c02785cb026224c475e403d805e3b1415e825f044a3afc76080431bdd00be0148ec3001a00bc22384b8805f37bc0148ec3001a331c66584b9087600bc12380d3026211cc13a82730a02077439a813c805f00a4761800d097200f47638eb71bde110475f802f00e2034c8ed8eab00a6070c0e481b702c23ac495b92c501be1dba01ecdef1d6e00a476180d300e2476c75581c3007a04c421d917902cd00f60148ec308823afc017800d117e406c7648e5b102a202402a4029808a04640148ebf007a016421b8ec1008a1f246f7800f0906121403880d302623b1c72d826123b6406c0b34059892a00f40308ec10122253c02c800f090a21bc72d406180b200f40148ebf08721254038804d05e2023c08f847c80b3011408c403d807a01140148ebf198e332c3e4815d1bde0944760404580523afc03a804500b23b0412888331bdd0166022807500523afc24a804b8f7a002400d83f8808b01d401ec0291d7e3b1410f824b1bde45647604029807a00a41ef8495054a069c87e8dee807b01d401e8029008a1254028843f02fd0116045803c80533b1402c80451d6e063c723804b0d021a0c10580291d8d016603080590095018624a81fb07be038a02ccec50d123adc3418ec70d0212540fd820b00ea00a2025c04b1d8a401c72d806110b23b02025c49503f63b146f7803d005e1184817915105a5011676281d9007a12540228e4707be216422440458d12079a01ecdef092a07840c78e47054a00f405d813f03d2082c1068eb71d56070c05b84d3020e3a3a014c4010185002e6f7812d1d1e37bc11280451d9617c421a8ebf00b2391c0148cc71996034c02980770016012c0378eb10baa0ce476486af069613da037c0451f4a3b2a02cc06f1bde08940518435008a3b2c278805900ee0514272810680df37bc761821f028a0bc404781650176041a02cc0d3055e085a025ccc70396074c0df81d11d563af47588eb700f606a2022c43d086a10ec762872500e237bc663804500b2072c0e981bf03a23aac75e8eb11d6e012c0d4405988763b14029843d086a3afc03885d10dee37bc01783391d9223ac27f80d300160abc12740459d8a3afc2d7802f00f63ac40df8058801702b421d8ec5086a3afc2d7843d1bde00bc05180d300de00346638ccb001601140258e471d56072c96c84f70a763b2c2e887250672325c7648855055e13747eb81091dea21240eb91991d6d02b605683ff1d7e0af487e8ec4815b331c6658def00ba089475f8ec5015a01c207cc0f9144d04f60ac838b066504760888d0a823714345854075814601d2081c01102b1038e071816e81f713240c140e78146022a071c52b02c9036e12b814a81670df419583a704f61c34369828f035e161a053c1c72189008e09d80c3001a125401180950296153c42e80a70f46208423484550ca602ec3a58c4d00a63f92055c24f02fd01662ea8059192e020686e80808063025452a8a1f0062295a049c4350029003e007871f012602ec2b54093801a078203ac02703c1003e575800f0276012600b800d0036007c08b80db03ea012403a808b00ad01d600687bd21fa47540d84049802e0034081400f801a07fc0ac81d7145d003600680490156003c1b8807502560dc47dc86a7040501d61b88314809302cc1b8809302c6012405983710126058c0ac81350156038c08e828906a205740d684c101d601d4082908f02ea0b82049c05302b200f409a83710166003c0a3914d201a163c6d484c101f6024c29d837100c9024e2c8853707860f6c876801303c6495407382ef06cd003e0598095001a053c0b98093001e29c40da82151511003e0598095001a053c0b98093074205a41b8849502a2003c0ca813d012a227408d400f81660254006814f02e6024c0a88371001e0fba0a8c0b3012a00340a78173092a05445be800f1eb2057c0a587fb05ed05ce0c38ac48127024c320814f016612540a881b5161a2a247ac87fb03e206ea0a8cb7d1eb21fec3d58879029e02cc04a8495032a221c3df854d0dee0bfc1908c6702be1af439e409382d219040a7800d074202cc04a8371092a027c3088573030e0dbc1a38093023609f410381510f1605c42594151832e2b9208dc5730c220dbc1a3809302a2046c0b9819714fd05ce3c5817114e50546190815102e60eea0c3c49514ee09f455c413d827a29620b4c00d02b104f613e8a6481570dc404540578156015c0484113a3aa0c52062c109019d02a61b880b5011e3fcc05a811f128a005c1b88021256e022404b81d70d2a061c06b813d13d6044c05485c30c7a09bc05580c321e603145b78169078238ca062c61101322294062416981862dbc1e08af509a638e209ec1d7016a047c48c80b5023e075c0848017012e02240c3834281530dc40f08ff30ac2) (q (ReplayFast.packedGroup 6 0x2b9200ac00f005a00842868af900260c840e48095002a001c5184015801e00b4010850d15f20054554874b0642072409a867b14fe1fd40084029801e00b401080150026072438f83b3012a091c12c814b000600a43a5850d1552009c57c87f507322a540088801146100a600781c904b600b40108321076600a4526800b1efd00b6010801306420254016802906de249c59b402f8fea004450f402d801e008400a801303921c7c04a850d15520384091814b071e0cfc5184009801200a2010c2f1002a004c260802d007213ec38d8715156600841d98b13005d00e600784030bce021401d402d87662c4c016402f801e004c06a402d801e004c06a83b300570bc43a584c101762c4c0ac853b071e18942924021801e004c00a8321012a07240038185144e21ac545401587660084015801505820c84178800f005a0e34260809b0e3e20fc0b6864702b20cbc00886d1021e0404793402d85e20e34260809b02d615742ce810f13890056178800f002600ac26080210e96026c88a81350a76189400a86508057003c28683930642072438f802b02960ee43fd8f59019100ae0078021071a14340098095039226a457c812114fe141c57240298a1a2bda010c013012a027400ec01d1e921fec7ac8020803b003c00e4025944a00445394021984a2bb200ec1c904b6295200cc00f05e215cc3a48013012a072400c8aa70222115c843923909fd004e03a8012803700445444019801e07243328aa6802f003c052401581764bd2006c64b0271002e1d28397158900265958b36800b006c0eb8009065600340848329000a03ec2e48070800b0bc400483c70796006c00c83a9001a007c0098165002e0cac1948005240e00742808015005e423c86a8535047e3f347c788c10015007600483cb003600641d481d706560034084801f0026005c194801d10e601c2002c2f100120f1c1e5801b00320ea40eb832b001a042400f801302ca005c1948405080601c4439845d1f7a08fc0028fcd0ce9006e00c83a9003e0024009801706520f2c643806902860acc0f2801d047e0874280401985e2004c0b281d703d6035c0048013002e007c0eb832b001a036408481011232395a006c2f10012004c0ab800d213e0604399843501fd003617884c102ae02ec004832b0026075c03c88c5021a1ccc049400985e2075c00d80090032423c006816520ca0bc40b28157017601940a680cf07022584377400d85e200240ab800d003212e403c810d0886033a005c3fb009d0026004801b0016321c067400b80160026004807903ae00fa004c1d7004241fc00d8fbb0011008600d800920ca033a00dc70d0e8216e40eb800f003602cc045861b0bce0414062401b8e1a1d0400d8079004201440ba90fd019d00863868741003601e422380ce8037003c28080250876067a00cc00b03ae034c69982f102ae022c859844707ce435a007c1170072075c00d803d0042003c16e81091232006432b83428033006c01480390042003c16e803d07521d2c04d802b070618e437880030d661ac41788178801f0104014803903ae006c01e800f008620a401c802b0052075c00d803d0042003c0068331059a00b4157866d0b6e1aa400c808b198606842f4877b03de077c50f404381f215c481087ab0f3e21e40a04041808600a401c803d0081010e01480390752075c01080c312b6077423a80cd03563dbc835823a808311d406680010661006e006801a807f34cc069403d802e004a014c02900730bc400680f0805300e405a8337001e00e405481a1011602240eb80d7001a006c8118cc30052184404c83ea807300e40eb800d0036003c08b803d0f6600fc58681b501a22be201fcb7d018e1ec4543888f18ad00f604f8611018e0faa01cc1d70092003400d80d7001e190431f80cb1986022c0d080e5012a115c01483eb0a9e19fc42e40299ba639d403f81a2804f29fc1298aba802700e40098027033618040044027802600e41bb4013811600e4014803b05e2009c0478065001204ac279846d002614ea01dc4b900ad00a600680288073022c014800d007207b423b40398116044c004403588ae1f1a017cd9501d20052016c2ad0399002e005812900d500260458009005307041ca804b00523cfc1438e2e8053089410d8e2c8027305c1128da080130024095800b00e201340938963059d002600483fd062a01c4026818107f100260058029002600247e9401380260c542f388128027003430f8013001500a60938e26802745741fc846d00ca0bc40dc81770172049460b400b9996331c0148ec3001a002c05180131d8a00b476085e71fa6187c87e80091bde0bc40318f6700ba0fe475f402d80523b0c00580a3005a09b46f7402d80523b0c073800a802700a4761800b01460af412f82251d7e3b041ff8dee801700a4761802f1d8a00f40058def08863afc2d780131d5600ec0168ec90e561344100402d80523b0c01e800b1bde110c75f80131d5600ec0178ec50b5e00b474784d30402002c6f7802f1d8a00a4761803d08863afc0978ebd09c2201c81c843d1d82174c39282c71d96019c8998eb0805b004c755803d00523b0c0058def087a3b042218ebf005e3b1401f903d1d6206cc016872f1d7a0abc055402d92ae0a140554013801637bc0098ec9011a3af409791f11d1d004e0058def005e) (ReplayFast.packedGroup 5 0x29da00ac00f000e130400980951582002c561854d03922ae40c58a5f0efe0de4326887d10fe1f944108865128620ac2d380a107be2cfc07f817b151a0f6435e80ed053649c40198aa10c4201b2005c007032100260038005003e2b12003c3b3002a001c0c4800f000e00540ed800b03922a540108af9073203043fd8f530161001e007800900322c2c0e483b3003628dc009809503aa001a00dc01900122c2c0058af5002a00a44358a9a8033003c004800b15ea00541d9883f153600641c7812102462a141f48153155d0066004802f15d5002e007801500120ecc0e4802100162bac577857303b62a4c1b4848d14fa040c00781c900122bac00a81db1526004c04a8a65067e129c51787fd0f961f8c0f98a4a8017003c01080130232002404a81c9222a006c00c800f05e200840098119222a006c2b88015026a025422b83b30016151c3a5809b0392076c3ed86bd0d96073c1a5853b097e00945388a9f04b203d40238213068a1472012c749246e421a00dc00f0026005409d83b30016002404a81c9004a2c2c28381db0035009600780150012004c04a81c9210e224440182c30182294c0ed827d004900b60078013012a072409b8a3a804300840168030805f0054004802e806307f400a402f803a009c1c68120805b0054004838f0242007c013c00f002602540e4850715090086004801f15d500760078013012a072451b82a102950066585928f029500561d9882f0032003c00a801d06de07240098095166e220c401802100120b0c529800f0392004c04a8b371106200c2a683b30c0e3a14013810b00160304983802514b5009e0098095166e220c401836f18d2209c5454021801e00241d981c915ea28c41cb8ee9018231a40138a9501fa2aa200ec01500122c2457b801d1562042c586802114721e2c54e802986d205c2010c00f00122c2400e8ab102162c341cc8013012a072409d8031063a001a00ac00f0392004c04a80151aaa1e9c4418b370f3e1ff41618a54802b005400cc00f0392004c04a8a3904ba287a00ac021002a00a400781c90026025459b88771ea6421c441880306de151c3b9828b1dd21dc43df82470dee0bfc00c822914f900a60078015039204d40048013012a2c245768195251e1994537811500220d74558402180520e5c0104029801207da010c00f0e9a04d400483b3002602540e4836f166e220c4018021021603741de82c3029600bc1f440218026025459b888310060dbc94d83ba802b003c0e48b0d002a008412d8a568043004c05e8094802b0ecc00540098026025401080290012003c01680210026072438f80950a1a2be400a814b251e)))) (q (q (ReplayFast.packedGroup 4 0x44001800b202619640eb80890026072408c8aed145e0aec2fd8a4a80230024575800385e2003c00581d7202602241d580090026000c1be8011004e005400e401185e2003c005800306fa075c80980890756002400980950392141c0088a39150e0a84072801584ca071c293801880230bc40078013039215c40be800b202619640eb8011143e17ec34588611eb24084306401185e2003c005800306fa004c04a845702fa404c32c80970bd6022400481c906f60e1414c806d01ca028412380a68007003c008800b0112004c0048003242e0052001c00f0016025c37b81d70e9a002454d8027003a15c4247837f04ca052423a800305b62aba00ac09703ae022407580ed002a28e454e81930ad1005637b8503144a15c42478719144d004600581d7011200241a6801505e2003c00590130022025c2f583c52189004600581d70756004c1e583250022005400080198ef20d2200ac00f0016075c0098009012a0724072801d05421434518401185e2003c005898b2025002e0048007158a003c0098095000e002c5618ab908ae062c0088a290b12140c1ef800701da04340798aba8023001c2be800f00260254003800b158615340e48ab9098215c400a878d002202840578943034a206c9508aa08023003c0038013012a072459f80110a0e) (ReplayFast.packedGroup 3 0x4c08c8001000a1d740e4800d03f206ec06c8d0b1e8e044400b4009801e072400280010026000c51c83a5012a28bc03983cf001a036c50f4003801e004c0008095039200dc2a68003060e2d7432d8a2e8007003c0e48001000a004c3ae8753038a00dc4d48a2705f61e7c43c81410a4e1eca000c00f0022000c0058001161a002457c8155010e295a004c0030012046a008c00300160004586800916162acc0eb8a3b03262a7c41f80f68003000c005800115f2075c00480031616334c51d4001801e00240018b0b03921d4c009800b012a075c51d925710ee3d645778299220a00b40da80a10002056a001c2f1001e)) (q (ReplayFast.packedGroup 2 0x2540e484570cb64a1c08e8889111a1fc43c084bf01de00d2001c00f05e2004c04a81d70012153c001800500021d740e4800b038a26a45588aed032a115c150867301ca1e7429386f4801700140058011001a009c5754011803a2baa005c00f0012004c0028095039204cc00580e500460a842b5400b801e) (q (ReplayFast.packedGroup 1 0x2ae4007800700060724000801300122aec04a865b000a04742a68181158600e40154009802602542a3800700062ae4002c00f05e200042b987490026) (ReplayFast.packedGroup 0 0x3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32908 : (runProg 6 (evenMask 217) (s32908,get4 s32908 0) p32908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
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
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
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
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h44 h64 h72 h76 h79 h80 h84 h103 h107 h108 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s32908 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u118 Z1131 118),Z4671,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1789 u43 43),Z5996,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2650,Z6812,Z2650,Z2650⟩⟩,⟨⟨(R Z164 u8 8),Z3878,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1972,Z6188,Z1972,Z1972⟩,⟨Z2840,(R (R Z7162 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z504,(R Z4159 u103 103),Z504,Z504⟩,⟨Z1414,(R (R Z4897 u8 8) u72 72),Z1414,Z1414⟩,⟨(R (R u107 Z2239 107) u108 108),Z6428,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3029,Z7637,Z3029,Z3029⟩⟩,⟨⟨Z927,Z4458,Z927,Z927⟩,⟨(R u93 Z1529 93),(R Z5484 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2476 80),(R (R Z6598 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1169,(R (R Z4753 u8 8) u72 72),Z1169,Z1169⟩,⟨(R u44 Z1829 44),Z6035,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2680 u84 84),(R (R Z6847 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z247,(R (R Z3991 u8 8) u72 72),Z247,Z247⟩,⟨Z1337,(R (R Z4838 u8 8) u72 72),Z1337,Z1337⟩,⟨Z2038,(R (R Z6231 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u118 Z2878 118),(R (R Z7271 u64 64) u128 128),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4266 u84 84),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1432 12),(R Z5313 u84 84),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2314 109),Z6464,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3054,(R (R Z7711 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z981,Z4542,Z981,Z981⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5608,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2514 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1198,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1198,Z1198⟩,⟨Z1856,Z6086,Z1856,Z1856⟩,⟨(R u118 Z2775 118),Z6906,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4014 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1360,(R (R Z4856 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2110 107) 109),Z6278,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨Z2959,(R (R Z7369 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4332,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1476 29),(R Z5345 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2331 45),Z6512,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7814 u64 64) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z1000,Z4584,Z1000,Z1000⟩,⟨(R (R Z1632 u16 16) u64 64),Z5754,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6717,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3826,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1226 u8 8),(R (R Z4803 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1924,Z6136,Z1924,Z1924⟩,⟨Z2802,Z7089,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4039 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R (R Z4874 u8 8) u72 72),Z1393,Z1393⟩,⟨Z2180,Z6390,Z2180,Z2180⟩,⟨Z2988,(R (R Z7556 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4394,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1496 93),(R Z5401 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),Z6560,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u93 Z1077 93),Z4619,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1723,Z5851,Z1723,Z1723⟩,⟨(R u49 Z2591 49),Z6758,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u118 Z1136 118),Z4706,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R Z1814 u103 103),Z6008,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2654,Z6821,Z2654,Z2654⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3882,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1316,(R (R Z4825 u8 8) u72 72),Z1316,Z1316⟩,⟨Z1993,Z6196,Z1993,Z1993⟩,⟨Z2859,Z7176,Z2859,Z2859⟩⟩,⟨⟨(R Z508 u76 76),Z4175,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u12 Z1419 12),(R (R Z4901 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6440,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u107 Z3033 107),(R (R Z7666 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z932 u84 84),Z4470,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1533 93),Z5541,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2494 49),Z6614,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1173,(R (R Z4757 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u44 Z1833 44),Z6050,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2719 113),Z6857,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z3996 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1345,(R (R Z4842 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2047,Z6244,Z2047,Z2047⟩,⟨(R Z2891 u128 128),Z7318,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R Z4279 u84 84),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨Z1446,(R Z5320 u84 84),Z1446,Z1446⟩,⟨(R u109 Z2318 109),Z6480,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3062 44),(R (R Z7731 u64 64) u128 128),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R Z986 u84 84),Z4553,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1581 93),Z5635,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6694,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1202,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1202,Z1202⟩,⟨(R Z1865 u108 108),Z6094,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u118 Z2779 118),Z6947,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z300,(R (R (R Z4019 u8 8) u72 72) u103 103),Z300,Z300⟩,⟨Z1370,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1370,Z1370⟩,⟨(R u109 (R u107 Z2122 107) 109),(R (R Z6291 u64 64) u128 128),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨Z2970,(R (R Z7396 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u80 Z710 80),Z4358,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1484 93),(R Z5354 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),Z6524,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z1004,(R Z4592 u103 103),Z1004,Z1004⟩,⟨(R u80 Z1646 80),Z5772,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2557 113),Z6725,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3843,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1236,(R (R Z4808 u8 8) u72 72),Z1236,Z1236⟩,⟨(R Z1948 u54 54),Z6156,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2817,Z7112,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4044 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1400,Z1400⟩,⟨(R Z2185 u108 108),(R (R Z6400 u64 64) u128 128),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2992,Z7572,Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4411,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1501 29),Z5421,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2384 45),(R (R Z6567 u64 64) u128 128),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R Z3259 u128 128)⟩,⟨⟨Z1095,(R Z4639 u103 103),Z1095,Z1095⟩,⟨Z1736,Z5956,Z1736,Z1736⟩,⟨(R u113 Z2605 113),Z6769,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1148,Z4722,Z1148,Z1148⟩,⟨Z1821,Z6020,Z1821,Z1821⟩,⟨Z2665,Z6831,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R (R Z4829 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2001,Z6204,Z2001,Z2001⟩,⟨(R (R Z2864 u54 54) u64 64),Z7216,(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨Z512,Z4186,Z512,Z512⟩,⟨Z1424,(R Z5074 u84 84),Z1424,Z1424⟩,⟨(R u44 (R u12 Z2260 12) 44),(R (R Z6448 u64 64) u128 128),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3038,(R (R Z7687 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨Z941,Z4486,Z941,Z941⟩,⟨Z1553,Z5550,Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1180,(R (R Z4761 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1837,Z6058,Z1837,Z1837⟩,⟨(R u118 Z2764 118),(R (R Z6883 u64 64) u128 128),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z282,(R (R Z4002 u8 8) u72 72),Z282,Z282⟩,⟨Z1350,(R (R Z4847 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2067,Z6252,Z2067,Z2067⟩,⟨(R u113 Z2927 113),(R (R Z7331 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4288 u84 84),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5330 u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2322 109),(R (R Z6492 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3080,(R (R Z7740 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z992,(R Z4559 u103 103),Z992,Z992⟩,⟨(R u93 Z1594 93),Z5689,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),Z6704,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3465⟩⟩,⟨⟨⟨Z87,Z3773,Z87,Z87⟩,⟨Z1208,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1208,Z1208⟩,⟨(R Z1869 u108 108),Z6102,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u118 Z2783 118),(R (R Z6991 u64 64) u128 128),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4024 u8 8) u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1383,(R (R Z4865 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u44 Z2150 44),Z6356,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2978,(R (R Z7500 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4370,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5374 u84 84) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2339 45),Z6534,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z1008,Z4602,Z1008,Z1008⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5793 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),Z6737,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z4812 u8 8) u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1954,(R (R Z6168 u64 64) u128 128),Z1954,Z1954⟩,⟨Z2828,Z7122,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z471 12),Z4130,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1406,(R (R Z4884 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u107 Z2229 107),Z6408,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2996,Z7585,Z2996,Z2996⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4422,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1505 29),Z5433,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u15 Z2397 15) 45),Z6578,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,Z3317⟩,⟨⟨Z1116,(R Z4648 u103 103),Z1116,Z1116⟩,⟨Z1755,Z5978,Z1755,Z1755⟩,⟨(R u113 Z2615 113),Z6793,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1158,Z4727,Z1158,Z1158⟩,⟨Z1825,(R (R Z6028 u64 64) u128 128),Z1825,Z1825⟩,⟨(R Z2676 u84 84),(R (R Z6838 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3980 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1331,(R (R Z4834 u8 8) u72 72),Z1331,Z1331⟩,⟨Z2032,Z6220,Z2032,Z2032⟩,⟨(R u118 Z2870 118),(R (R Z7247 u64 64) u128 128),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4257 u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1428,Z5148,Z1428,Z1428⟩,⟨(R u45 Z2297 45),Z6456,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u107 Z3044 107),(R (R Z7696 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z959,Z4506,Z959,Z959⟩,⟨(R u29 Z1557 29),Z5568,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2510 113),Z6662,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,(R (R Z4766 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1848,Z6068,Z1848,Z1848⟩,⟨(R u118 Z2771 118),Z6891,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z292,(R (R Z4009 u8 8) u72 72),Z292,Z292⟩,⟨Z1356,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1356,Z1356⟩,⟨(R (R Z2079 u72 72) u103 103),Z6260,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u113 Z2939 113),Z7343,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4310 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),(R Z5336 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),Z6500,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7786 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z996,Z4575,Z996,Z996⟩,⟨(R Z1628 u64 64),Z5713,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6712 u64 64) u128 128),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1216,(R (R Z4799 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u109 Z1905 109),Z6122,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,Z7050,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4034 u8 8) u72 72),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1389,(R (R Z4869 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2170,Z6366,Z2170,Z2170⟩,⟨Z2984,Z7518,Z2984,Z2984⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4383,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1492 93),(R Z5381 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),Z6548,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨(R u29 Z1056 29),Z4611,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5820 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),(R (R Z4816 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,Z6180,Z1963,Z1963⟩,⟨(R Z2836 u103 103),Z7146,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z491,Z4143,Z491,Z491⟩,⟨Z1410,(R (R Z4888 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u107 Z2235 107),Z6416,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3006,(R (R Z7611 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z904,(R Z4439 u103 103),Z904,Z904⟩,⟨(R u29 Z1509 29),(R Z5465 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6590,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3325⟩,⟨⟨(R Z1120 u54 54),Z4664,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1762,Z5986,Z1762,Z1762⟩,⟨Z2628,(R (R Z6805 u64 64) u128 128),Z2628,Z2628⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1132,Z4698,Z1132,Z1132⟩,⟨(R u107 Z1799 107),Z5998,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2651,Z6814,Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3879,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1304,(R (R Z4822 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1983,Z6190,Z1983,Z1983⟩,⟨Z2846,(R (R Z7169 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z505,Z4162,Z505,Z505⟩,⟨Z1415,(R (R Z4898 u8 8) u72 72),Z1415,Z1415⟩,⟨(R (R u107 Z2240 107) u108 108),Z6434,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3030,(R (R Z7642 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z929,Z4462,Z929,Z929⟩,⟨(R u93 Z1530 93),(R Z5485 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6600 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1170,(R (R Z4754 u8 8) u72 72),Z1170,Z1170⟩,⟨Z1830,Z6036,Z1830,Z1830⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6848,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z255,(R (R Z3992 u8 8) u72 72),Z255,Z255⟩,⟨Z1341,(R (R Z4839 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2041,(R (R Z6232 u64 64) u128 128),Z2041,Z2041⟩,⟨(R u118 Z2879 118),(R (R Z7282 u64 64) u128 128),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4270 u84 84),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u12 Z1433 12),(R Z5316 u84 84),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2315 109),Z6470,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3055 44),Z7720,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z983 u84 84),Z4546,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1568 29),Z5610,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1199,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1199,Z1199⟩,⟨Z1857,Z6088,Z1857,Z1857⟩,⟨(R u118 Z2776 118),(R (R Z6916 u64 64) u128 128),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4015 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1362,(R (R Z4857 u8 8) u72 72),Z1362,Z1362⟩,⟨(R u109 Z2115 109),Z6282,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2962,(R (R Z7376 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R Z696 u13 13),(R Z4338 u103 103),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1477 29),(R Z5349 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),Z6518,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7816 u64 64) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z1001,Z4587,Z1001,Z1001⟩,⟨(R u80 Z1638 80),(R Z5764 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6718,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3827,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1227 u8 8),(R (R Z4804 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z1937,Z6138,Z1937,Z1937⟩,⟨Z2807,Z7095,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4040 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R (R Z4875 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2182,Z6392,Z2182,Z2182⟩,⟨Z2989,(R (R Z7565 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z830,Z4396,Z830,Z830⟩,⟨(R u93 Z1497 93),(R Z5412 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),Z6562,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u93 Z1082 93),(R Z4623 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1733,Z5907,Z1733,Z1733⟩,⟨(R u113 Z2602 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u118 Z1137 118),Z4711,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1818,Z6014,Z1818,Z1818⟩,⟨Z2659,Z6823,Z2659,Z2659⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3883,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1321,(R (R Z4826 u8 8) u72 72),Z1321,Z1321⟩,⟨Z1996,Z6198,Z1996,Z1996⟩,⟨(R (R Z2861 u54 54) u64 64),Z7177,(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨(R Z509 u76 76),Z4179,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1420,(R (R Z4902 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6442,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3034,(R (R Z7677 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R Z933 u84 84),Z4478,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1534 93),Z5542,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2497 49),Z6616,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1175,(R (R Z4758 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1834,Z6052,Z1834,Z1834⟩,⟨(R u113 Z2726 113),Z6859,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z3998 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1347,(R (R Z4844 u8 8) u72 72),Z1347,Z1347⟩,⟨(R Z2053 u8 8),Z6246,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u49 Z2895 49),(R (R Z7319 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4280 u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1452,(R Z5327 u84 84),Z1452,Z1452⟩,⟨(R u109 Z2319 109),Z6484,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u44 Z3066 44),(R (R Z7732 u64 64) u128 128),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z988,Z4555,Z988,Z988⟩,⟨(R u93 Z1583 93),Z5654,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2521 113),Z6696,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1203,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1203,Z1203⟩,⟨(R Z1866 u108 108),Z6096,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u118 Z2780 118),Z6948,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1376,(R (R Z4861 u8 8) u72 72),Z1376,Z1376⟩,⟨Z2136,(R (R Z6292 u64 64) u128 128),Z2136,Z2136⟩,⟨Z2973,(R (R Z7397 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u80 Z712 80),Z4362,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1485 93),(R Z5360 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),Z6528,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z1005,Z4594,Z1005,Z1005⟩,⟨(R u80 Z1649 80),Z5785,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2558 113),Z6731,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1242,(R (R Z4809 u8 8) u72 72),Z1242,Z1242⟩,⟨(R Z1949 u54 54),Z6158,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2818,Z7114,Z2818,Z2818⟩⟩,⟨⟨Z455,(R (R Z4046 u8 8) u72 72),Z455,Z455⟩,⟨Z1402,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1402,Z1402⟩,⟨(R Z2186 u108 108),Z6402,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2993,(R (R Z7577 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4414,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1502 29),(R Z5423 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),(R (R Z6568 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1096,(R Z4640 u103 103),Z1096,Z1096⟩,⟨Z1749,Z5962,Z1749,Z1749⟩,⟨(R u113 Z2612 113),Z6771,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1154,Z4723,Z1154,Z1154⟩,⟨Z1822,Z6022,Z1822,Z1822⟩,⟨Z2668,Z6833,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z221 65),Z3927,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1328,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1328,Z1328⟩,⟨Z2003,Z6210,Z2003,Z2003⟩,⟨(R (R Z2866 u54 54) u64 64),Z7227,(R (R Z2866 u54 54) u64 64),(R (R Z2866 u54 54) u64 64)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4187,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u12 Z1425 12),(R Z5079 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6450,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u107 Z3041 107),Z7689,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z942,Z4487,Z942,Z942⟩,⟨(R u29 Z1554 29),Z5552,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,(R (R Z4763 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u44 Z1838 44),Z6060,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u118 Z2768 118),Z6884,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z283,(R (R Z4003 u8 8) u72 72),Z283,Z283⟩,⟨Z1353,(R (R Z4848 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2068,Z6254,Z2068,Z2068⟩,⟨(R u113 Z2928 113),Z7332,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4294 u84 84),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5331 u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2323 109),Z6494,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3082,(R (R Z7747 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z993,(R Z4560 u103 103),Z993,Z993⟩,⟨Z1606,Z5708,Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R (R Z6706 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3467⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨Z1210,(R (R (R Z4796 u8 8) u72 72) u84 84),Z1210,Z1210⟩,⟨(R Z1870 u108 108),Z6106,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u118 Z2784 118),Z7010,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4030 u8 8) u72 72),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1384,(R (R Z4866 u8 8) u72 72),Z1384,Z1384⟩,⟨(R u44 Z2151 44),Z6358,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2979,Z7501,Z2979,Z2979⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4374,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1489 93),(R Z5375 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),Z6536,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3158⟩,⟨⟨Z1009,Z4604,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5795 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z6740,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4813 u8 8) u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1957,Z6170,Z1957,Z1957⟩,⟨Z2831,(R (R Z7127 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z472 12),Z4134,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1407,(R (R Z4885 u8 8) u72 72),Z1407,Z1407⟩,⟨(R u107 Z2230 107),Z6410,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2997,(R (R Z7587 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4426,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1506 29),(R Z5446 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6580,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3319⟩,⟨⟨(R Z1117 u54 54),Z4656,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1759,Z5980,Z1759,Z1759⟩,⟨(R u113 Z2616 113),Z6794,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3671,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1160,Z4730,Z1160,Z1160⟩,⟨(R u44 Z1826 44),Z6030,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2677 u84 84),Z6839,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1333,(R (R Z4835 u8 8) u72 72),Z1333,Z1333⟩,⟨Z2033,Z6222,Z2033,Z2033⟩,⟨Z2872,Z7249,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z558 107),(R Z4258 u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u12 Z1429 12),Z5150,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2304 45),Z6458,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u107 Z3045 107),(R (R Z7704 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z960,Z4507,Z960,Z960⟩,⟨(R u29 Z1564 29),Z5587,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z6664,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1195,(R (R Z4767 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1850,Z6070,Z1850,Z1850⟩,⟨(R u118 Z2772 118),Z6901,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z293,(R (R Z4011 u8 8) u72 72),Z293,Z293⟩,⟨Z1357,(R (R Z4852 u8 8) u72 72),Z1357,Z1357⟩,⟨(R (R Z2080 u72 72) u103 103),Z6262,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2942,Z7345,Z2942,Z2942⟩⟩,⟨⟨Z671,Z4314,Z671,Z671⟩,⟨(R u29 Z1470 29),(R Z5339 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),Z6502,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3100 u128 128),(R (R Z7793 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z997,Z4579,Z997,Z997⟩,⟨(R (R Z1629 u16 16) u64 64),Z5716,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),Z6713,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1219,(R (R Z4800 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u109 Z1906 109),Z6126,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2795,(R (R Z7067 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4035 u8 8) u72 72),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1390,(R (R Z4871 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2171,Z6368,Z2171,Z2171⟩,⟨Z2985,Z7519,Z2985,Z2985⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4384,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1493 93),(R Z5383 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),Z6554,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u29 Z1057 29),Z4615,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5832 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),Z6748,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),(R (R Z4817 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u118 Z1966 118),Z6182,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2837 u103 103),Z7148,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z492,Z4151,Z492,Z492⟩,⟨Z1411,(R (R Z4894 u8 8) u72 72),Z1411,Z1411⟩,⟨(R (R u107 Z2236 107) u108 108),Z6418,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R Z3023 u43 43),(R (R Z7622 u64 64) u128 128),(R Z3023 u43 43),(R Z3023 u43 43)⟩⟩,⟨⟨Z906,Z4442,Z906,Z906⟩,⟨(R u29 Z1510 29),Z5471,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,Z6592,Z2435,Z2435⟩,Z3326⟩,⟨⟨(R Z1121 u54 54),Z4667,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1763,Z5988,Z1763,Z1763⟩,⟨Z2646,Z6806,Z2646,Z2646⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1133,Z4702,Z1133,Z1133⟩,⟨(R u107 Z1800 107),Z6000,(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨Z2652,(R (R Z6817 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3880,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1307,(R (R Z4823 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1984,Z6192,Z1984,Z1984⟩,⟨Z2847,(R (R Z7171 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R Z506 u76 76),Z4163,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1416 12),(R (R Z4899 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u107 Z2241 107),Z6436,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3031 107),(R (R Z7651 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z930 u84 84),Z4466,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1531 93),Z5491,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z6606,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3679,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1171,(R (R Z4755 u8 8) u72 72),Z1171,Z1171⟩,⟨Z1831,Z6038,Z1831,Z1831⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6850,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z265,(R (R Z3994 u8 8) u72 72),Z265,Z265⟩,⟨Z1342,(R (R Z4840 u8 8) u72 72),Z1342,Z1342⟩,⟨Z2042,Z6238,Z2042,Z2042⟩,⟨(R u118 Z2882 118),(R (R Z7291 u64 64) u128 128),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4274 u84 84),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1440,(R Z5318 u84 84),Z1440,Z1440⟩,⟨(R u109 Z2316 109),Z6472,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3060 44),(R (R Z7722 u64 64) u128 128),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z984 u84 84),Z4547,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5615,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2516 113),Z6690,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1200,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1200,Z1200⟩,⟨Z1860,Z6090,Z1860,Z1860⟩,⟨(R u118 Z2777 118),Z6921,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z298,(R (R Z4016 u8 8) u72 72),Z298,Z298⟩,⟨Z1368,(R (R Z4858 u8 8) u72 72),Z1368,Z1368⟩,⟨(R u109 Z2116 109),Z6284,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2964,(R (R Z7387 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R u80 Z708 80),Z4342,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1479 29),(R Z5350 u84 84),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2333 45),Z6520,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3105,(R (R Z7817 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z1002,Z4588,Z1002,Z1002⟩,⟨(R u80 Z1640 80),(R Z5765 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6719,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1229,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1229,Z1229⟩,⟨(R Z1945 u54 54),Z6146,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2810,Z7101,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4042 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1395,Z1395⟩,⟨(R Z2183 u108 108),Z6394,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2990,Z7567,Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4402,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1498 93),(R Z5414 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2365 109),Z6564,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3237⟩,⟨⟨(R u93 Z1083 93),(R Z4624 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1734,Z5939,Z1734,Z1734⟩,⟨(R u113 Z2603 113),Z6765,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u118 Z1140 118),Z4715,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1819,Z6016,Z1819,Z1819⟩,⟨Z2660,(R (R Z6828 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3884,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1322,(R (R Z4827 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1998,Z6200,Z1998,Z1998⟩,⟨(R (R Z2862 u54 54) u64 64),Z7182,(R (R Z2862 u54 54) u64 64),(R (R Z2862 u54 54) u64 64)⟩⟩,⟨⟨Z510,Z4180,Z510,Z510⟩,⟨(R u12 Z1421 12),(R (R Z4903 u8 8) u72 72),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6444,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u107 Z3035 107),(R (R Z7684 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z934,Z4479,Z934,Z934⟩,⟨(R u93 Z1535 93),(R Z5543 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2498 49),Z6620,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1178,(R (R Z4759 u8 8) u72 72),Z1178,Z1178⟩,⟨(R u44 Z1835 44),Z6054,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u118 Z2762 118),(R (R Z6862 u64 64) u128 128),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z3999 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1348,(R (R Z4845 u8 8) u72 72),Z1348,Z1348⟩,⟨(R Z2055 u8 8),Z6248,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u49 Z2901 49),Z7320,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z4284 u84 84) u103 103),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5328 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2320 109),Z6488,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3067,Z7733,Z3067,Z3067⟩⟩,⟨⟨Z990,Z4556,Z990,Z990⟩,⟨(R u93 Z1590 93),Z5660,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R (R Z6698 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1205,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1205,Z1205⟩,⟨Z1867,(R (R Z6098 u64 64) u128 128),Z1867,Z1867⟩,⟨(R u118 Z2781 118),Z6959,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4022 u8 8) u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1380,(R (R Z4863 u8 8) u72 72),Z1380,Z1380⟩,⟨(R u44 Z2138 44),Z6350,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2975,Z7489,Z2975,Z2975⟩⟩,⟨⟨Z722,Z4366,Z722,Z722⟩,⟨(R u93 Z1486 93),(R Z5364 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),(R (R Z6530 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z1006,Z4595,Z1006,Z1006⟩,⟨(R Z1654 u128 128),Z5788,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2575,Z6734,Z2575,Z2575⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4810 u8 8) u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1951,Z6162,Z1951,Z1951⟩,⟨Z2820,(R (R Z7117 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z459,(R (R Z4047 u8 8) u72 72),Z459,Z459⟩,⟨Z1403,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1403,Z1403⟩,⟨Z2187,Z6404,Z2187,Z2187⟩,⟨Z2994,Z7582,Z2994,Z2994⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4415,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1503 29),Z5427,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6570,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1101,(R Z4643 u103 103),Z1101,Z1101⟩,⟨Z1751,Z5964,Z1751,Z1751⟩,⟨(R u113 Z2613 113),Z6773,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1155,Z4724,Z1155,Z1155⟩,⟨(R u44 Z1823 44),Z6024,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2671,Z6835,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3978 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1329,(R (R Z4831 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2030,Z6212,Z2030,Z2030⟩,⟨(R u118 Z2867 118),(R (R Z7237 u64 64) u128 128),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4254 u84 84),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1426,(R Z5081 u84 84),Z1426,Z1426⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6452,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u107 Z3042 107),Z7691,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z943,Z4494,Z943,Z943⟩,⟨(R u29 Z1555 29),(R Z5559 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z6658,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1184,(R (R Z4764 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1845,Z6062,Z1845,Z1845⟩,⟨(R u118 Z2769 118),Z6885,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z290,(R (R Z4006 u8 8) u72 72),Z290,Z290⟩,⟨Z1354,(R (R Z4849 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2070,Z6256,Z2070,Z2070⟩,⟨(R u113 Z2933 113),Z7341,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4302 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5332 u84 84) u103 103),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2324 109),Z6496,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3087,(R (R Z7758 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z994,Z4563,Z994,Z994⟩,⟨Z1617,(R Z5709 u103 103),Z1617,Z1617⟩,⟨(R u49 Z2531 49),(R (R Z6708 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1212,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1212,Z1212⟩,⟨Z1871,Z6114,Z1871,Z1871⟩,⟨(R u118 Z2785 118),(R (R Z7015 u64 64) u128 128),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4031 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1385,(R (R Z4867 u8 8) u72 72),Z1385,Z1385⟩,⟨(R u44 Z2152 44),Z6360,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2982,Z7506,Z2982,Z2982⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4381,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1490 93),(R Z5378 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),Z6538,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨Z1042,Z4607,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5811,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z6742,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4814 u8 8) u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u118 Z1960 118),Z6172,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z2834 u103 103),Z7129,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z475 12),Z4138,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1408,(R (R Z4886 u8 8) u72 72),Z1408,Z1408⟩,⟨(R u107 Z2231 107),Z6412,(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨Z2998,Z7599,Z2998,Z2998⟩⟩,⟨⟨Z883,Z4431,Z883,Z883⟩,⟨(R u29 Z1507 29),Z5453,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6586,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3320⟩,⟨⟨(R Z1118 u54 54),Z4659,(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1760,Z5982,Z1760,Z1760⟩,⟨(R u113 Z2617 113),Z6795,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1165,Z4731,Z1165,Z1165⟩,⟨(R u44 Z1827 44),Z6032,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2678 u84 84),Z6840,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1335,(R (R Z4836 u8 8) u72 72),Z1335,Z1335⟩,⟨Z2035,Z6224,Z2035,Z2035⟩,⟨Z2873,(R (R Z7256 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4260 u84 84),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u12 Z1430 12),(R Z5168 u103 103),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6460,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3047,Z7706,Z3047,Z3047⟩⟩,⟨⟨Z979,Z4510,Z979,Z979⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5595,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2512 113),Z6666,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1196,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1196,Z1196⟩,⟨Z1851,Z6078,Z1851,Z1851⟩,⟨(R u118 Z2773 118),Z6903,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4012 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1358,(R (R Z4854 u8 8) u72 72),Z1358,Z1358⟩,⟨(R (R Z2081 u72 72) u103 103),Z6270,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2946,(R (R Z7352 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4318,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1473 29),(R Z5341 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z6504,Z2329,Z2329⟩,⟨(R (R Z3101 u108 108) u128 128),Z7806,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z998,Z4580,Z998,Z998⟩,⟨(R (R Z1630 u16 16) u64 64),Z5734,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z6714,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3821,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1222 u8 8),(R (R Z4801 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u109 Z1917 109),Z6130,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2796,Z7082,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4036 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1391,(R (R Z4872 u8 8) u72 72),Z1391,Z1391⟩,⟨Z2172,Z6378,Z2172,Z2172⟩,⟨Z2986,(R (R Z7521 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4386,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1494 93),(R (R Z5393 u84 84) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2361 109),Z6556,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3211⟩,⟨⟨(R u93 Z1070 93),Z4616,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5847,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),Z6754,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3547⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨(R u93 Z1287 93),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u118 Z1967 118),Z6184,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R Z2838 u103 103),(R (R Z7151 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z502,Z4152,Z502,Z502⟩,⟨Z1412,(R (R Z4895 u8 8) u72 72),Z1412,Z1412⟩,⟨(R (R u107 Z2237 107) u108 108),Z6420,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3026,(R (R Z7629 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨Z907,Z4450,Z907,Z907⟩,⟨(R u93 Z1527 93),(R Z5481 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6594,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3328⟩,⟨⟨Z1122,Z4668,Z1122,Z1122⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨Z2648,Z6807,Z2648,Z2648⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u118 Z1134 118),Z4703,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u107 Z1811 107),Z6006,(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨Z2653,Z6818,Z2653,Z2653⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3881,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1309,(R (R Z4824 u8 8) u72 72),Z1309,Z1309⟩,⟨Z1987,Z6194,Z1987,Z1987⟩,⟨Z2850,Z7175,Z2850,Z2850⟩⟩,⟨⟨(R Z507 u76 76),Z4164,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1418,(R (R Z4900 u8 8) u72 72),Z1418,Z1418⟩,⟨(R u44 Z2254 44),Z6438,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3032,(R (R Z7659 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨(R Z931 u84 84),Z4467,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1532 93),Z5532,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2491 49),Z6608,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3351⟩⟩,⟨⟨⟨Z35,Z3680,Z35,Z35⟩,⟨Z1172,(R (R Z4756 u8 8) u72 72),Z1172,Z1172⟩,⟨(R u44 Z1832 44),Z6046,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R (R Z6855 u64 64) u128 128),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z267,(R (R Z3995 u8 8) u72 72),Z267,Z267⟩,⟨Z1344,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1344,Z1344⟩,⟨Z2044,Z6242,Z2044,Z2044⟩,⟨Z2885,Z7309,Z2885,Z2885⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4276 u84 84),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1443,(R (R Z5319 u84 84) u103 103),Z1443,Z1443⟩,⟨(R u109 Z2317 109),Z6478,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3061,(R (R Z7729 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R Z985 u84 84),Z4551,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1580 93),Z5616,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),Z6692,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1201,Z1201⟩,⟨Z1863,Z6092,Z1863,Z1863⟩,⟨(R u118 Z2778 118),(R (R Z6931 u64 64) u128 128),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4018 u8 8) u72 72) u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1369,(R (R Z4859 u8 8) u72 72),Z1369,Z1369⟩,⟨(R u109 (R u107 Z2121 107) 109),(R (R Z6290 u64 64) u128 128),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨Z2965,(R (R Z7394 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z709 80),Z4350,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5352 u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2334 45),Z6522,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7839 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1003,(R Z4591 u103 103),Z1003,Z1003⟩,⟨(R u80 Z1644 80),(R Z5767 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2556 113),Z6720,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1231,(R (R Z4806 u8 8) u72 72),Z1231,Z1231⟩,⟨Z1946,Z6154,Z1946,Z1946⟩,⟨Z2815,(R (R Z7106 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4043 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1396,Z1396⟩,⟨(R Z2184 u108 108),(R (R Z6398 u64 64) u128 128),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2991,Z7570,Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4410,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1499 93),(R Z5415 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,(R (R Z6566 u64 64) u128 128),Z2382,Z2382⟩,(R Z3258 u128 128)⟩,⟨⟨Z1091,(R Z4638 u103 103),Z1091,Z1091⟩,⟨Z1735,Z5954,Z1735,Z1735⟩,⟨(R u113 Z2604 113),Z6768,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1142,Z4719,Z1142,Z1142⟩,⟨(R u44 Z1820 44),Z6018,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2662,Z6829,Z2662,Z2662⟩⟩,⟨⟨Z194,Z3885,Z194,Z194⟩,⟨Z1323,(R (R Z4828 u8 8) u72 72),Z1323,Z1323⟩,⟨Z1999,Z6202,Z1999,Z1999⟩,⟨(R Z2863 u54 54),(R (R Z7187 u64 64) u128 128),(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩,⟨⟨(R Z511 u76 76),Z4183,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u12 Z1423 12),(R Z5073 u84 84),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u44 Z2259 44),(R (R Z6446 u64 64) u128 128),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u107 Z3037 107),(R (R Z7686 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z936,(R Z4483 u103 103),Z936,Z936⟩,⟨(R u93 Z1536 93),Z5547,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),Z6624,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1179,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1179,Z1179⟩,⟨(R u44 Z1836 44),Z6056,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u118 Z2763 118),(R (R Z6873 u64 64) u128 128),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z281,(R (R Z4001 u8 8) u72 72),Z281,Z281⟩,⟨Z1349,(R (R Z4846 u8 8) u72 72),Z1349,Z1349⟩,⟨(R Z2056 u8 8),Z6250,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u113 Z2921 113),Z7330,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4286 u84 84),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R Z1462 u76 76),(R Z5329 u84 84),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2321 109),(R (R Z6490 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3072 44),Z7735,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z991,(R Z4558 u103 103),Z991,Z991⟩,⟨(R u93 Z1592 93),(R Z5672 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3771,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1206,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1206,Z1206⟩,⟨(R Z1868 u108 108),(R (R Z6100 u64 64) u128 128),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u118 Z2782 118),Z6960,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4023 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1381,(R (R Z4864 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2144,Z6354,Z2144,Z2144⟩,⟨Z2976,Z7490,Z2976,Z2976⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4367,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1487 93),(R Z5370 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),(R (R Z6532 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1007,Z4596,Z1007,Z1007⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5792 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),Z6735,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3855,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1249 u84 84),(R (R Z4811 u8 8) u72 72),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u118 Z1953 118),(R (R Z6166 u64 64) u128 128),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2822,Z7118,Z2822,Z2822⟩⟩,⟨⟨Z466,(R Z4126 u84 84),Z466,Z466⟩,⟨Z1405,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1405,Z1405⟩,⟨(R Z2188 u108 108),Z6406,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2995,Z7584,Z2995,Z2995⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4418,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1504 29),Z5430,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2396 45),Z6572,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3263⟩,⟨⟨Z1107,(R Z4647 u103 103),Z1107,Z1107⟩,⟨Z1753,Z5974,Z1753,Z1753⟩,⟨(R u113 Z2614 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1157,Z4726,Z1157,Z1157⟩,⟨Z1824,(R (R Z6026 u64 64) u128 128),Z1824,Z1824⟩,⟨Z2675,Z6836,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3979 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,(R (R Z4833 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2031,Z6218,Z2031,Z2031⟩,⟨(R u118 Z2869 118),Z7238,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4256 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u12 Z1427 12),Z5117,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u44 (R Z2263 u43 43) 44),Z6454,(R u44 (R Z2263 u43 43) 44),(R u44 (R Z2263 u43 43) 44)⟩,⟨Z3043,Z7694,Z3043,Z3043⟩⟩,⟨⟨Z957,Z4502,Z957,Z957⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5562 u103 103),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2509 113),Z6660,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1186,(R (R Z4765 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1847,Z6066,Z1847,Z1847⟩,⟨(R u118 Z2770 118),Z6890,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z291,(R (R Z4007 u8 8) u72 72),Z291,Z291⟩,⟨Z1355,(R (R Z4850 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2073,Z6258,Z2073,Z2073⟩,⟨(R u113 Z2934 113),(R (R Z7342 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4306 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),(R Z5333 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z6498,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3093,(R (R Z7775 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z995,Z4564,Z995,Z995⟩,⟨(R Z1627 u16 16),Z5710,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2532 49),(R (R Z6710 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3795,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1214,(R (R (R Z4798 u8 8) u72 72) u84 84),Z1214,Z1214⟩,⟨(R u45 Z1873 45),Z6118,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u118 Z2786 118),Z7049,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4032 u8 8) u72 72),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1388,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1388,Z1388⟩,⟨Z2156,Z6362,Z2156,Z2156⟩,⟨Z2983,(R (R Z7511 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u80 Z819 80),Z4382,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1491 93),(R Z5379 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2358 109),Z6546,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u29 Z1044 29),Z4610,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5819 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),Z6744,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R (R Z4815 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u118 Z1962 118),Z6178,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2835,Z7133,Z2835,Z2835⟩⟩,⟨⟨Z478,Z4142,Z478,Z478⟩,⟨Z1409,(R (R Z4887 u8 8) u72 72),Z1409,Z1409⟩,⟨(R u107 Z2232 107),Z6414,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2999,Z7606,Z2999,Z2999⟩⟩,⟨⟨Z894,Z4434,Z894,Z894⟩,⟨(R u29 Z1508 29),Z5464,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2411 109),Z6588,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3321⟩,⟨⟨(R Z1119 u54 54),Z4663,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1761,Z5984,Z1761,Z1761⟩,⟨Z2626,Z6802,Z2626,Z2626⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3674,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1167,Z1167⟩,⟨Z1828,Z6034,Z1828,Z1828⟩,⟨(R Z2679 u84 84),Z6842,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z244,(R (R Z3990 u8 8) u72 72),Z244,Z244⟩,⟨Z1336,(R (R Z4837 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2036,Z6226,Z2036,Z2036⟩,⟨Z2876,Z7257,Z2876,Z2876⟩⟩,⟨⟨(R u12 Z567 12),(R Z4262 u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1431,Z5174,Z1431,Z1431⟩,⟨(R u109 Z2313 109),Z6462,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3052,Z7710,Z3052,Z3052⟩⟩,⟨⟨Z980,(R Z4523 u103 103),Z980,Z980⟩,⟨(R u29 Z1566 29),Z5605,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),Z6668,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1197,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1197,Z1197⟩,⟨Z1854,Z6080,Z1854,Z1854⟩,⟨(R u118 Z2774 118),Z6905,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4013 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1359,(R (R Z4855 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2083,Z6272,Z2083,Z2083⟩,⟨Z2958,(R (R Z7361 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4322,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1474 29),(R Z5343 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),Z6510,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3102 u108 108),(R (R Z7807 u64 64) u128 128),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z999,Z4583,Z999,Z999⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5753 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z6715,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1224 u8 8),(R (R Z4802 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z1920 u103 103),Z6134,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2797,Z7084,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4038 u8 8) u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1392,(R (R Z4873 u8 8) u72 72),Z1392,Z1392⟩,⟨Z2179,Z6386,Z2179,Z2179⟩,⟨Z2987,(R (R Z7545 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R Z4392 u103 103),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1495 93),(R Z5400 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2362 109),Z6558,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u93 Z1076 93),Z4618,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1712,Z5848,Z1712,Z1712⟩,⟨(R u49 Z2590 49),Z6756,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3877,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1292 93),(R (R Z4819 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u118 Z1969 118),Z6186,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2839 u103 103),Z7159,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z503,Z4155,Z503,Z503⟩,⟨Z1413,(R (R Z4896 u8 8) u72 72),Z1413,Z1413⟩,⟨(R (R u107 Z2238 107) u108 108),Z6426,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u107 Z3028 107),(R (R Z7631 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z926,Z4455,Z926,Z926⟩,⟨(R u93 Z1528 93),(R Z5483 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2470 80),Z6596,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3333⟩,⟨⟨(R u118 Z1125 118),Z4670,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1788,Z5992,Z1788,Z1788⟩,⟨Z2649,Z6810,Z2649,Z2649⟩,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32908 ok32908)
