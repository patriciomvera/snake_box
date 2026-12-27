import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s34660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 57349) (lf 57349)) (node (lf 53330676293661) (lf 138551552344176) (lf 53330676293661) (lf 53330676293661)) (node (lf 1441187619047669792) (lf 9298167936022699835476) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1153045214564942032) (lf 8781478923887937257494) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9740205143286557491204) (lf 3539297) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59927477723173) (lf 112162266251316) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614661) (lf 1062939682415673380) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 8560226089090658467876) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801187861) (lf 13422362691) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 7084333434206809341976) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965257) (lf 8707502788712033533960) (lf 7583965257) (lf 7583965257)) (node (lf 16577880275) (lf 8707908146763358076998) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910025) (lf 954849988058832926) (lf 1677910025) (lf 1677910025)) (node (lf 417835) (lf 7896107270340352737310) (lf 417835) (lf 417835)) (node (lf 6510272537) (lf 882782497342226444) (lf 6510272537) (lf 6510272537)) (lf 9335178535360133824700))) (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 94568469331996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 85221546655756) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 936838887815544864) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3539315) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 116561118134336) (lf 1433647) (lf 1433647)) (node (lf 630859) (lf 1062950677531951160) (lf 630859) (lf 630859)) (node (lf 15772246187) (lf 1153049059096592422) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108525670533) (lf 917539) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633159703) (lf 7822320290746845429784) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 891787497707929608) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 9076870055333542608976) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 828746454143238280) (lf 918841538447507508) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056347) (lf 900814490990870572) (lf 2056347) (lf 2056347)) (node (lf 761883) (lf 1107963581577822222) (lf 761883) (lf 761883)) (lf 3260675))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (node (lf 1368229) (lf 105563719991326) (lf 1368229) (lf 1368229)) (node (lf 8412670170696942895236) (lf 1098963531162615828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 1107993268392067104) (lf 7315693637) (lf 7315693637))) (node (node (lf 774704907278172292) (lf 3408255) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1433773) (lf 117661971955796) (lf 1433773) (lf 1433773)) (node (lf 114912724082885) (lf 140754334285892) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930598604) (lf 8781713129760258621496) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 84023517546404981246148614) (lf 954852741401444376) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 9297933718055750565916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134705007206549) (lf 7674674271766769500168) (lf 134705007206549) (lf 134705007206549)) (node (lf 135805928259798) (lf 1153056760509939822) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 51129505521677) (lf 1135007172595253302) (lf 51129505521677) (lf 51129505521677)) (node (lf 16980123837) (lf 7822320306140008218676) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 1153051256509267982) (lf 1663131) (lf 1663131)) (lf 3260685))) (node (node (node (lf 4764917767) (lf 3490127) (lf 4764917767) (lf 4764917767)) (node (lf 1044936279761125512) (lf 123156845821996) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 40136939708425) (lf 129752774836256) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 140753058463776) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206178758790) (lf 11544059948) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638579237) (lf 7895909108658213191704) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132620) (lf 140753058881640) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040935598) (lf 8560226106682844512324) (lf 16040935598) (lf 16040935598))) (node (node (lf 118209782210711) (lf 954848888547205148) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 774706004842872862) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 9076689871766028861448) (lf 135804116164807) (lf 135804116164807)) (lf 1693418338862825528)) (node (node (lf 10551816850933027127310) (lf 1135017065582231619) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4228243487) (lf 7822338327135587500096) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 1153035863748902932) (lf 15101304989) (lf 15101304989)) (lf 3522845)))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 1138821) (lf 1138821)) (node (lf 10625756967207516225560) (lf 95667712540696) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953559225) (lf 1130511267736879112) (lf 12953559225) (lf 12953559225)) (node (lf 140752589668560) (lf 7674737329858134196246) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110511187370119) (lf 3178857) (lf 110511187370119) (lf 110511187370119)) (node (lf 90673421238057828838834188) (lf 12080513076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455614601) (lf 140754334023716) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584161895) (lf 9076734923155465437220) (lf 7584161895) (lf 7584161895))) (node (node (lf 99516071190675) (lf 13690830915) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 6715425574329711493144) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192777) (lf 6789068426640514777096) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007157) (lf 8781713137456840015942) (lf 2007157) (lf 2007157))) (node (node (lf 2214797333) (lf 963877533244899358) (lf 2214797333) (lf 2214797333)) (node (lf 1548459) (lf 9298077834343338311710) (lf 1548459) (lf 1548459)) (node (lf 6510256201) (lf 8560172032700990390284) (lf 6510256201) (lf 6510256201)) (lf 25636487230))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 105563585773596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 85221680873486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 140748628738080) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852390) (lf 138551351017536) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15772246155) (lf 1130537659237564472) (lf 15772246155) (lf 15772246155)) (node (lf 59930564993069) (lf 7674728341350577111096) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7822122132367603810436) (lf 16912769148) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669491) (lf 7896125281440327368728) (lf 135802102669491) (lf 135802102669491)) (node (lf 5704933445) (lf 1071931485487104008) (lf 5704933445) (lf 5704933445)) (node (lf 1135041812513980596) (lf 9003074085033454960744) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101165338640520) (lf 963869282075697204) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575917) (lf 900815590502498350) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 8781478919489890746382) (lf 1810643) (lf 1810643)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 3162439) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 117658348077086) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821732469624815622) (lf 1130531059885998102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 1071965570347876384) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980775231620) (lf 3539327) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12886327468) (lf 123159664394326) (lf 12886327468) (lf 12886327468)) (node (lf 112713566560397) (lf 1130534361642156102) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 9076870042139403075640) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118207768879251) (lf 963877532842246168) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 7822239228152575868956) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364884) (lf 7674728314962298044424) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 135805122822326)) (node (node (lf 85837127663780156267462668) (lf 105560633008192) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 9298059832039456702516) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 9076473705580984451092) (lf 6510321741) (lf 6510321741)) (lf 3522835))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 100067235512366) (lf 11745468587) (lf 11745468587)) (node (lf 4899528713) (lf 134150821412896) (lf 4899528713) (lf 4899528713)) (node (lf 7449927719) (lf 1108016358136594464) (lf 7449927719) (lf 7449927719))) (node (node (lf 82814444134824463330082835) (lf 11677491246) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638464533) (lf 7084261376612771282968) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436399631) (lf 1099008061853302892) (lf 5436399631) (lf 5436399631)) (node (lf 62129856946257) (lf 1153035866970128452) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7896026205551489900690) (lf 85769423708188) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639129) (lf 7084360459103108497438) (lf 12416639129) (lf 12416639129)) (node (lf 122609976533143) (lf 8781587002582412951560) (lf 122609976533143) (lf 122609976533143)) (lf 2072701)) (node (node (lf 999886538786652302) (lf 963882476215304259) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 9298113881832055013440) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 1153055654958497812) (lf 16980353229) (lf 16980353229)) (lf 3473695)))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 109961363914776) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 1130531058946473992) (lf 1597507) (lf 1597507)) (node (lf 827427) (lf 8707908120375079010326) (lf 827427) (lf 827427))) (node (node (lf 13490004101) (lf 3178861) (lf 13490004101) (lf 13490004101)) (node (lf 130303739125901) (lf 112162400469046) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595131529) (lf 1130531060959739942) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 9076861023945032040484) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136283283) (lf 14228676692) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 7896026202248525037592) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15034097864) (lf 6789077433839769534472) (lf 15034097864) (lf 15034097864)) (node (lf 8389566517) (lf 1153056757825585222) (lf 8389566517) (lf 8389566517))) (node (node (lf 31338296188937) (lf 1134993975838007326) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564843) (lf 1134993975838375966) (lf 1564843) (lf 1564843)) (node (lf 5704851481) (lf 9076861010750892507148) (lf 5704851481) (lf 5704851481)) (lf 17249042624))) (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 117658213859356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713432342661) (lf 1130531059349127182) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 1071957873766367264) (lf 1990819) (lf 1990819))) (node (node (lf 9887797112474035109892) (lf 3391869) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11745452199) (lf 123158724870216) (lf 11745452199) (lf 11745452199)) (node (lf 59928551710733) (lf 1130512371275055172) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 8560226100085774745656) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822230220957885309060) (lf 734173610880778264) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968418983) (lf 9298122867041077215256) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852433429) (lf 7674584199774221926408) (lf 7852433429) (lf 7852433429)) (node (lf 1135041811574325428) (lf 1153055660595642472) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 253979) (lf 864791194952532022) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 7896026217641687826484) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 8781532962685419290638) (lf 1827027) (lf 1827027)) (lf 3178761))) (node (node (node (lf 1006706695) (lf 3342663) (lf 1006706695) (lf 1006706695)) (node (lf 1351817) (lf 95669054717996) (lf 1351817) (lf 1351817)) (node (lf 1035945575462789314) (lf 101165472088096) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 1062963868517138464) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448981879698046982) (lf 13087473688) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3691405331) (lf 138553498501216) (lf 3691405331) (lf 3691405331)) (node (lf 130306960662733) (lf 1044949473161969744) (lf 130306960662733) (lf 130306960662733)) (node (lf 925807) (lf 1153056756886061112) (lf 925807) (lf 925807))) (node (node (lf 100615582834823) (lf 878288799225069596) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543159) (lf 7822320292945868685340) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 9002893888271801679880) (lf 1761367) (lf 1761367)) (lf 7986913337)) (node (node (lf 990878240020267148) (lf 918844288233209928) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 7379562420672666271798) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 1107966880112705556) (lf 8389369941) (lf 8389369941)) (lf 3162391))) (node (node (node (lf 13355835527) (lf 3490139) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 116559910174766) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 1130494776941264932) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 140753998102560) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013723795) (lf 12215148598) (lf 12013723795) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 711652311524687896) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1504246260973486094) (lf 140754334613612) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 1657386792662171752) (lf 9003074065242245660740) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1253401) (lf 810737553727979550) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 7084369466302363254814) (lf 12953526425) (lf 12953526425)) (node (lf 1108007568553951382) (lf 8707908112678497615880) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1711436585126035516)) (node (node (lf 18144022470681) (lf 963886874261880899) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819226783) (lf 9298077857433082495048) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 1071939182068498454) (lf 15101321375) (lf 15101321375)) (lf 3277089)))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 1130537656016338952) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1153052356557783062) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3408241) (lf 1006739467) (lf 1006739467)) (node (lf 15906349229) (lf 12214730806) (lf 15906349229) (lf 15906349229)) (node (lf 1044945627757707400) (lf 140754334040102) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 8560181054193896308774) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190661) (lf 15033172003) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 7822284261949826400280) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704933395) (lf 9076473698983914684424) (lf 5704933395) (lf 5704933395)) (node (lf 139104664576213) (lf 9076843033735778336848) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84122774184073) (lf 1135014320024813612) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466523) (lf 7379562415175108132908) (lf 1466523) (lf 1466523)) (node (lf 794649) (lf 1153056753933271052) (lf 794649) (lf 794649)) (lf 3162371))) (node (node (node (lf 4630814725) (lf 3473729) (lf 4630814725) (lf 4630814725)) (node (lf 12282290311) (lf 94568603549726) (lf 12282290311) (lf 12282290311)) (node (lf 117111747289221) (lf 140754333843470) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 891820483057057824) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 3506557) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040583343) (lf 117661435084876) (lf 16040583343) (lf 16040583343)) (node (lf 59928551661581) (lf 1130533261996294212) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 1153035866164822072) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47832447000599) (lf 819738699561877528) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 7379409283991684235292) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 8707610875103090622472) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 1153052362329145452) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269899) (lf 963870386754863158) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 7822284277342989189172) (lf 8389107741) (lf 8389107741)) (node (lf 1728715) (lf 9002947934765865107470) (lf 1728715) (lf 1728715)) (lf 3293449))) (node (node (node (lf 1543626759) (lf 3490125) (lf 1543626759) (lf 1543626759)) (node (lf 1515657) (lf 109962706092076) (lf 1515657) (lf 1515657)) (node (lf 1035945575395639430) (lf 108862053597216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 140751447654432) (lf 16443547845) (lf 16443547845))) (node (node (lf 86871016292486) (lf 10940039198) (lf 86871016292486) (lf 86871016292486)) (node (lf 12282388627) (lf 6641530511643681980440) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 1130533264412213352) (lf 130305886822541) (lf 130305886822541)) (node (lf 909359) (lf 8781541999571487998020) (lf 909359) (lf 909359))) (node (node (lf 118208171532435) (lf 900827138327379996) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639449) (lf 6641602572536254922782) (lf 3825639449) (lf 3825639449)) (node (lf 7986667543) (lf 8560181037701221892104) (lf 7986667543) (lf 7986667543)) (lf 958569)) (node (node (lf 1302559) (lf 109958679560227) (lf 1302559) (lf 1302559)) (node (lf 532543) (lf 900819988549009462) (lf 532543) (lf 532543)) (node (lf 8389369885) (lf 9002839851673342902292) (lf 8389369885) (lf 8389369885)) (lf 3391773))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 138550143057966) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047094345) (lf 1130512369127571492) (lf 7047094345) (lf 7047094345)) (node (lf 16577847527) (lf 7305793448880598712356) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004497941) (lf 12886237248) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573461) (lf 7379472332187444281368) (lf 134702322573461) (lf 134702322573461)) (node (lf 1712209) (lf 140754334679156) (lf 1712209) (lf 1712209)) (node (lf 13651122103080490516530) (lf 8781587036667273412678) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 18143619768329) (lf 900806791725080606) (lf 18143619768329) (lf 18143619768329)) (node (lf 499755) (lf 7379562407478526738462) (lf 499755) (lf 499755)) (node (lf 6510272597) (lf 9076861008551869251592) (lf 6510272597) (lf 6510272597)) (lf 141304224719037)) (node (node (lf 53328528793625) (lf 117660831318102) (lf 53328528793625) (lf 53328528793625)) (node (lf 11806208975238779568160) (lf 963880278936961096) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6510223393) (lf 1153011674626949142) (lf 6510223393) (lf 6510223393)) (lf 3309861))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (node (lf 53330676293657) (lf 85772107743256) (lf 53330676293657) (lf 53330676293657)) (node (lf 1441187618913452064) (lf 1130494775062216712) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 123709958095056) (lf 9076626829067826954262) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1188989885655097350) (lf 3162467) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 59926403915789) (lf 116560312827956) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 1130534359360454692) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 8707800041680603316260) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980732527781374738436) (lf 13423370312) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702859460757) (lf 7527055291976643887128) (lf 134702859460757) (lf 134702859460757)) (node (lf 7584096337) (lf 8781289765007005958152) (lf 7584096337) (lf 7584096337)) (node (lf 16577880243) (lf 8781695123058330501190) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825410071) (lf 954870333990141982) (lf 3825410071) (lf 3825410071)) (node (lf 11584834534455200006170) (lf 900806794409476126) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 712777) (lf 1107962482066194444) (lf 712777) (lf 712777)) (lf 25636552814))) (node (node (node (lf 7158066364012550996100) (lf 3227961) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 95667980976156) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 1130531059214909452) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1107975676205760544) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 117660629778496) (lf 25841409253391) (lf 25841409253391)) (node (lf 876619) (lf 1130533261190987832) (lf 876619) (lf 876619)) (node (lf 9224444023324234301610) (lf 9076861025044543668262) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136348821) (lf 1335408) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 7896107267041817853976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 936823494652723208) (lf 14430134419) (lf 14430134419)) (node (lf 139104664330421) (lf 1153052360450097232) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84122707067016) (lf 954862087988478004) (lf 84122707067016) (lf 84122707067016)) (node (lf 9224227824150015983770) (lf 9298059827641410191404) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 680011) (lf 140747018076174) (lf 680011) (lf 680011)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (node (lf 1515687) (lf 109961766567966) (lf 1515687) (lf 1515687)) (node (lf 8412670172895966150788) (lf 1130537656821645332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 140750642249760) (lf 7315693605) (lf 7315693605))) (node (node (lf 918820095354028164) (lf 3441023) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953444525) (lf 123159530176596) (lf 12953444525) (lf 12953444525)) (node (lf 130306155323595) (lf 1044943975603830854) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930598572) (lf 9003074058645175894072) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84023517546408279848181766) (lf 954846689523949592) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651826838) (lf 7822203199355556839452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 8707691939896383438856) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259766) (lf 1153056760912593012) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 85835946946058649289785356) (lf 900825483422752832) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685058221) (lf 7896107282434980642868) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956932425629850) (lf 9076870019049658892302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162383))) (node (node (node (lf 4765048839) (lf 3539279) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 11543642156) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 138004547862560) (lf 5436416071) (lf 5436416071)) (node (lf 7047274567) (lf 1071986461069115424) (lf 7047274567) (lf 7047274567))) (node (node (lf 1204243) (lf 11543273516) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 702645112269930520) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854107422429315212) (lf 140754334580840) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040902830) (lf 8707800059272789360708) (lf 16040902830) (lf 16040902830))) (node (node (lf 118209782145159) (lf 954870333855924252) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107974297) (lf 9297933719155262193694) (lf 101717107974297) (lf 101717107974297)) (node (lf 118211661586583) (lf 1153030365385375752) (lf 118211661586583) (lf 118211661586583)) (lf 2072827)) (node (node (lf 10551816850382935736334) (lf 1135017070347386952) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516143) (lf 7896161332227578953792) (lf 516143) (lf 516143)) (node (lf 14832804045) (lf 8707908119275567382548) (lf 14832804045) (lf 14832804045)) (lf 3359007)))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516209176) (lf 98966247473176) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17248559293) (lf 1130512367248523272) (lf 17248559293) (lf 17248559293)) (node (lf 140752589652176) (lf 1153030366324899862) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13490004103) (lf 3211625) (lf 13490004103) (lf 13490004103)) (node (lf 11611234469) (lf 138550545711156) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147913) (lf 1130504672680280102) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584161893) (lf 1153035864822644772) (lf 7584161893) (lf 7584161893))) (node (node (lf 117108257235091) (lf 13691805772) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 7084360455804573614104) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 8707529810309797806088) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566579) (lf 9076861042636729712710) (lf 8389566579) (lf 8389566579))) (node (node (lf 31337759285257) (lf 86868935335966) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548443) (lf 7896161313535881281566) (lf 1548443) (lf 1548443)) (node (lf 794709) (lf 9076689873965052117004) (lf 794709) (lf 794709)) (lf 210014640652350))) (node (node (node (lf 2483101701) (lf 3440955) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 109961632350236) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 1130493675953225742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 936849882931986464) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932939) (lf 3187075) (lf 42333143932939) (lf 42333143932939)) (node (lf 11142328842320922066958) (lf 112163608428616) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1053954476615417994) (lf 1130538758749208632) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930637) (lf 8560172056890246201400) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7822230220957885309074) (lf 16912449603) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802505339063) (lf 918817894384107544) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241820741) (lf 1107960283042938888) (lf 6241820741) (lf 6241820741)) (node (lf 1135041812513849524) (lf 9076861061328427384936) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 101165338624136) (lf 963877534721294388) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362575901) (lf 7896161322331974303790) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 7305793436785970806798) (lf 1810635) (lf 1810635)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (node (lf 15637880999) (lf 123155906297886) (lf 15637880999) (lf 15637880999)) (node (lf 127008023060679) (lf 1062934734277804054) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906709733) (lf 1107994367903711264) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828892453707908) (lf 116561319460899) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466419) (lf 14362214486) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 1130537660177088582) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413527748780) (lf 1153052358839484472) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 87421443301511) (lf 83570400452632) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813337) (lf 7379562406379015110684) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098995421161226388) (lf 8560172030501967134728) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1112522164304265398)) (node (node (lf 103914386137229) (lf 1135012667535679552) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091053) (lf 8265096207105371308084) (lf 16980091053) (lf 16980091053)) (node (lf 8389402717) (lf 1153003977911222292) (lf 8389402717) (lf 8389402717)) (lf 3178773))) (node (node (node (lf 13355786375) (lf 3391835) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 105564793733166) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 135247849324571) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 140753461166112) (lf 7986798663) (lf 7986798663))) (node (node (lf 10134659219) (lf 13087653934) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 7379409281792660979736) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747471) (lf 1108015258624950299) (lf 7449747471) (lf 7449747471)) (node (lf 62129856913489) (lf 8707908145663846449220) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026202252887867526) (lf 107212853608476) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526453) (lf 7822230222052832739358) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 9002947931467330224136) (lf 135804116066455) (lf 135804116066455)) (lf 1711436585663037532)) (node (node (lf 999903581552459926) (lf 112163273179212) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 8265105220901695832128) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 828744798566613014) (lf 14832738461) (lf 14832738461)) (lf 3490079)))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 112160387203096) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 1062934733338279944) (lf 565315) (lf 565315)) (node (lf 843843) (lf 1153049058022850582) (lf 843843) (lf 843843))) (node (node (lf 13490135177) (lf 3244397) (lf 13490135177) (lf 13490135177)) (node (lf 11611185293) (lf 116560447045686) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035209) (lf 1062940781927301158) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 1153051257985663012) (lf 15638241481) (lf 15638241481))) (node (node (lf 86321931657349) (lf 14362632278) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 819738702581776408) (lf 1499191) (lf 1499191)) (node (lf 123159329734856) (lf 7305586267904576503816) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852564533) (lf 8707908152260916215888) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797321) (lf 864785690951942188) (lf 2214797321) (lf 2214797321)) (node (lf 1564827) (lf 7084360466799689891884) (lf 1564827) (lf 1564827)) (node (lf 696345) (lf 1153051256375050252) (lf 696345) (lf 696345)) (lf 141304157438144))) (node (node (node (lf 4630618117) (lf 3375425) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 123155772080156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377215173) (lf 1062934733740933134) (lf 125908377215173) (lf 125908377215173)) (node (lf 8929278100447367282850) (lf 1098979471933243424) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797121270128132100) (lf 3416479) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11745452175) (lf 13422690376) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162629) (lf 1044942876092203076) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 8707800052675719594040) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237015) (lf 711652308504789016) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 1008889886931681304) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135043605) (lf 9076536749378697986056) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 1153056760107286632) (lf 2023543) (lf 2023543))) (node (node (lf 1286299) (lf 864791188510081078) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 8264961099116549947444) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 8560181040999756775438) (lf 1827019) (lf 1827019)) (lf 3211529))) (node (node (node (lf 1543577607) (lf 3375437) (lf 1543577607) (lf 1543577607)) (node (lf 1908901) (lf 98967589650476) (lf 1908901) (lf 1908901)) (node (lf 963880284776317062) (lf 138001057775648) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443613413) (lf 1071971067906097184) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911371) (lf 10940022812) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282405043) (lf 16912449648) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323533) (lf 1130531063778312272) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 7674737355146901635140) (lf 7584210991) (lf 7584210991))) (node (node (lf 118207768879239) (lf 810737553593761820) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655833) (lf 900805694897848348) (lf 3825655833) (lf 3825655833)) (node (lf 5839151175) (lf 9076680864566774104072) (lf 5839151175) (lf 5839151175)) (lf 974953)) (node (node (lf 990895282651873428) (lf 954873077803057219) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592311) (lf 8265006136212335362102) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 140747420729364) (lf 6241820701) (lf 6241820701)) (lf 3211543))) (node (node (node (lf 11208417415) (lf 3539291) (lf 11208417415) (lf 11208417415)) (node (lf 15771984011) (lf 117659421818926) (lf 15771984011) (lf 15771984011)) (node (lf 7047028805) (lf 1130504672546062372) (lf 7047028805) (lf 7047028805)) (node (lf 16577798375) (lf 7674593222366639472676) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161207443) (lf 12214362166) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 9297870665461944008728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1504262754050588686) (lf 1130538762373087342) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 1657386792662171728) (lf 9076861041537218084932) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 18143619768341) (lf 819744752982736926) (lf 18143619768341) (lf 18143619768341)) (node (lf 864792845495992472) (lf 8264961087021922041886) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108003719927611542) (lf 1153049057083326472) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14020088509751603462204)) (node (node (lf 35736342749213) (lf 116561319690324) (lf 35736342749213) (lf 35736342749213)) (node (lf 864796144030826654) (lf 954873079682203720) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967038111) (lf 1107967979624333334) (lf 14967038111) (lf 14967038111)) (lf 3178789)))) (node (node (node (node (lf 1335435) (lf 3424565) (lf 1335435) (lf 1335435)) (node (lf 10773132750418740527108) (lf 10201464856) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1614019) (lf 1130538755527983112) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1153055655092715542) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 15906218125) (lf 138550679928886) (lf 15906218125) (lf 15906218125)) (node (lf 1044949476249747592) (lf 1130511270958104632) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726091) (lf 9076689888258703278118) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235077) (lf 15033720928) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508519) (lf 7896071238244798824472) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150867) (lf 1153003977105915912) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576181) (lf 1153049061915164752) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101715094462613) (lf 819750800632234030) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056371) (lf 7527172396562072010796) (lf 2056371) (lf 2056371)) (node (lf 598041) (lf 7674521152677973508110) (lf 598041) (lf 598041)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 3506497) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 95668115193886) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 1130504671472320532) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 936856480001851424) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049477) (lf 3539325) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452239) (lf 123158993305676) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939109294114947140) (lf 1130534361507938372) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590605) (lf 9003056044246666379320) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 30238650327059) (lf 864780748853870616) (lf 30238650327059) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 711654510547943452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319253) (lf 9076545756577952743432) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 9076897092324469669996) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 963870381587324982) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 8265006135112823734324) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 1153035863346249742) (lf 2056403) (lf 2056403)) (lf 3326217))) (node (node (node (lf 2617368583) (lf 3359055) (lf 2617368583) (lf 2617368583)) (node (lf 1908921) (lf 112161729380396) (lf 1908921) (lf 1908921)) (node (lf 1646665) (lf 138001997414432) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1071984262045827104) (lf 16443547813) (lf 16443547813))) (node (node (lf 95667109314694) (lf 10603749406) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308953267) (lf 6715317487938654404632) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 1130534363923857512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040935654) (lf 9002902928456405270596) (lf 16040935654) (lf 16040935654))) (node (node (lf 118209782145171) (lf 918820090991370268) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543129) (lf 7379472335485979164702) (lf 4362543129) (lf 4362543129)) (node (lf 65426781003847) (lf 8707754990291166740488) (lf 65426781003847) (lf 65426781003847)) (lf 7852597305)) (node (node (lf 18144022421519) (lf 109962102440008) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228309039) (lf 7896107289032050409536) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 7305793440084505690132) (lf 15101305045) (lf 15101305045)) (lf 3440925))) (node (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 100067638165556) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436416009) (lf 936838892849070116) (lf 5436416009) (lf 5436416009)) (node (lf 16040911047) (lf 7674728330355460833316) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190542357) (lf 12885450816) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447573) (lf 7895981166252251250712) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223437) (lf 140753998405750) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 9002947965552190685254) (lf 16577896691) (lf 16577896691))) (node (node (lf 31338296188951) (lf 900827138461597726) (lf 31338296188951) (lf 31338296188951)) (node (lf 516147) (lf 7822284265248361283614) (lf 516147) (lf 516147)) (node (lf 712789) (lf 9076870015751124008968) (lf 712789) (lf 712789)) (lf 139104664527037)) (node (node (lf 53330676293663) (lf 1135024764781297750) (lf 53330676293663) (lf 53330676293663)) (node (lf 1441187619047702584) (lf 9298122893429356281928) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401323032608) (lf 7305658333195195957270) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3326245))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625612834976808796184) (lf 86871619387416) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575609) (lf 1130504670667014152) (lf 12953575609) (lf 12953575609)) (node (lf 140752589668572) (lf 1153022669743390742) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1188989885655097348) (lf 3195235) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11068532865973856059428) (lf 117659824472116) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 110514274869385) (lf 1130537657895387172) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 8781587017975575740452) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840614172431630340) (lf 13690830883) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 7895990173451506008088) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418185) (lf 5534689829625983565832) (lf 62127843418185) (lf 62127843418185)) (node (lf 16309182643) (lf 9076843028238220197958) (lf 16309182643) (lf 16309182643))) (node (node (lf 18143619751945) (lf 963859941058854942) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564861) (lf 9298059819944828796958) (lf 1564861) (lf 1564861)) (node (lf 5839069209) (lf 7674584201973245181964) (lf 5839069209) (lf 5839069209)) (lf 210014640652350))) (node (node (node (lf 1089541) (lf 3277113) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 98966515908636) (lf 12148056197) (lf 12148056197)) (node (lf 46734412161093) (lf 1062934733606715404) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 140748494503968) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3375481) (lf 13624500363) (lf 13624500363)) (node (lf 34637770711055) (lf 123158187999296) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 1071957873766367259) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1153052357631524902) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283269) (lf 917571) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 900803495874592792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929188018558074372242) (lf 1044909887320227848) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134705544077493) (lf 9076897076931306881104) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101165338640532) (lf 954870335466537012) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548349) (lf 7896026214343152943150) (lf 1548349) (lf 1548349)) (node (lf 1558296054108602394) (lf 7674584203072756809742) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3416479))) (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (node (lf 1368201) (lf 112160789856286) (lf 1368201) (lf 1368201)) (node (lf 1630279) (lf 1130494776001740822) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 936857579513495584) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891447050372) (lf 3473791) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1581231) (lf 14227996756) (lf 1581231) (lf 1581231)) (node (lf 114912724082829) (lf 1130531063107223622) (lf 114912724082829) (lf 114912724082829)) (node (lf 1067481769849749676) (lf 9076861034940148318264) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 87421443301523) (lf 963859940656201752) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 7379508363183486566428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364932) (lf 8781478916191355863048) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 135805928128694)) (node (node (lf 85837127663781805736280084) (lf 918839882200670272) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058205) (lf 8265042163909842763828) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 1153052356020912142) (lf 1810525) (lf 1810525)) (lf 3244303))) (node (node (node (lf 9597689991) (lf 3375445) (lf 9597689991) (lf 9597689991)) (node (lf 3154485291) (lf 138550008840236) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 130852286480416) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 1108015258624950304) (lf 7047274535) (lf 7047274535))) (node (node (lf 1543675923) (lf 13087637548) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412501) (lf 6641539518842936737816) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898083468) (lf 1071986464089030764) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877742) (lf 8781587035567761784900) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 6715326495144419672198) (lf 963856087936163868) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526455) (lf 7379481342685233922078) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164759) (lf 8560226073697495678984) (lf 135804116164759) (lf 135804116164759)) (lf 2056435)) (node (node (lf 122606218043535) (lf 954875276826345539) (lf 122606218043535) (lf 122606218043535)) (node (lf 516127) (lf 8265096213702441074752) (lf 516127) (lf 516127)) (node (lf 16980353237) (lf 9076861015148939018260) (lf 16980353237) (lf 16980353237)) (lf 3408159)))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 100065759117336) (lf 303139) (lf 303139)) (node (lf 17248559289) (lf 936833943771676680) (lf 17248559289) (lf 17248559289)) (node (lf 843877) (lf 9076734915458884042774) (lf 843877) (lf 843877))) (node (node (lf 10268778629) (lf 3309929) (lf 10268778629) (lf 10268778629)) (node (lf 11611234445) (lf 105565330604086) (lf 11611234445) (lf 11611234445)) (node (lf 128107132035269) (lf 1130511269750145062) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584161865) (lf 1153049058962374692) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516339626131) (lf 14228414548) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 7379508360984463310872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027423944) (lf 675614713043927048) (lf 14027423944) (lf 14027423944)) (node (lf 7852679221) (lf 1153051260267364422) (lf 7852679221) (lf 7852679221))) (node (node (lf 1677893641) (lf 107212987826206) (lf 1677893641) (lf 1677893641)) (node (lf 2056381) (lf 954849989938020382) (lf 2056381) (lf 2056381)) (node (lf 6510256153) (lf 8560226075896518934540) (lf 6510256153) (lf 6510256153)) (lf 141304224555201))) (node (node (node (lf 4630585349) (lf 3506491) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 112160655638556) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943859833552900) (lf 1130504671069667342) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 1044936275599491104) (lf 1925283) (lf 1925283))) (node (node (lf 42334217674763) (lf 3219847) (lf 42334217674763) (lf 42334217674763)) (node (lf 11142328850567594852366) (lf 116561655005256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679437) (lf 140754334187576) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 7674737348549831868472) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7822230218758660702340) (lf 16913031292) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 7896161310237346398232) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852433477) (lf 140746615422984) (lf 7852433477) (lf 7852433477)) (node (lf 1103514964915290292) (lf 9003083092232709718120) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269787) (lf 1135006073083625524) (lf 1269787) (lf 1269787)) (node (lf 8389140541) (lf 954858786031042606) (lf 8389140541) (lf 8389140541)) (node (lf 2056413) (lf 7674728318260832927758) (lf 2056413) (lf 2056413)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3227975) (lf 13221798021) (lf 13221798021)) (node (lf 15637733513) (lf 10604118046) (lf 15637733513) (lf 15637733513)) (node (lf 118210990497927) (lf 1130538756467507222) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 140750776483872) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 10939990040) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 138552827412566) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 1130538759688732742) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 9076897063737167347768) (lf 1957999) (lf 1957999))) (node (node (lf 100615985504407) (lf 1134996726496591896) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655861) (lf 7822284264148849655836) (lf 3825655861) (lf 3825655861)) (node (lf 9003002017000365523092) (lf 8707745983091911983112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986913385)) (node (node (lf 121506572181645) (lf 918844280247222307) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091037) (lf 954862084565925940) (lf 16980091037) (lf 16980091037)) (node (lf 6510321693) (lf 828743699054985236) (lf 6510321693) (lf 6510321693)) (lf 3195157))) (node (node (node (lf 10134610055) (lf 3440987) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 109962840309806) (lf 15772000427) (lf 15772000427)) (node (lf 5436416069) (lf 17181138976) (lf 5436416069) (lf 5436416069)) (node (lf 7986798631) (lf 1108019656671526944) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013707411) (lf 12080930868) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 7822131139562495524888) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449665551) (lf 1108015261108060268) (lf 7449665551) (lf 7449665551)) (node (lf 62129722695761) (lf 9076843027138708570180) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026205551489900678) (lf 1134992876326379548) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288703129) (lf 810734801861902366) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553951430) (lf 9076734907762302648328) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1711436585663037500)) (node (node (lf 999903581552459918) (lf 1135019264605519939) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 7822338331533634011208) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 891795194289324054) (lf 16980353181) (lf 16980353181)) (lf 3522847)))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 116558433779736) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 1130533257969762312) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 9076861016248450646038) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900803497552822404) (lf 3285391) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906218149) (lf 117659958689846) (lf 15906218149) (lf 15906218149)) (node (lf 1044949476249747652) (lf 1130537658029604902) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108541542600) (lf 7305793449980110340134) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 99516339658901) (lf 14362001475) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772796967) (lf 7379562404179991855128) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728595) (lf 8707538817509052563464) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 8781695128555888640080) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825475609) (lf 918841537910636588) (lf 3825475609) (lf 3825475609)) (node (lf 2056383) (lf 7379508371979579588652) (lf 2056383) (lf 2056383)) (node (lf 794697) (lf 9076870017950147264524) (lf 794697) (lf 794697)) (lf 17248813248))) (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (node (lf 12282355879) (lf 10469900316) (lf 12282355879) (lf 12282355879)) (node (lf 117111478853765) (lf 1071941932995690510) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 1107986671322202144) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049483) (lf 3441021) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745419407) (lf 138551887888456) (lf 11745419407) (lf 11745419407)) (node (lf 44535388872717) (lf 1130531062973005892) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824868412175078228012) (lf 9002947957855609290808) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 30238650343447) (lf 810737553325326360) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322663) (lf 6346391615862070296604) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726246480931749908) (lf 7305658325498614562824) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974935) (lf 9003083094431732973676) (lf 974935) (lf 974935))) (node (node (lf 1302683) (lf 900819991971561526) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 7379562419573154644020) (lf 4094009373) (lf 4094009373)) (node (lf 2056415) (lf 8781541969884674048014) (lf 2056415) (lf 2056415)) (lf 3227913))) (node (node (node (lf 2617319431) (lf 3391821) (lf 2617319431) (lf 2617319431)) (node (lf 12416491657) (lf 100067101294636) (lf 12416491657) (lf 12416491657)) (node (lf 1035937878814244998) (lf 107762541953056) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676933) (lf 1098992666072973344) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911367) (lf 10469531676) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170899) (lf 6346382606463792283672) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 1062963871671484496) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 8560181070686570725444) (lf 7584210991) (lf 7584210991))) (node (node (lf 118209782161559) (lf 864776894858919964) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953542169) (lf 9298059818845317169180) (lf 35737953542169) (lf 35737953542169)) (node (lf 7986667591) (lf 1153029265873731592) (lf 7986667591) (lf 7986667591)) (lf 7986815033)) (node (node (lf 990895282651873420) (lf 954873085252239432) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592303) (lf 7527172402059630149686) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 7674584206371291693076) (lf 8389369933) (lf 8389369933)) (lf 3277079))) (node (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 123156980039726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4899512329) (lf 1130511269615927332) (lf 4899512329) (lf 4899512329)) (node (lf 15638257863) (lf 7674674287159932289060) (lf 15638257863) (lf 15638257863))) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 6420241640352802766872) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1504262754050555918) (lf 140754334629998) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 1657386792662138960) (lf 1153051260133146692) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 13745439023113) (lf 878301993499017246) (lf 13745439023113) (lf 13745439023113)) (node (lf 516157) (lf 819742001116659742) (lf 516157) (lf 516157)) (node (lf 1108007568553853078) (lf 8781713103371979554824) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304224719085)) (node (node (lf 53328528793629) (lf 1135023665269669972) (lf 53328528793629) (lf 53328528793629)) (node (lf 1581121) (lf 9298113886230101524552) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 140747554947094) (lf 1843297) (lf 1843297)) (lf 3195173)))) (node (node (node (node (lf 1597579) (lf 3359031) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 138548666662936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 140747891343368) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1153056754604359702) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 109964048269376) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 1130512370469748792) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726059) (lf 1153035864956862502) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136316053) (lf 15033172035) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508503) (lf 8265006119719660945432) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309199059) (lf 828737101985218568) (lf 16309199059) (lf 16309199059)) (node (lf 134706483601589) (lf 8781713142954398154832) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 101715094462601) (lf 819754099167117364) (lf 101715094462601) (lf 101715094462601)) (node (lf 1400987) (lf 7822320301741961707564) (lf 1400987) (lf 1400987)) (node (lf 761939) (lf 891790796242812942) (lf 761939) (lf 761939)) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 98966650126366) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 1130531059751780372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 1044942872669356064) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093893) (lf 3359103) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384938639) (lf 13691125836) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 1130537660042870852) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 9076843020541638803512) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832447049751) (lf 900803493190197272) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 6641602571436743295004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 7231952413996934955016) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805995245751) (lf 1153055660864077932) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 18143888187405) (lf 963877534855512118) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559213) (lf 9298023803242437673012) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 8781695092272004923406) (lf 1728667) (lf 1728667)) (lf 3195149))) (node (node (node (lf 4764852231) (lf 3408207) (lf 4764852231) (lf 4764852231)) (node (lf 1908873) (lf 116559775957036) (lf 1908873) (lf 1908873)) (node (lf 4899528773) (lf 114359611818016) (lf 4899528773) (lf 4899528773)) (node (lf 15369543845) (lf 1099005860212703264) (lf 15369543845) (lf 15369543845))) (node (node (lf 95668115988618) (lf 13087522846) (lf 95668115988618) (lf 95668115988618)) (node (lf 8929043885775664726162) (lf 7379400274593406222360) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117504253868195217548) (lf 1130537662458789992) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877742) (lf 9076689904751377694788) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615985488007) (lf 918841536836894748) (lf 100615985488007) (lf 100615985488007)) (node (lf 11511056563710617616408) (lf 7527046288075924013086) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 65426780905495) (lf 8781541966586139164680) (lf 65426780905495) (lf 65426780905495)) (lf 958521)) (node (node (lf 34636696838159) (lf 109964249923656) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309023) (lf 900825486107148352) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 8560172037099036901396) (lf 15101305037) (lf 15101305037)) (lf 3473693))) (node (node (node (lf 1188963496369373188) (lf 3490145) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 59926403964941) (lf 105565196386356) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874249) (lf 1130517866685792292) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 7674737337554715590692) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801155093) (lf 13087801408) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859493557) (lf 774702706307989528) (lf 134702859493557) (lf 134702859493557)) (node (lf 7583965261) (lf 140754334695542) (lf 7583965261) (lf 7583965261)) (node (lf 16443662547) (lf 9076734941847163109446) (lf 16443662547) (lf 16443662547))) (node (node (lf 2214797335) (lf 918821190502998046) (lf 2214797335) (lf 2214797335)) (node (lf 516139) (lf 7527172388865490616350) (lf 516139) (lf 516139)) (node (lf 5839167513) (lf 1153056753664835592) (lf 5839167513) (lf 5839167513)) (lf 9445872513900345000124)) (node (node (lf 35736342732825) (lf 1135024762163740739) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806208975238779568160) (lf 9298167929425630068808) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 141302345490641) (lf 1153012774138593302) (lf 141302345490641) (lf 141302345490641)) (lf 3162407))))) (node (node (node (node (node (lf 1106053) (lf 3391789) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884652056) (lf 94568200896536) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17248559295) (lf 882790748243132424) (lf 17248559295) (lf 17248559295)) (node (lf 1153045214564942032) (lf 1153029266813255702) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10268778631) (lf 3342691) (lf 10268778631) (lf 10268778631)) (node (lf 11068532865973856059404) (lf 123157382692916) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035271) (lf 1130538757407031332) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 9002947946860493013028) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657363) (lf 13691543628) (lf 86321931657363) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 783709905562746904) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192781) (lf 666607513789169672) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056519836713138) (lf 1153049061244076102) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31338296188949) (lf 963857187447791646) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548467) (lf 918821192918990878) (lf 1548467) (lf 1548467)) (node (lf 712729) (lf 7674728317161321299980) (lf 712729) (lf 712729)) (lf 25636552766))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 100066027552796) (lf 15369412773) (lf 15369412773)) (node (lf 97926090784102505085681668) (lf 1130534357749841932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 1107976775717404704) (lf 1892515) (lf 1892515))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 12885819456) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 1130534360702631992) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930667) (lf 7305793459875714990136) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 6641530511650192507012) (lf 1597552) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957927) (lf 9298059816646293913624) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 1062924286098145288) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 8781713156148537688168) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 828746454143238280) (lf 963869287243235380) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575925) (lf 7379562416274619760686) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 7674674275065304383502) (lf 1827037) (lf 1827037)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (node (lf 1908903) (lf 116558836432926) (lf 1908903) (lf 1908903)) (node (lf 5839069255) (lf 1130504671606538262) (lf 5839069255) (lf 5839069255)) (node (lf 7852564517) (lf 1044943972181000224) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828892453707914) (lf 3506559) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1581229) (lf 138552693194836) (lf 1581229) (lf 1581229)) (node (lf 130305886871749) (lf 1062958374113345606) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930401964) (lf 1153051259327840312) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 100615582834835) (lf 963853888912908312) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 7379517370382741323804) (lf 1515577) (lf 1515577)) (node (lf 990909030104334484) (lf 7305793433487435923464) (lf 990909030104334484) (lf 990909030104334484)) (lf 1112522164304265398)) (node (node (lf 85837127663781805736280076) (lf 954868679756505152) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091061) (lf 900818889037381684) (lf 16980091061) (lf 16980091061)) (node (lf 6510321749) (lf 675621310113693716) (lf 6510321749) (lf 6510321749)) (lf 3424531))) (node (node (node (lf 10134560903) (lf 3424599) (lf 10134560903) (lf 10134560903)) (node (lf 7181033515) (lf 98967723868206) (lf 7181033515) (lf 7181033515)) (node (lf 7047028807) (lf 138004682096672) (lf 7047028807) (lf 7047028807)) (node (lf 7449927751) (lf 140753326932000) (lf 7449927751) (lf 7449927751))) (node (node (lf 3422740499) (lf 11678277678) (lf 3422740499) (lf 3422740499)) (node (lf 33538930286629) (lf 6715326495137909162008) (lf 33538930286629) (lf 33538930286629)) (node (lf 7449747527) (lf 1130534364192292972) (lf 7449747527) (lf 7449747527)) (node (lf 62129856946281) (lf 9002947964452679057476) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7895918115861830975622) (lf 963877533110681628) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719513) (lf 7822203200455068467230) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804653068487) (lf 8707800026287440527368) (lf 135804653068487) (lf 135804653068487)) (lf 2056427)) (node (node (lf 855771350710796430) (lf 954875284275494988) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 954868681635692608) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 1153051256911921172) (lf 14832803997) (lf 14832803997)) (lf 3440927)))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 105563317338136) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 1044920334828765192) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 827459) (lf 1153035863883120662) (lf 827459) (lf 827459))) (node (node (lf 110511187370117) (lf 3342697) (lf 110511187370117) (lf 110511187370117)) (node (lf 95119232770189) (lf 109963377180726) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 1130512369261789222) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960349040712) (lf 8781713118765142343716) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108525670547) (lf 14227767363) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 7084369463003828371480) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15034097868) (lf 6124994647185017716744) (lf 15034097868) (lf 15034097868)) (node (lf 8389566549) (lf 1153052359779008582) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410069) (lf 1134996726899245086) (lf 3825410069) (lf 3825410069)) (node (lf 1564851) (lf 9298113863140357341214) (lf 1564851) (lf 1564851)) (node (lf 696393) (lf 1153049057351761932) (lf 696393) (lf 696393)) (lf 17249042656))) (node (node (node (lf 1409392645) (lf 3522875) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 116558702215196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747322053) (lf 1130511268139532302) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 1062950674377408544) (lf 1990851) (lf 1990851))) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328850567594819598) (lf 117661166649416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 42336231399437) (lf 891820488761327684) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 9076689898154307928120) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230220957683957892) (lf 734172511369134104) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 963853890657894424) (lf 135802102669463) (lf 135802102669463)) (node (lf 5704818709) (lf 7305649318299359805448) (lf 5704818709) (lf 5704818709)) (node (lf 9298262528114529304756) (lf 9076897090125446414440) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 237595) (lf 1135006070465912884) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 7084369478396991160372) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 8560172033800502018062) (lf 1810587) (lf 1810587)) (lf 3383707))) (node (node (node (lf 1105927) (lf 3293511) (lf 1105927) (lf 1105927)) (node (lf 1515685) (lf 138549069316126) (lf 1515685) (lf 1515685)) (node (lf 127008023044231) (lf 140754333909014) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241477) (lf 1044949469739221024) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154370575) (lf 10201096216) (lf 3154370575) (lf 3154370575)) (node (lf 3557187603) (lf 15033303136) (lf 3557187603) (lf 3557187603)) (node (lf 114912724033677) (lf 140754334302278) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 1153055657374416952) (lf 7584211047) (lf 7584211047))) (node (node (lf 118208171548823) (lf 1134990677303123992) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558553) (lf 9298023790048298139676) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269653250196) (lf 8781532959386884407304) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 974965)) (node (node (lf 846763051944411276) (lf 918844280247222339) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9298023808193998979228) (lf 9298167918430513791028) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6241820749) (lf 1062930883167911956) (lf 6241820749) (lf 6241820749)) (lf 3277077))) (node (node (node (lf 11208351879) (lf 3473755) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 112161863598126) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 17181925408) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 140753863868448) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161191059) (lf 12080144436) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 7895918115857467949080) (lf 64324987297813) (lf 64324987297813)) (node (lf 1504262754050588742) (lf 1130538762238869612) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 13577312605488510992464) (lf 1153049061109858372) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7896026205551422750854) (lf 1135014318951071772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416622745) (lf 9297969747952281223198) (lf 12416622745) (lf 12416622745)) (node (lf 999917328870719638) (lf 1153035862943596552) (lf 999917328870719638) (lf 999917328870719638)) (lf 1711436585662906428)) (node (node (lf 8191210140077751713934) (lf 1135019269370642508) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 918844282663174216) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 936831191234117654) (lf 15101321431) (lf 15101321431)) (lf 3244321)))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 117657945423896) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 1130534357481406472) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1153051257046138902) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 12684992653) (lf 123157516910646) (lf 12684992653) (lf 12684992653)) (node (lf 936859236700815496) (lf 1130538757541249062) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976939) (lf 7674728331454972461094) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525703317) (lf 14362894422) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638441930791) (lf 7527136356769936703512) (lf 34638441930791) (lf 34638441930791)) (node (lf 5839167571) (lf 8781325793804024987656) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 9003056057440805912656) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3825410057) (lf 107213927350316) (lf 3825410057) (lf 3825410057)) (node (lf 1466539) (lf 9297969755648862617644) (lf 1466539) (lf 1466539)) (node (lf 6510157849) (lf 1153052355886694412) (lf 6510157849) (lf 6510157849)) (lf 141304157438144))) (node (node (node (lf 4630683653) (lf 3440961) (lf 4630683653) (lf 4630683653)) (node (lf 11745419399) (lf 138548935098396) (lf 11745419399) (lf 11745419399)) (node (lf 125908377247941) (lf 1130534357884059662) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 140749836845088) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479093899) (lf 3473789) (lf 112710479093899) (lf 112710479093899)) (node (lf 16040452263) (lf 116561923440716) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162573) (lf 1062957274601717828) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 9076734934150581715000) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47830836387863) (lf 819744752580083736) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322647) (lf 6420178592157042720796) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704470319301) (lf 7674593206973476683784) (lf 134704470319301) (lf 134704470319301)) (node (lf 974903) (lf 9076870070726705397868) (lf 974903) (lf 974903))) (node (node (lf 1269907) (lf 954863187500105782) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 7527136372163099492404) (lf 8389107757) (lf 8389107757)) (node (lf 1826971) (lf 8781587005880947834894) (lf 1826971) (lf 1826971)) (lf 3260681))) (node (node (node (lf 4764803079) (lf 3457357) (lf 4764803079) (lf 4764803079)) (node (lf 15637717129) (lf 105564659515436) (lf 15637717129) (lf 15637717129)) (node (lf 8486466154191170060422) (lf 138001863180320) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 1107999865461932064) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206178758790) (lf 13087506460) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308936883) (lf 6420169582758764707864) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 1062977065811017832) (lf 121509793800333) (lf 121509793800333)) (node (lf 909415) (lf 8707755023276515573828) (lf 909415) (lf 909415))) (node (node (lf 100615985488019) (lf 900805692213452828) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543157) (lf 7896161312436369653788) (lf 4362543157) (lf 4362543157)) (node (lf 5839052823) (lf 7674737322161552801800) (lf 5839052823) (lf 5839052823)) (lf 974905)) (node (node (lf 8117414155484147122316) (lf 963880277192015939) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 7896107283534492270646) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 8707691946493453205524) (lf 6241755165) (lf 6241755165)) (lf 3375389))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 11677859886) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 891802896575283236) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 9076626836764408348708) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 12885426211) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 7084324427007554584600) (lf 101716973740181) (lf 101716973740181)) (node (lf 1504262753647902734) (lf 1130538762775740532) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 1990771) (lf 8560226107782356140102) (lf 1990771) (lf 1990771))) (node (node (lf 1677910037) (lf 864777994370547742) (lf 1677910037) (lf 1677910037)) (node (lf 499763) (lf 9297978755151535980574) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 9003074032256896827400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224719069)) (node (node (lf 35736342749209) (lf 117655261069379) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356228129) (lf 8265105225299742343240) (lf 35738356228129) (lf 35738356228129)) (node (lf 6510321697) (lf 7674584207470803320854) (lf 6510321697) (lf 6510321697)) (lf 3227941)))) (node (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 86871887822876) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 140754333794312) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 828752495148040224) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3391859) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 112163071557696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 1130531062167699512) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 8707908129171172032550) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626117) (lf 15033983072) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633258023) (lf 9298023787849274884120) (lf 65424633258023) (lf 65424633258023)) (node (lf 14295916691) (lf 882780298318970888) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461525) (lf 9076861048134287851600) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715094446217) (lf 864790095440904244) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056363) (lf 8265042159511796252716) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 1071934784021987342) (lf 761931) (lf 761931)) (lf 3219847))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 100066161770526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 1062934734143586324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 1062957271447273504) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959233624260750) (lf 138552156323916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 1130538759554515012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 1153049060304551992) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84023517438318590189256710) (lf 918817891968114712) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 7379472334386467536924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 7305739390291907379208) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805189939383) (lf 1153056760375722092) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 33537319477261) (lf 107214598438966) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953559197) (lf 7527172400960118521908) (lf 12953559197) (lf 12953559197)) (node (lf 2056395) (lf 9076861011850404134926) (lf 2056395) (lf 2056395)) (lf 3244301))) (node (node (node (lf 2617434119) (lf 3457359) (lf 2617434119) (lf 2617434119)) (node (lf 15637880969) (lf 117659287601196) (lf 15637880969) (lf 15637880969)) (node (lf 57729259987013) (lf 138004279394336) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 1108013059601661984) (lf 1892455) (lf 1892455))) (node (node (lf 95668115988614) (lf 11543085091) (lf 95668115988614) (lf 95668115988614)) (node (lf 1482805) (lf 7822122132363240767512) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 1130538761970434152) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 1153030369411907652) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171532423) (lf 954852741669879836) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719541) (lf 7822194193255813709854) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104419007622332438) (lf 9002902895471056437256) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 860217)) (node (node (lf 10551816850933027127318) (lf 1135017068199903304) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 516151) (lf 9298059838636526469184) (lf 516151) (lf 516151)) (node (lf 16980386013) (lf 8560181044298291658772) (lf 16980386013) (lf 16980386013)) (lf 3490077))) (node (node (node (lf 1188989884648439812) (lf 3514795) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 33538124849165) (lf 109963242962996) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028745) (lf 1130531060825522212) (lf 7047028745) (lf 7047028745)) (node (lf 16577781959) (lf 9076689887159191650340) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004465157) (lf 13423108168) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973625493) (lf 6715398552731947221016) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223433) (lf 9076428662987640897544) (lf 6510223433) (lf 6510223433)) (node (lf 16443662515) (lf 1153035867104346182) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759301641) (lf 954852741804097566) (lf 31337759301641) (lf 31337759301641)) (node (lf 516123) (lf 7822320294045380313118) (lf 516123) (lf 516123)) (node (lf 794711) (lf 1153003977374351372) (lf 794711) (lf 794711)) (lf 9445872513899808129212)) (node (node (lf 53328528777241) (lf 1135024766928781398) (lf 53328528777241) (lf 53328528777241)) (node (lf 1441187619047702560) (lf 1135017065582559304) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 141302345474257) (lf 7305739397988488773654) (lf 141302345474257) (lf 141302345474257)) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p34660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1372830c1b107ba04d40ef505f83620f8406781e09e330f5478c505d8e3e1c64319505b8e6a1e0a82cc3b70d621dc282bc5fb07fe415643e887f107507ae0da81eaa0a7175435588988eff17a43bf4f238a061b4479141318ec61df43bf86fb0ca618ca095c12b001604c23cfc04b08791e76002879f0f39414604f84c50189116603a8458a09f17ec3c48f5d10ed116620e856b0cfe1162826c64f0875412e31e821ca0930cfc2b882d30a3604ba29ec5370a7a170a823c2db074541162f184e0a0870b4c19e4f19875a0ffa75bcf191d621d4c75b4f198ebe1d5c78c504184ee0b2281fc0eb02d5209644a8824a07b1204812503b883608440268022a073146c2e1503789061fea81ac65509aa110a819c65d009a10fa422c875108940c645687f4a05f1bec3a3502d890e1fee33a90248f471e8c3fd40a78372029a229c41d08a5409620e84549f0b107481647e3a04a1f8a3f4c7a90fd1217e7c2885ea05b1a0c22a423f842608fa815c0eb02c940a628586028fbf17843ef50278792074a812c8bf10ed408e090810f00454086085811b0045407e314872883a7179c0e9501d8bc6151a80dc67f2033107422c5017910617ea80ac41d0d0611623edc1b30fb53ebe2ee850b09b91efe45187be8f5f06cc3d7485b917e216a3e7c8950f9d224e45188929f1f1bec3934f538ec61dfa45ec8ad1085227e3ec88788f531ea442f48919166201a441c8b110f120463d38866894706cc25147db8bd61ebe1df81d48f4b211443a87f88f3717ac7a946e3903622a43ed46b5829e06a2251c5ed09451a2e0da81b901b10e0628585fd09f21b8c7c78ab307021e3453683e30da62ad43c488bd0f5e225c37986ad058e29621c0c791095a0e02251c3cd03a90e061c080cd1f5e29b21c0c6d10d6a1e2445e87af112e1bd434586890de623143d4885f102223043d2889f0ed213d42798a6d0b46128c1c046b587b20f8c5d34381882a0abc156820f00c60e0413286b511221e6c3fe88830466185439b87590df1404e38883b30edd40467ae8786a01f3fdc379500d8cf2400c3a1500b917a22fc40b50098ce61a52803c7371cd1401630b87429f1f0b147c74e2d8eb21d747164e5d9cba38b43ab8e5e9cbb1d7c3a98e349c6738cc3af8e5ca007188c31486daa003185c30c86da9fff1eac45c4ffd8cf21d0a7fdc6d11f4e3fe637a8ff7917a22fc44b4ff59f761ab445b8ff38de6226e3d4889a9f770ed47dd4ff18f0e3fae7ae88ae9faf23047e7c8b11f253e9e36887829f270ec47e74f8f8dc6142c2fe85dd0f223f5c7c98a9d07563e9c5478ab307be3e3a7f4c6d11fd13e4e54e8ab31fd63e4c5154fef87f60ddc1924f938ec63f147a983cd03aa100c7f08fdf098a02dc2e180ef004607b452c8a430da20ea41ec81f70f12284445e81150f5e3e4c53f4fed8da20f641d483571fd33e443c44fd78a1617747eb8a9d1fd22aca7f5c1b314553fa65158f5314b23f9e1d48f589fcb0d147f1c397057d3f8605e81d49fbf085410b83a29faf142c7eb8a9c9fbb0f643688fd99fb20ff27ebc50b1fad3f6e1d58f589fb33d543c44fd787562acc7acc6d11eb13f563fe879b0f6201fa7e9c4a70b853f463b183cb0d7e1e027e7c5d90e221dba7e6cfb107f93f2e41a87d991661f627e4cfb107f507b606a81ec9f8f20d440cc8b310313f1620f84210b853f0e48188ff00453f0616682f49f7f1ab47d94fbd8d5a0a1a7ddc5d90d5a1dc27dbc2d31f6d3ee61d683ab16a93ede13483c307453ed60d785d903893ece1ab871107f61db47d8c8b110693ebe7b58fa89f4f06ec7d38f9b1f493eb61ad835716193eae1e2811508053ea60678a429f4f07cc5214fa5942207f45154fa383aa07441e2812c9f430da40d44f9f8bb21dba7cec11d03553e6e0da814d03d53e6632686949f2f19642204f958fe63e0645587fc8dc7142c27c8f8115660f443688789117a1ebc41986e307d20fb454e8a8f06a21002371cab307a229b43718a9d07d6290c0678f608dc71b443c488bd0f5e20cc44b84010ebe1bd2370cf550801037e37086210dc5037606e801101bd3e0628585dd080e3e027c9c35710660fea7c8c8c9107b0fec3d6c7ad107920563d688149f1f0d441fd88331f1b1ebc45e8f889f171b4c39b87849f131b4439b87829f0f1e6c44186149f0b22744624f8387e20b227c0c3d115662a747c08a4307de0fc45478a6d06a21cdc36a878b117a1ebc41983fb07520eac52c8f5314553e0647f890307a20e4c1c281f703e628445158f5303aa100c0e9811514b202dc05e80f7020e2ab453f83a900460d5c38a83fb106a1e9440c82f5059a2a3c7bfc3691efb021c7bdc15103513de63c48f77855a3dd64628f73913a20427b8c6d10f113dbe36a8788901b22fc4064f6d81d6008a7b5c1b503d93da628d854891331bcc3b88899116322cc4584f6783620f5c1ff81e11ecb20cc7b1c8bf0fc53d860d886d107ca1e240f08f5f918e1fae43f87ea9ebb22fc45e4f5b917a23143d787a9115e217c3b8859f09e53d661ec87891eaf0ffc7aac8bd117e20ca7a9c1b3017e1f7e1e481d48f571eac3ef4f518a0617ea0e9c1b3022e074a201c1b303a51006201837508013d3e0d785cd075608040e24f4d83620f5c0ef4f4b812606aa7a4c4a509b53d1e1a783d308013d16351839d0b85) (ReplayFast.packedGroup 6 0x18fc33991308c7f015c741863f1d0e427c3dd883110a244bc74486fb0ded427e88f80828def183c30687bb0f7220c443a88511006112484f85510aae1bdc73947498a860c0439644299d0210a48a38749228544de1078055213b19b484e47498e921d5c74440858d321b12041c083000202123a4c675083a453c739805522161ecc4568843229a39d43a49136a2a3120c34a514fa27a065c8a7800100a602146fb87b30ad60ce445688432271453e88587b3115a210c8a6c6750c961d747458e871b0a1a5429384831cf6452e209802d085540fe0cd903ea29319c436f51479d02199e73e86672287096c73a5141a2361b026c2c6fb0eea1c9a37bc747067237da214ce811d061bdc1238e7300aa450473a910b0f6622b442191430ff6120c73d8413005a10ac21491190a5e1d2429384b91d0e37547448d8506020c840218df7033643223a4c4130e91442e33a841d18fa31ec041807f03020634012802d221637dc6ea8e7b0906193c220843f08ae146c29f84c9228b15a42e1514380aa083c3d987b9115a21d442188030466184c3368e890ff6120c73d8749805a10ac88c852f0e923a1c1808dd4a28301540cb80830f6622b442187b910ea200c02a87571d1244fc1898319227215ac6fb513f841e08cc11786690542037c742513d849639d289dc271074544e633a841d08ae1d1c24186fb1cf61ddc74351379cf644d62418454a117422c4214777805a44623a4c02d085644642938e870c9a1d222a0c5410eee1c9a899c20f0cda0c8411946f78dee3a02893c6fb0e814486107866f0465424e20a912708912216107817f0632424c04146f79cfa3a0c3338e750dee092c73946f79cfa015c20a866f226222143338e7500ae0cbc89086730ded199e02b8415032e1d5c3ae80831d123a1c3dd87b90ce61bec418887510a2200c84f8e7322660ce46fb85570892199c742823501bd44ce20a87471ffa154474286670891427e20a820f0cde08cc22483130aa21d1a442cdf70aae060484f84488def19bc10784150f661eec3dc88ad106221d4442885110061124118855105421bda898ce7d00ae3a24897884911561ec489046f78e8e18a437b86df0c2a1a5c742512f882a19ac2aa8448a24f15443a242978cca060404087bb0f7220c443a888f10061a3c37391271d090a3614b828d074544b645e884aa2570c04096512990ea200a893c20f0466443c11883131d120a84892c6790dca3ff2891c29b09b20312710c20f0cde11a420a8da51c42064c04187bb0f7220c443a88511006112411884ed0aaa0a847428e890cf21d2c372c6290dc94486041911f8326388288ec2970396437a88dc6290e4d446620986450a5a10aa2bac2df0e5915ce2b985b10ae9445e03b8f84a22b146c2b851138df6196431951118a5e10aa7cbc41b1f2d000e029814100060202887c321220944363af87591cea0c04743510b8056009c6c2455d8cd61574224510981020d0e43a87b886830d041c78342a0db083483651078e4e0b5c3955105841e43f23e2c8a30f89440e005800702c944060038166a1ff083c1189091010143f6332805f0465114620e8450a1f7200487cc8950fa90c460388454861b0c441c3830ca1ef06c41f287871ebe077a87ac5db21e717bc30150f1829e43be2f98570a1db045c2f38548a1d7142c3984dcd891a193c34a4b93972e2ef41db8b92972f0eb41d383a9172d05b60cb818d1b9905a60b6801302d13e8e07581268e63176c301472b8e62186c39546cb803202dc7d146c78d96186436350e9916e202644e880897d31c4438a8be8a1cf1e44304480b91763ef441f880aa1cb099415650e38cba08a2870c5390b85437e04d80c0a1bb1bec39450db8df6436632c8728a1af177c3c850d586560ca41d150d388361974114810d0246008c05b8442a1a30fb419d50cf8c62008a866c0eb02cd432e42a88b310b92b7e2c58adea17b20c44474807a17a201a78bd0cb1e2e1d74758421d841a00c4141821ca1971d7c3ac8eb4a19303ac09650c78136036a862c09b01ad430e04d80c4a1831d8c3c947498df61cb23a2c7450c461d2285fc6bf0f1d42f645988c0a167043c85950bb81b609ac04d829e8c17106c2ed85dd0885182630585a70c1142e6464882f870620fc41750b7864a42d6461882191522082859c5e7080542c620d865d2076043c22150af8e861d0419c856ea15b0cbc2b741d583660752855c3e90db942a62f88602a14f026c06150a5837206cc06150a381360362850c21504d6008a84fd0870105427618d8232a13700543194ecd8eb21d7c76650998cf61b6a84bc41500c6112284ac2d30745424e11990919f021ec2847d08f15161c3c541508f8e221c54563508d80fe1fd63fa908b915a1eca844cf811111421e42488ab0f614216009801901b1420e5538a3503e62932840c6330eca1c042e14221841a1e9411048a787aa0fea3d3c7a7114d41fe2e5876aa0fb104c214507b9156212283cc20d04392ce65a58b3903ee2b7283bc067012941d650281f3141d41ce1d9876c8dfb1d9437e506f8ca61dd483786c2a0e3104c31d846f085141be3c882c301bd1bf637e85c2a0db0ba431e8035043d41ae391877ca0d303ac094506783d60fc406f50658942172425e40cb829e17cc0f740c7818e00240654f9b87de3e6a831c5e3085e)) (q (ReplayFast.packedGroup 6 0x22a633c915c909b018c42648a3809a42c2450c69920dd22763b38f44912b0edc7de48879c5a38ca43fc41b1d0d184602f861090fb106c889455d80c6157243ac063226121ce106904a90e31d8c835486f89f641920e2c1af038907860d881e090d717ac7f0421b841a086a10fc20d043d071e0d781c6839306bc0e441c3835e070a216c4130859078e0d881e283bf06c40ef422f841e08ba224c415089108c6107823083db0fc40f6483f88e63612074c83f01d11fb641f87ec8fc320fc3f0482990fe20a2430c87f10f9216643f8860906321fc42c47bb90621eea427c875109d215e44e88568f4322a43d0481b9152206a3e4c8b30f911f1e45987c690ab22cc42a482b917e20aa40ec8bf10391fc644a87f08fdf228c3f747bd915a1ef23ccc8ab0f311be645086f88c2b221c30a45a590e61692434c86f0b4920ae43485a4905321c42d247c990d616921c1c82b07051f1e414838281d31f2407447a18f8e03a2002c7a100091e663cc8004a09b18a436150358366447a819c5e1215140be0319120866b11a419a4311883a0c427e8c21121c50876321821c819706d4065477f8ec61dfa3cfc41b0f3d3ede20d90349f3f106c82647df83661f7a07ac1b701e91c1e3b2870684eb085413a44ab883e12aa7a6c1fb1e99073e0d981ce83a306cc0e841d78366075a114c211045110f620d843c8887106c22146a38ece1a8a3bec7630ef9115e20e845685bb085c16e4525884214920f4c1b503d107be0da81ee83cf06d40f347818ec61e027c2c3b91f3d10fe20d843e8877106c21d4e818cfe3a02745c41b20653a262f48fd09d0f133c21f4e85872e0e4419e4e838e6e289a73ec161046a037273dc51b0ad939ce0a280229bef03ac895482d8b4a0e0c41688709bab017c107913f21f643f2424c4731091369633f90249b0b00dc4244d318cf64092447c06b1f09199e32a866690db0fb47db482d90fe20b2421c2df02591f562d4856c8f9b16a489447b9894e1382193c3270745092e436825904951b2e33c87408857422434742978bd61b2a125cd31049611fc69887d51ce601543ea8e73085621b43dc8d310aa2092c3a987591d123a1c745856b0df637dc3e68dd5221a453c73d863b005a0a5c74186530eea1ca23eac24310d91f360c086fb049600a48aa87d501ca1ecc3dd8313115a20c47fe88430f9a223c7428661109239ec6c28e830c6e1b9c3474d858cb236143ba852721b60b7c0824849882618ec888442b90da1ee42a88d31049639f420a866300ae11244258849115a22ac42187b10eb23a1c8aa8dd504961d4c744914f1cf618ec01680810b2610aa592cfcb07f11ee64368d3104961a1c3a987591d123a1c74586fb22ca39cc107866500aa459c6fb832f205e3ff433f8e851cfa126c2768da500da40fc6ea818d22aa1eec3dc883110ea223c40182310daa1a3c31b863b1d0639ec3ba8b2506de436a8b3c24b0ea63a243ac8e8722ca39cc02a818122ce45540408dd5005a453c73d51678496459473986650f761ee4418887510a2200c8828313205e19fc73e8e75882a39d28b2c681065a40ba37ec6fd0b8603cc2925163856a431a8b0c0772029457e07785c2a2bb1b943a050e18a7e43828adc20f054e08c28acc413085508ce1078232a217083c332910aa2af194c6c2486d90da092a3eac05322aa1f5489f51558052454e0c680809ceb155c224486d8ebe39d2433c5a510ce22a44365151813e170a8a7c6fb0e9319643a4514d8d021d028a3c69b0b8542f63dd90bd0d1d450e8458080a27f03940bb81408853159c214513d88b64092740c41d00ea15ac22b4e218cea115620e84548497388474086750496116c20e913d08ab01ac22a513d9a6244f41258e810c9e11d473d513d9c423a0433a824b08b61a523e1c8ab0f8544e600c80e09c4339f41258e8108d2097469847fd8ffa22ac3d8807c904f22fc41383828fab1f5444a87b684973a041258e2104b601d403580771a62013c7398e751bee05fc18c863f1cf600b404087b910ea200c89f463f8cea18fa710ce810496096c12e8e751cfa013c6988197048e39cc4268df700da39f43378d31082a013c04187bb0f7220c443a885110061124890855106263882426c557109944d63258084909b1054337884d22630c64890454f8df61d0a2a5c54b0b52153a84ec063213944a62d3856c8497092c698825d1d01110620d8440909b1bdc22447c58f8a213288fc5e703a11f4645587d08c231844306910b863208ca333c41b008e199a84fc2b307450bde17d82f70745427689786f70d67083c84e46978d2e1aca63ec0e5028131ee312862700451dee15080da8abb1054190855d22421bde894884e8ccf136421f44d789ae13242e1463f8c9e4542214c5610b85092e740824b0851183e0aa81a8866b015c897424b8c22183433383351d12092c739805522161ee443a880304660c6c8a1424b866a3a2412587571ce9109e3ba8790866b18343338611066a39cc02a910b0f661ee445688751086200c119831304b644e473a856b110a37da19ad13d032e020c3d988ad1086084c31a863f0cce19d420e8c7d18f61a542418e7b005a191474386fb0c661a74213874306630cc419a83a2884f18d4307877b0e521c9c1e185270d8e12b4213463f9d06190473d841b0c7e19d489a463f9cfa) (q (ReplayFast.packedGroup 6 0xe8a8f1cf2b23be45d28f0c2c904a609dc83c8e90a3bf45e46bc8de500520adc7518dbf00a2096c795847f09ca1ecc3d890311f02207c15091dd9e7e1034164824f04ee21cc74851db849e3a4284fc65d213d4766241918aa3af1fd410f48438c92210a8e7c5f31ed546ee8bc8d79005a149c23a9158a3731bfc16e51b18d2a46062419180966713ec59951ad808e10f28b1c5692031429e32e804d08851ff641a83fc8fa300b404042b780020adc09fc0df0001038e31486190e5900063fe8f2b0fa245e46bc8055000236443fe8f2b214e3a4431e80271e7e038c3d987b120623e04439821f04ee04fa8a9c02700a201fa88ed1791af246e404140e381c645e46bc80011b2242f6013807ea14f1ff4795875f049e3b1284fc04d08814056446834300fd3cde01386610dd6228e85e807e81c745e46bc87fd08fe3caa000c7fd1e5645e46bc847f22f235e400080511b7e0154751804f22c500068dd87fd1e56038c748863d000245e46bc80810f661ec48188f8110e6087c13b8f3f027e1f467518639848645d209fcf370ffa3cac330881f04660a841a682c9081a3b12071c00122f235e40718dbf00a201fc07186391b7d038e84f8de5008a084400088a31e1610743fe8f2b22f235e404d80710046038c85181d9235a405404087b11f021f44853855102b204fc70a5015a2f235e402980551c2a3a8c0ac9014a13f228c7859153213e36fa853c07101b640641508683214d427e022841d042201c404d802301da33bc67690a301b60fc488e909ea2a745e46bc8051000201fc31cd1791af201443fe8f2b1e6e1ec47c082411d460a9c40f428f832e020a000c8a31e1645e46bc802d1de600ac748865d22a63c7c00087fd1e563cdc2758dbf013601c406d82a1051e22247c0881f23b10a3e8bc8d79005237940168ef300563a444518f0b0cba454c78f8f3709d636fc04d8071207603b406d90a307e21ff479586eb004a19846778ced0d1e18e479d8543060a1cac11483cb051e0e8a8a9c481239d228e4518025008e01140218ef31d22454c6f251a582ea02028a9d1791af2015c8d2834322a546963fe8f2b1e7e18ec40187f9006e21cc7628277081a0b2412182a1214f207c75148a39e6e469479b87fd1e5619848bc8d79013646c478f91d723b600ac01680291d223bcc6f284cf214e228c036869d1c29476e73291d7013645e46bc80571e6e1ff4795866103261a740408e150f6201b406d877b23b30ad475151d7a3623c7c8bc8d7900ae21443dd807f0ffa3cac8bc8d79005600b40148e911de6379432e84cf0886150c8b951d58c9e12348e751d3809642228e7c04710fd472e25f885710d140de03b9036a3930bac8e447fd9e6e45e46bc91c10ffa3644013825b048e3b1475186692396116c8e78dbf054e08c4401834300fa13b40bf8f0b1c2a474603a87faa39f45e46bc91cf1e1646bc23d8f1ea39f45e42348d78a397091c75191791af21ff46c880272382472a8e6c64920f9472e79b866922f235e403f87b11f021b6411851af8cea46ba8e4c647043d471e8dc8080a0cb192483251c5894a1a8a8e1c2d3067d47068bc8d7900aa46fe1238ea2a37b19a411851bba2f235e48dcc1931cc91ff612d8ec5236e3cdc1238ea30cd245e46bc805504a63a4412d8ec50ffa08c48cf82a1054e38548dc8dbe8ffb45e46bc802b0ff946e603690c6a36f45e46bc81911cc946d63348055054e01fc8d9d091046146c62738f36a35f121c18851ada2f206346bc51aba2f235e423284611e3e46a66e68ef2a34f120c21f51a589da36fa8d1d1791af205e473251a180ca026c3bd4037806e0ba410f519f80be0c64119519d85a60fb419f519b8b4e15c28ccc11d1ed1465e0a480f4a32b176c2a391938b62180a8c8c8470f46087a8c7c52f22b145162b19144a31b155c2318448a31719c434a5189a1721e128c3c40d1e7d461610f8e90a30740c41a6821ea30313a4785517f895a14328bec75f1e5545e612e91791e5545ee08a83c50bd6100a8bcc25922e945de15d90c6a2eb1d7c76248438072456410f8527108545ce3ac8f3a903f199411842e38f661ec48188f81043e41e41188233075e0b8c13283db0f8e207c19244e580aa455226fc4df0b561392895cf810ef640bc00c912a8ef719bc0318f810ef608c233ec2bd0cfa08fa73ac52705be04aa34ec0611ce90a461d182910d3a45a28aec55722b945c61698306a2df09c4319516d8a86110a8b5c6210d8145a604e8274a2cf16c42a35071896641c28aec183142d442e02f910aa29f20ac3eb513f8bb6151a898c5990afe285a896c5dd09b544ae189816aa253044407a4fbd80663ef2890c041223f193c21f4ae783b62b9a889c3bf0805444616a80f4a21b19cc89350ff953204f456550fd8bd6074287dd12d0891438e2d986028fdb1fb42d250d3887e10f432c8548a16317c40f450af81321e72844c5431f2d41be0358452917f01ac45f506b894e029a63bcc7718f2170a7f2c3ed1fc9419625a907ca09718ec34746f78dee40ba7f0c64b0d293ef625a90709e8b195421f4e8787da0cf2719d0030d9538b61f787f18be23daa3e0c099037a00bc058820b0fe21f026c2c5e103a11f3e2ee8606800b1f3c00244578d06115a45fc67508ad1bf67e286fc91671a0485748ad80aa43fa455c21121a5) (ReplayFast.packedGroup 6 0x99429f452b816601b48d18e1484ff45e46bc8f2b02863c2c235866300ae02cc2958d910c723a8c13f87f30ff23e0483d8343205e1124041855102e204e48958e148a5702cc8bb8000828702cc0008071028614aa33ec5f303d518468bc91c71af1050e000867b016601c489e91791af200ac0a187f90686020c8db8ec504863a8c147c05500fd050e00080b30cf601c489e91791af209fc75182431d8a050c3db828e8287090c76280b3000201c433e8313057619ec80c855122f235e473e80dd21f238540ec805302fe050a13fcf2b22f235e4015887304f209fc31e821f000202cc06686cd19d601547ea853f8cca015440f8233059a0f6c1c1452ba2ee36421c1c7c7101e0ab215cc66f0056015403f87b30f6222f48188f8120f641f48ac9079043e40bc11884490942145c29583af059a0f6c132882c856f01c46984209805a065c103d14322310816014915521162122059c20523b645e46bc80b31de600b41c18dbf00a201fc3d988bd040a379415c87bd20fa4564732819b1c2a076c0b89031056e3a8c675907904121ed43f782d10b1602bc10342b9840a0e0c8bc8d791b7e01440598ef3005a01fc3d88f81056e3a8c15c8233062614fc795863b0c22461c1b94611840a0e0c8bc8d791b7e01440598ef3005a01fc3d990311bca0b7c17f91848a7f096c10242b9840a0adc75186650413096c7954205870645e46bc8dbf00a202cc779802d00fe1ec47c087b320620adc751820504120c4c119822f0c1a19943a4420984120ae429f86e51ed61b946f280eb070645e46bc8dbf00a202cc779802d00fe1ec47c082b71d4600042f9816b00ea3c2c33782310542037a29fc2b91d8a05c473287a1070645e46bc8dbf00a202cc779802d00fe1ed43f787b3117a446479d87bd22b2379407591bb0c2214fc2c5835104151e861c191791af236fc02880b31de600b403f87b30f7a081476287b11f0240c415b8ea3045e1d7c3a4c2a123c23caa15cd17903523b1415b8ea31c2a0c648bc8d7902fe08246df8e6503ce2b9a104cec522f235e415b8ea3057239940c887a10412385418c8a0c84130ae48bc8d791d8a39940c887a10dca28340ec8205070636fc02880b31de600b403f87b50fde1d241a882088f4300041f680de857345e40d48171040a3b141c191791af236fc02880b31de600b403f87b50fde1ec47c087b3117a379415b8ea3000203ac73291191e761ef430891bb0e9214fc10381d905721e8418982330ebe197c79586dd0c9a2016314872c8a7f37940dd853f025d1e8600082b907e51d262fa87951e7d0816000820507d2037a372cde501d60e0c8bc8d791b7e01440598ef3005a01fc3d8907b056e3a8c0b2816900ea1544785866f089118463de838322f235e46df805101663bcc016807f0f6640c43728de4840b45e46bc8ec51cca06441fa83831b7e01440598ef3005a01fc3da87ef0f6640c445e8de50c22081407585f5041606ec88c8f3b0f7a46ec29f812f0dcb0b7c3a4453fa2f235e40598ef3005a0e0c6df805100fe1ecc45e907d2062379402480431d2236440579078840b45e46bc8ec51cca06441fa83831b7e01440598ef3005a01fc3da87ef0dca14fc0dd8205058a033c50446e58c2245e46bc8ec5070636fc02880b31de600b403f87b3117a1ef48ac87a10dc91ef60598ef30c9218ec8f38e908f4345e46bc80b31de600b41c18dbf00a201fc3d988bd22323cec8188de50b160d345438749843e0c1474846e58b1615ec54b8155159118467328ec5056e3a8c6df8e150682079c18c81db147d14fe1c191791af236fc02880b31de600b403f87b3206222f46f2853f00923a4432491591cea087a29fc38322f235e46df805101663bcc016807f0f6e20943d99031117a379415b8ea30a7e0b7c3088e1501d641a442185271d22456418286451e7518460bf831906b914fe1c191791af236fc02880b31de600b403f87b11f021ecc45e8de5056e3a8c0958fa30a4e38543089158870745e46bc80b308ea3bca168c63d0056199402887b30f6240c47c08873043e207c11982cd075e0a8c1528827100a0a1a059c0b31b220b441c18f2a85a345e46bc847f223a14fc1688f2a8a7f02cc6c883839b7e000432791d51e3e13a48ec8f0a85a31ec47c08de5056e3a8c8bc8d791b7e0144000881f05421d7c3ac83831d8902ce6f2804b01663cac168908922e50b460598f2b08b61d7c1688ec487073cec3a486230dc90b4615b8ea322f235e46df805101663cac33291530f623e0411882a10f6640c401391dc816736fc059848d22f902ce6f291791af214fc7858469056e3a8c33784150c9e36fc04c8027009603dc107805119d610fc25691530f661ec43de879d1f0241ec05980b1046240bc34e8449076a0a8c15282d10aa61e841c1453f8c9e379400086710096120c22085390a7e16cc3fd845100ea15c229fcde50c9e012c24184410a7e469c0008671015233bc67684e121c211442f78510a30300a423a918ea2fb460478f4de59bca477c7628dbf22fa3c7c8f191791af200a4028818b00fa1ecc81880010ce2094c74882e9043e18d432491b11de545f66f291791af2477c762818b005236fc028807d235245f474851e784a63caa8bec25322f946a63d9903122f235e4014800105d241b410f8f2b0c9219c48d451e5880e)))) (q (q (ReplayFast.packedGroup 6 0x1db239ccb4b17322ed45e882cd07ba2f745ef86ad076e17841a381b10e2241cc45788b5116e209c40d889b04c6099417a90e7174e03dc27c84030de60e143668b53019a1ce45ed92698bde499e3c8860496a7090c15f4b4b96a62ed45ef8bd1169649962ec886296a707cc1eb8b97167e2d4c5a28b559f7e2d5285bcd350e6e42da90fd21f1555498e51581f31539497e388871517e93ea67d48ab2a48b177c9224f778db23ddc3c5522f8b96404a8d8c52301e93ea69178a431f5246c41df81d31562162c5564fa9a3be290c9178a591f52497c35683b724c60efc0e985e10806045489c92090ed9498e9178fa924be477c5218a59145649869048fbaa4bf2ad492dc3c10f1a1d227d4ca8f0da23ea492d525d87823d4a92dc2c514d9496646092529f53290c8ef8a5924b23ea491b8aaea4b30f942f792590f1a494c55a88c10d5a0edc4588b790ee213e42e28602a4b3181430485e10bbe13e45158ff5156948de1f2873b246d495e1dd836d081d49564629204a4a70f943c4525187ce0e8a927cf5d249b0f847b7524b8da23d6c7b85249822a073a923c6ab2483141c5bc4815819e0ab440a84f2a34703dc8d152318f1a1df47a988058ca62014362522f9486477c559922f142207e45589231248149163c68f52a46317841df8a590d5a48c43c68ab4a48348bc8ef8a43156628440fc8ab10f7a0efc2f08a592482491455a83b724123bcc3b68aad0e223a8c53f52458f1a3d4c2698608a48329645559241156a490e3c6913ca4830edc2ea923fa4121dc291ec5d50ee148ee39b82cd21721e1a917d22f148548e60ed8e16a46f04f43c592359ebe078a919c7371c39204e40982aca4631a943568f53156948be50881f11455204e3f58812a45b176c677522b8e2241ca914c65b0cae1e02913c265050d48961e68f52a4471ab490d50598baa4162910c3cd03a5487e3588fb2a43b17bc303521b87b247c290cc3fb10663d748e05215a42a22ba90bc833242b3d747b8521384764342908c735241f0f643c3520d91763b128efd1df1485482e1f291c09fe30f9439a8ff11d89482645792079eba48161f28f70a407088c18352018caa11028ffc829117147f60fd8ab0a3f71ccc0998340a3f30eb47e4876ea3ef0b3438b87e6a3eb1aac1fd91f39f621dc28f8c6d116f147be2dc84e0a3db22fc25d50b58e760c9485a8786a3d7128425d51e98bc21f7c2018043016a041c01151bb859a1f9e1d991ba8e730f7409e873903c60c9441087e6a3cf196421f51e38bc2100a8f0cf5d1a2539d639b87871cea1d828efc2c7153a07cc59c81fb1456409c558879b0bc22ab42bd8aaf23bb17bc5a3c50d0c052c5658a8b4706c62d128edc51f01e9471e7e4911ca3831cd43c351bf819e078a8ddc2f5103622d43b751b786e2021c0d451b1956207d451551ab894617b414d8f52a353146c2b751a38e120c2a8c3c7350e6e2f5a8c2c737151d45f625084f2a2f3438c270517581ee0c328b9c11d0615450e3698b78904b186c412513d8a1a182289cc70f0e222f0283fcd350e1e2304458907ea23b1744809500f91621c3c3b54b79a01e1e223f4c7e909e52ce652181f714212c5659c8b1503fa07cc5754b15962a07c45bc50898be23e6a5b2c3e307ca2d926f2c6d11bc9421e1f287871ebe07827b6c67f08a1217e42f84ee9e7f12847854f3b8db21e22795c7351fe13c7e07c81c49e171e2442f84f29de71744387876e9de322dc42b84bf894212fa762c70f1f093a8e09184029d231cdc7a04e7d9fd61dba73ac7a7118539967f58d34906320c44634e159052231a6fdc6d90f15379636c8ba89b7f17848894d918e761e1a6bccf5d1a6b0f7c689c7370f0d343e2d8854499df17bc3024ceb8bb61812431c3df0e6e3fc48094815902a218a573c67f08a922fe41888b890cb12ac2e148498a921514421c04b1e89209631486c0901f04cc399833e8f7b17843d747b78bc207523d0c07508a51d261f38367081d0c9e1f68327057d01863a487a100c6018468747a18e9234d402f8d128e93014c02a80571bf51bf602a84690cde020484384488dcb066486646119412033c502448b891622fa15ec64d0c9e3bc20e6c7f50105050e2d4853b0df902ce021812f036607342e14001800202cc0a1813f056e3c2c15e866f237d0af615e8e1507070004059813f056e3c2c0a1824704b61d247518ec50f623e0443a42bd8f42184415e8001016604fc15b8f0b0dca050c06686cd19d601b43a487b30f6240c47c09079043e0ebc123825b22ee3a8c7628d91205e08c41708279062e0e0a3a4c74922391e8609f8001028619c431a86948e930004059813f056e3c2c0a18671235518467488001027e050c328918a8aeb01b47b6413f88b61b9409f8611057b050c8bc8d790056094c748413f828615d42418f0b0f623e0409f86e50166000415082bd1d461b7e33782308a6b20ac43285348aeb050c349845b000219c405991791af23bcc01682bb04b6094c7628e910c921b7c31487490f6622f481891592392087c29385751e751d2637291791af246dc04046e5a382050a295c0ed05b9050e79591750286476a13fc06d227205ba0a1cf2b0166033400086cd22f235e4675802b02863c2c02b846b04fe01bc75186390a56020231cc63d00561ecc3d890311f0221cc10f881f075e) (ReplayFast.packedGroup 6 0xa3c94d422f808e08ba147c09119aa11ac22f8c13196e00ec117c4cf214904fe02180c081c3024466a825d182640b466381b518c211a43334091857630cc15e822f0122309402380e1090a01ac96540e181223094117804708360aec619813f190206b4609802b00a203843e18c93051e01fc168863f19ad038615d80e08f8706dc0dc821300ee008a117c4f90b5e170426d8cb7057630cc09f8c810122309411790a504ee00ec609847100a2192401c8383a11a41e215dc3830575184e9589078857706d430982bb01b9184e66384e719c90e0e0488c2509f208bc0dc81b500e20b0406b422f8b8206cc2d781b9018e030402384da827f02446128045036606e414980c081c30af46194091812230cc1c1813f01c2324a09fc22f027e11961298cd6827f04fc609802700aa01fc3d988bd045e024461984f90b8216bc05484e1036e06e43438fbd196e40ec7458071093508be09f8c13004e02440d68c81045e335c23e863d08ca324c02a8f370c7201fa232c0911866038615a80e0845f08bc13fc247192508be640822f196e09fc1c1c13f051f11ec609427f827e304c02a8027012230cc0da807f0f623e0483d929b036a120c663866f205e463422482310626312c2a882a104fd08be09f8c13004e11c48328847048e1eec1478c92827f02449638c32812313e42e085af015213840db81b9027e304c27584e919ca331c20e867b00d608bc8128cb7096a02444838022845f01ac02092b9090a187c21f413f8706328409f8027036e06cc1178241048e454c6408cd70f6618f445e9031043e41948e4906d05be32dc6748c3f0096150c0974383848604fa15ec4e9198d04fe1179153212204fa117c46508fa11c46638cd70c7e32da09fc09900a2324c2758ce5027e312c107802722a61ecc3d888bd206204ec2748cc7045e08cc882861319ae1e74072825b187e328415e825319010af627c85c10b5e02a42709065239232dc15e804b234d08be1508313064244941c1413f992604fc27c85b70b5e06d40678c610c0617e4525413f80a213ac67284e9198e01d422c867b204a04fc22d866d2366454a09dc20f0f863e04118822f01a2184c09d8798a59731ec81252c98c6e1a3a070c1b9036a01bc07052c780ca1a2a962c5d907721dc2961cf6507f94b0623e863d1e6d20e64048838a51f176494741059a6a3d7c8304005800a041295fc1810aae1bf295ec1b3036a235c46e81f311f9330e95e847319854af665784671965330e22e8cc2a54b1954020848f25494aee01e812ea2931a648a452b9836e06e420d804100454ade5558a2b015e296295ac18b05d22c3280fd01f0d854ace7a8920710ed4ac67ca8230a3bf01248ef52af922e15e448852ad8caa133404252ab80ae1122954c305025d4a9e32a92a4865b0cb43a150cf836e06e431790cea54b133421f52a380ae4a860cb808098f706dc0dc8c7aa53f1fd403e41cd839a087294ec1b52537199c63052998686020a94bc6711b9931f6029817518f94a561eb83fc90e317941e38870a52702bc0e352918caa194c2a2528f9f9a1dc2946c7670d3e170a945c5e70146026c2e1838d03a94a262e68f1ea50f128c0218bb4a50b08041018a02a50705640af8022a50306bc2e687c8a4ff146c2a351df860a477a93ec41b083e136a93dc5c9097d1c8638d87210c6549e61f785f324ef05840f552758c46185c3965273893a125c33a9018a4e30fbc0a681e6a4df17cc0a781e8a4db17cc0a781ea913f227c2fd526b8cb2474c2209263817a075a924c5b90b6615c291aca2903ea290259cc47108de35ca58acee91aaa11f47774667962a199c59c4fad87520f5c7d683faa3fb0f343be4fa987ca48d2333cfa91486199c8fe8a9ca44b17b49124bb58bda2ed2883d107060d487e1d49226a3bf196c1144b558bda2d527e8c11720693efe1e292488ccf3ea43338a9c9cef08d41a04bd987021432333ca431f52199c931483da3fe1dc239cc1170a8d199e333857b14860f5c39c8787107a2322447c153035120f65ec83a706ae20f239cc7390e661cdc5578a8f02aa15cc0d4888f0681199e8ef8a4303621ce41eb8bd9074e0d5c5d385e114b22ab40e98117079a06ac0d281d1156a00ec03386671f8602dc90f466794b2147c0a481470a8e2abc3a28a8f0cce3f4439a8e77247609ec0004bdd8d5e2f6e27e921a97b32e9c53f4bd58f5a16925e8c8b11d891ce65218fa90e72498c5d3c5e11f552d5608a8bb48e733ea452191df0e722d5454e83d70bbe43cc1a38a59155e0ea490c4b998e6a145c25085cf1c2a1e1a5aaca9d1732498c35283d70bbe0f342518bb50f022d5407b8709174e2e545e386af177d2e9e1a383a707f620cc41a8f5d10320bd41668ba71ee22e825d3cbd10d5e2e9a5e8c36917a92e665cc8a9c976b0f342014b9989f22e641d383d7068e0fec4198f5d0f121e1c39b86d1174f0da45ec4b99a4362f1a5a5c3cd1696128a5aac3811697134c3bf4b3f819e1b6415647398e722c567d48a9c8e731ce455948b587f6206e7aa87868e73477c5cb8a4307ae07cc39c8313068e3ea440d8b1516aa2cfa40dcab5172e0fec41a88b114b217845cb86ad10361dc43b681170baa1c240e890e70a96133c55547399f52290c8ef873907ae2e5c5598a7f14b23efc55a481b8d5a0fec41a88b12272)) (q (ReplayFast.packedGroup 6 0x3e5410f51f18e0218ca8f4c42f09b547660508274a39b10bc2a551b38246075a649c5e71925147628e8544a3571eb41fe51a79f0a03dc384854aa3471eb41ff518f87de0e8a8c6c809243d45b613686a29d470f147515165827a077a8b1c5b909b54576355923ca2ab04742a5467d87e219f28a1c397053d450608a83c503ad44961e28402a2470f8c8a141438b72050a73ac3df1ce91a2e22f868aa2431994964510983664a2a882c055254143ee23492a2840b11cc102488580aa221214bc009052d22ae02588aa984b19646124f6f87c63dba852c64f23b1426e28d8738a11b13ec93d507583fe4a22839c3cb23553c7e1d88f1e89cb11fc27250658062419281dc0472245405e1da8cc69b230f7c6c8469d87721a727e4c03923991b7e03186de8eef11d43bb4fc38cf6458a372c0670dc93a8e2f38ea29f7b0fac3f84fb3875a3eca79bcfc920e53b363a98ecc90d706cc43541ed836a07b2309c3bf03a50be617c8612895f19642574e2187824912676c5ed23f933a6248912088af01dc22b4cd787ca3d8c7ae8cd699cb0fac9364cd798f6077c39981330ae133562e485070bf5331e2eb9292996f17c43024ca18a0647c2649c40303aa026c8114c818242075a63dc3e50f0d31861dc85d90fb222c40e291a31f09312e2e880fb0772071261fc3c7023a1c8c1854c33846a4342612c43b0bd649aa18ecf631eba077c18e878698270f248f4487f86b61002017c3c503a5001604c802f0009207e09b81de8f870f648a147bf829a0fbc19d47b59ed6199a3bfc3ad1de51a762ec81c689ab1afc3bf44c7898e13542e1468b805a18ec331868b01021ecc3d888bd20f645642bd92aa8d17198c016863b0b26161c87d91588c2703b48dc452980aa207a257c04b22d911962488e20885700e4324915885a3194c8a042cf83e207e451942bd85be1caa15cc00720490a3e215823084ff315422e8c5884f300e4324907884ab005c84d422f891a4a9a0eec037031644243fc40378c9200da0e0c1c1141603ec51241c1820203f450141bf918e34d20d6c63b20f903a680b877081cf10343c840e18f2a1df2058c1550349024683a8a02809f02c40488cd5009e304c2448cc70926335c331845b036e06d4070884120f61a743a98c4b19da1d7c0338ca1065e06740b240e18162024466a804f1826124c66b80e1196e06fc64086490072116c0db81b322b2463c2938c3f007a04a40cf80e6809f02c403d804f01c212646638cb7037e3204324845b035a0ae413f40ada1164552027c0e1196e06fc64080390162116c02780ad0102064c63040ad809e070461f81bf1902024466a80b1090e335c0708cb70c9200e4106841308b60e842e081b7035a06cc2db85bd036a1ecc45e903122b241f410f88730a4e173c29482df075e04bc0598007184a09e425780af015a1e74167868b1866287c0ee80e90b4907760ee882c8383024466a80b1090e335c0708cb708b60814027c04f00a20af20dfc0e1196e02c422d809119aa06fc01f8049182630fc0e08cc7090e335c0c6883f108e1eec04141c1837e02c401f844501c2094c24c41bf88ca06fc609825501cd06fe0708cb70c760844058845b036e06cc0dc802d037e331c20e8023009e01d41028c4b187e060404087b3117a45643bb8527255233a20dfc0e100f61a1c0588445093103860488cd50c26024466a80b1091e304c0df8c3f031a038464081b9036e40ec0138481198e015c2468cd70cc6116c0da80810f623e0483d92ab0d3a15446258073192640bc189824f035605a20dfc0e1190201340488cd50162123466b81b703661d64674813b8a864aa2070c09119aa02c42478c13004e038461f804b01223354058848f1826009c2468cd702761d64674413b81c230fc0488cd50162123466b81b70366150c097830101cf1d7c65040e181223354058848f1826123466b863d0902331c02b866308b606b48aa87b10eb21d7c3a9907b19d2328467692ab0d3a15441719165192502c6058929d01c230cc0388065051d038694e80b101c2312c0338075051d03860708cb70162001c0488cd501ce04ec609802b004e3204612865d10fd04ee058806b198e039c09980e1196e024466a85b70b7a08bc61280870062320412a8ca10ade4572073c2d11926083c0708cb70162013c0488cd5035a0e2c0d985af036a08bc612809918c2076c46d8a1f037e06f40e08c3f23a61e0452787bf010e304c3da87b30f621e7409d80e7054a0a8c41788bb0ee11efe0da817d14091ed6058804f030201f2309c22f18490b4694e80b100ee01a4147ccc708d2304a070c1b52536038423a8c1281c302c4035845d198d02c60708cd7016232dc239929c8163038466b81b70372106c05880230d160a3c6988cc708ce3f0a147cc330426324c1ce8393051d0af63458c32851f339415f82a711cd02c61478c25037206dc81d8c81006201040258c13187e0af4256868b186602640288c61030a06f403e80b10f7e1ed215ec04118260e74147838b037206dc81d829f184a038466b81b308fe4ada147c0e119ae024466a81b5045e32dc147803b182611dc94d428f81c2335c0488cd5051e331c6988ce50cc210741178cb70c7606dc0d981b918f603043e18023062209dc64982111866320402d82a70072184a15dcf9520f10a3e0708cd7036a) (q (ReplayFast.packedGroup 6 0x1db29f6c3a705e94fae3568fb2a7d320cc95041d1817a07429f3d28701a94f9614d82c8a7c70e9c1ff53e1875a1dc29efc04721854f762a786fb2739420633f9080a7b71cac73753d984ca0ebc3e353d78baa404a3b6c7110ed94c3e166834b261d4d5e07b82f4a5d30f949ab91c09f9f2ed4943812c98670fb411a83e518664ba419e436587ce0d9420744d5879613527dac3b11f9d0bbe1778fb4a7ab226c98d53cb8bc6138c9e584e0a7a7196439646e387621b8c9d053d18036005406b53cf8d121bd29e6c0190026036a9e5c42f0a214d0e1a5832498031c5460046ff8dfe1ca2382c7050a460b725e9cfcb21692eee5e9934317752f4e1ab834d17a549ae1f2926aa7930b6c19e42f3859a0bca7ecc3d91fb14f1e2448094a78b144472c53c3a4da1d129e0c0190016030a9dfc7170ba203f43f353bd874e42d29ddc3ab07fd40468088832a7470eac9d153b9876645729dbd3a11ffe44729dac355164a3c7a371c1010dc54ece09c8e84a7630b6419f53af8cca08ca172c8af0fae0ec47da82e51f094e4e2ec9392a75b1e8c83c42af855e20ca85ac3d921691c367b18f5d26f6494c066870c84fb09f441353ab88d219bc456532b86a24caa389c45b0a211c3636682be8c2b1c343898614a75319d4319534386a22eca663c3ef26851f7691387dd198d4e9e37d92750e85329606f8ca4a74b08d47f253a387b23f3e7e78835216b0d5c1fe42ed87720bb280fc2d918653a161ef90b486fb194c80f42b185623a12157cf6326f50aae157837d05553cae7958f92a7274e4c7c942ed8fb222c47da82ed1f090bbe1778f84a7430ec42e9810103894e7e16688c11186206441082f502ee0c928b2c3dd22c94e7630b8728a7371ccc90753998fb207129cbc64d0e514e5603280da8dc71b8c17a539391721eac78f53918bb21f9a3b9c5d907721dcc34e538f878e4cf4207538d8da21cd47ae8782a7174d54419538982de068a9c3c3d91ee10a161d48284a6234e0c98880c4a6c70dbc9b153858616012418453838022001c0625381803a003c060431d87be0c743eb537f87ca077a9bec3c70e4617943c0537b87ca07829bcc7371ff54dde21c812520394dd62f184e30b721532808c3d920214a6e31286792536008a834d069264d4dce13780b720d50fe61e983f8a6e309ec3b651758e1245d29b7c51b26db10bc80e536b8ca61b0a3a3c6810e8d1bc644d86f0a6d3019485153678cae1b0a3c5c73b0f1544ee3b3913aa6cb146c2f1842f0a89057631086c282af05740ab8022a6c70b4c979527b8eca49ea81cc5e320714d8600380daa67b4cf4676483990724a82931c5eb078a498a112c6fb200a1c9a08fc3c5023e0892950c3a907fd0a5e75183c5036617ac8bd886b052e4a84892535f8da6339a407c3e51ec63d74407535d860e196c185535b87de0cf28c7c2d3231d204e1328812a6b30edc7795357918e1fac40f53559eba31ea9a9cf5d1edd4d460b09326a69f0f641ff534d9eba3cee1f18f3aa69717cc0f753499f623e129a3c4b31f910ab61f186d305594d162f184daa41b03ec90653438be605840f753418cfe1d0a803c6d3200d204e36a88128ee71f843b9533f8b7616b42a3533d86022ed299dc3c3176a0c0499b53338ba64cca99cc5ed176a0c043c053378bda128c14d8780a66b174c1d5933381f60712909c15124254cc61ed8f8aa65f189431586daa65b0fac20752e98e6604cc974532b8e6e3b42994c3b91f694b9e1f292e724a54c9e169833aa5c70ee42ec92e28ee722ec3b9532583d601b47b553238786047c05d81cea64322bc7ae8d90862b1c9c184416580ce0592151c31505454c7e39b9086a63b19cc3a1520d87723ed43f0920ca6371a3437a53198a4a170a98bc7eb118e31ea8c4c3e51b2204f497342a387b60c6c1519188a62b1fac4638dfaa627019c0b55311801605aa8d1d1a3117506fe3f581bea61f04d419251b38bce46ca986c733261704cc1a2530987fe4c1e4198f5d1e754c162ea84b70ee14a8e07b92a2838703dc0e15303875a1dba860d0c118dd070e05481c2a6030d442008d1390663d741ec8d12a5ff053c0d252fd823a0c3297dc363016135e61ec83511af14be640d83fc850f1a9414352f78cae0c3a41cc839243d08961128306a5eb1c8c8e652f3846a1efa978c3d91af30ff46bc8832a5df011c2a352ed80ca01b40d152eb82a611342b952e998f64b9e7af81de901f31ec40781dea5cb16a42dc84e2a5c71dc47ff869ca5c31d9c13683a29ce720cc1ff414b829639ca949c3ad25260ffa953c0bf254d4b7e352876ca5b7146c87652b18bb20ee496d81c481ab03549585263823e498a96ec219060d4b6e7ff8f848fbb20243ee52d9a18a001c86152d7885e49fa96acf6b01364912969c72706154b46086811f00454b3e7e583fea3d3178c8f452cd87ae0d6c961881ea597007406c52c9a50607aa963c39707120c22958c0d300454aae16b8706a5530b5401151638bc610bc8b185449027417c1f08812a54f17ac0eb52a38e120c3a950c10d00454a7625284a704e94a6e13782bea517100c94581d4a2df3f7c8b783a296e70f5c1e98b72a52720d4458877ea517010c062528983aa100c02190c2a4f70b5c1d15143a2860c3a935d2c320c149160f58f6b00da036a91ec047088547f600c816a9f2b) (ReplayFast.packedGroup 6 0x3b9a688c17d1a214b267a78201259d4a6e2f184e2a28f176c2a251438b7216ac2a24ef58bde46a257ecef51e792b8e5958afd015e2b8a216c5e30a890886110842c8f4b00e48e487a508593bd62968ef4a1ef0eeca36840ea1df0fac9644f37874e1ab479b477d8f1a1df27b4c5db1ed13ae61e1822322853a7694886c10ece451a40bc2cd27650abe157840089e70b4c1b19172827f173409f8a2907b213cc3528ca1146913ce2e6813f1452171c517946126fa28941d38357146a28a41ec8fe8827f17342e38a2f1d3a146c09f87330e6e289c2798a1f02c243ba279c5cd1d3a28d4368813f0e6e289c39994910b3e481446287a909de1114a468572827f173451a8fa7118e1fac46287a90b9a171c5178e9d0a365184a2d8a350b8a0f04903813f29221d8c46988d70b3e17d428886d109de13cc217936d088a03342a287190bee16645018ce50236042c50f881721ee417c0998a230ae615bc1f485b722de19cc340929b0112126274ec5cd291514761a483fa827f17342e38a2f28c2516c2e28e9d14523ae4a49842f027e1474338867b092914762e68a350da252442fb8e52827f28bc21783c1240e234c46b813f0d6e1dd428e8632a9271734791c59514553ae6a3083c10b9a28d4a4885c7145e234c46b945b0b8a49743be86b720ba3ae4515868d1e3619c47914eb98b9a516ca4894610b8e28bc46b88d3078217143be925d0d6e41743488eb90ebe3c6a75cd4911d7217341b88fd58b32280a74ec5cd146a52442e38a2f28c2516c1fa949309aa21c451283571d720b241218259049e096c1508e9d1ade092c78d8055005614a43468fd4a9270fd498cc5f50f293d2633a8450827f4c6426f8f490b72129c82e854d1d1204fa85ac735074e404485a54918b9a140c51a548f874e0d5c90c51c58d6e4712903c6bb0e3e1e0240bc59f0a06205c511905f0daa033c3f448178b8e28bc28d945b0b2a28ac9b685991406518497a85c5085e15143848a2501ee0b2c9038817058a28a41ab93eca91b231c3f583e503b204cc0ef82cf02aa522e2bf8a30a173099485c8f6ea9130ec40e241e387ca078a99bc3cb266d4bd608e92f48e73179c39c468b80ae1a2a87dc02b21f551ee0fb947aa82b0f74a0a501f86d2407aa43c3bf265952162ed8cb6a0eb0ec483a4fc380ea3f0aa41c02b04950b8e01a82e2a463177c918512b80da44aa41ec3ad107948ee1ef923a81d3172c07451978756465aa40c30923a60c1aa3fc3b70edd071e1da81c68193004400380c8a32f2c940e3496f8212465a4b1c9630e1e25baa3ec65908853ffe7ff9058a8f70f5c40f407380e64332a3cd05914ad0fce1f983a2a8ef12bc96354758d0618ca91ec4d9247909ce13986a2a8e70eac82b54718b7216ac2a4546f878e1e02a36c38f070a0c22a35c3d920ad51a600c800b018903be0778128a8cf17b43c0546587b2413aa31c0a1074551862e585cd146d46ce1e291b2859f17d4167545d8b2a5172894c51f2251517e28f816ea8bb1664508545b8b9a1724516545983fe235a8c7c1b5231d515e9688402a8ab108431786250e8615daa29c3ab038d4d3e1d6934ea32f148c8cb54518b2a2562a27c5c90b8e2adaa0ec155264d446ea0e8a388d93194c88d86c8a89b19343288308a89704cc2b754498c9e1102a23c3c726715116a228b190b022f8aa22c58d0af22c6aa21c3d9234551068538308859f0b3c50281ff143d0b3e16781f5140550fe2e485c713cd50f61e387210f014c662f484da85af0b541cd82d7263150ee2a385490e4a10faa1cc36f023a3d2a894c2d52251465e16a9196a86f172c2e48abea86b2a741008a2aa8671f6480b5431895e0c22a17c655087548f632a923ca20f0f0c8834b4187560ea41d68b40965b16642bf858b165950b60cc81eaa50b4a1451481ff141d50ae2bf858b17c550a60a7856ea46b48d410081fb143d45968b28a8ca7bf4f7c2a352a9878a06cc7ef92a90745509e2c58595155950962bf94238b162b02a10c6230c2e1c9a18ac211042e0c528d1c3ad23464c0a18ac6310c3e0c527e6c77f075a3f32a0fc8b120b11f8e2fd87e303c1506e2cc941aa83b4164527535da6ba07e41018a40a837162c58c535d940a07ec50752d386161bec9ae92d2a8330ea41d68a64a3fb00448fe54178026001c0975415827a078a7e5d0171f964a8290cc3d92431489e317861d0e59201e91388071edd49ae0fb926a8fbb02bc35787dc8de31bc446254138bca41743be46e38e2a1b8aa08cf6f1fd645729c8c7112721503e28d8cd6a81b3fac3b853578e124d5a9ecc2cd27b105460a8823b068130060e9872c979f196c3944bcb979630045e74bcb8e222f2a84dc5e72135077601681dca7a3179c0ea40d7a7a2035c319540b80da059aa04c0bb0226073a199c32f06e503c619980f0a6c300249b054078012001c06c51f19f8a47c42e140d784aa007406b40f181e20b7638182dca7cf2ed408393e724e150162f28544a8070ea47f45401819a49c2983d30707f507462f5811303a1407e0a3901ea7ff3e446c853fd8da23cfa9fdc3ad069244747bacfb1114d0aae7ba82aaa7f3399488e53f7a6423eea9fac13d1d094b262f992c8a54f0f2495353f3874e3d62640c5e7079202ec640478b87be1e2a9f8c5f322292f2e3878bcaa7df02a4251476d8d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x1dce1ec83fc896f1dcc27c841b083a125424b809304be095c48f84f903761da4315861d0042003c317801d228e04a4393830d1b021b0406184b713ce4edc4d04d818bba49f225bd2e30836360425b8e3e9b03106c6c047738ee6162c488477389f21dcca55c4fb0a0627aa8d3c7d91162469c99452e3896a12cc97145338fb222c499485331f09451e20d84210bb6451c2a394a58e1203dc9585147883610848a3527d883e106c93e84dd0d4a02a497154a18a5a14bc95854758836390a3b9c41f083610842f18545268a137438486a501521dca9e1c6170c421b129d4c05108fa01fa1c1c05700560e0a9b3c63d0d1d4d0639184f2a5330edc35685cb0ee1313684493c28c8319046264deda53237b42ac8e4aa533155c2aa8df2a51f151c8f38548a34b469472784671c89469623c84631c8d1df62ef877c90fb19fc43e514d8aae313a887c3810c0941f66568c1b8ebe338a605c67b20f9300e2da85bb0ada300c60d8c0b063615545eb507da0fa337286fc75f194542661dc928ea12712148374ca78ce219cc6798757194d039e3b180e6851f01541474c4d80663132840c6730ab941f63ae8c9ea02b52446374cbf8eca0cb6340832c988f1d8c3c749f98da227e2622c92d0d56242a604cc1108d23312030c0611816117c6044c3ba6ba286455281f7149530b69428a19154a07f451948ab88f2118c66246f7a922317a33dc75f0eb232a232fc7670eca1074a3a40038482000a32dc7652299000e1278002840f1d949a0413b8c7611dc8a5402580e2036a001c2530276081c00187670eca0844012865f083a18cc32d8cdd0cf615ac3a0467b8ea2337a32fc25302760094a528c9104a23314230867b0abb1d943a087430aa20c4c31b40258aba04ec1298c9100aa081c001865f0c4a185c33d867f0cf2331466d80250e8a0c4c119880306861bdc6118027198a11a403f46f799b63314022829304521bdc2768c308def0a4c022838d0b5a0844036809b28ae437a012c551032e1bf42768025005a009c0148c31196a308c61e806d052622ac86f467b8276094c103865d8eae337a31bc6f7212d157609d825104a6304214ac7670eca10749d44227808a0a4c861413b8ebe081a026c04d0275081e1288c051916089c64d94a5040e327433a867b193e329c32e94a50cea327c14a888d068611fc041846b8326314a14ad4a50cea327c23f846a840f081c1298c9e840f089c64d94a50cbe09446028c8b00060a54103446ba24218da103c46b0ece1d8c2ae9121040e328a2aec46b00aa22244468f8120f60d0c11884490542154406f8ca709da30b4895817101050a566228ca30dce329c33c94a0844f089c64e8253193e09443458c04844f1d9c3b28211083a089c64f86512751089e645800304a2301414a8cab0cda107423b82270cf6329c2ae904b0cbb1b9c31bcc451945157623b802d00aa4052113c7670eca084431982270ab90a563b2856b0cfe1d02001c251072a0e6c19d8253000630146458c9f188e01543328295195618dc32e8c9b187622341a181810e9530ee3b2904b188a3ff465f8ca28cbb09446028253193e1d943b18759195219741118bce8cbb16d4108841b0b5a1d9c2df83a10cba420464e91df187600a495f463788ee11ac64d8c9d0cfe529214ac251000630146458055188e094c64f910f10060d0c14a847f0e9a32a48ef8c3b005246922aec7650ec61d345e78ca8852b094c0018c9f04a2301414a8ca308fe18dc6458c47221e3e0444487330cca157434787d1197f1b9c6534c4d897241f2001c757000531163b38763040d1f463b39098840f0a549b3400384a60e6c1ca833b04a21d9400182072682306a103c41d0ece16fc1d085b50b5a08441038c91188a325c029817f0cfe4204a52865b191a3254849874a840f081c33f8cdf189a442c0bf8803068611fc041474b88ee1f42103c055083a1d9c3b28211294a18cc32d820729621d2c3b285b50b761d0c2b84207997e312465a8cdd02fe00b410350938f66333645e8776997f11fc342c4751969000e129839b072a0cec1288685294a52d4001406188d611dc658400380c21d9400187431835000e65f8003199932fe3b287431899000e18c817f000621d48858cc480071d94400880321f20d0c00180810aa200b43a58cbe999b1d94a55468584a20184129839b072a0cec32f86851922300c6228c8f192e11ac66687b120f6424a666c17f08d6020a342c25104a61a1433c8cdf18363134666846b221605fc94c88028d0b094c1cd839506761a142da85bb29652e9639a8ba4937b1cd44de455d9916311c64e855d195552d6a5a8c0908d232c2a5ac45d08ea302a98ec765263952ce2b78744a9631d6c67b54afa46a292c55281f3146552b6656875519f952ae3a18c96a95332740318c8aa94f185c3a054a58ece1d94108841b0cba18caa51c75f29431d4c6554461998a32d42308c10a93f427c28590a68efb0f043be549d8cb23da2a4dc12924ae04ba074c5070d5603a2a4cd49915a61ac455e54998d5e1ab455f5497877e073a147c665051d4c561f1931520bd5256369904ea0af0f5c82b4813819e204aa49c3b70d5a03a23f1c5cb0fc552460f58666a91b0d441fc548b8be20fac0f542218c920882a30c5671ed937a617482eb1bd1516e015807ea12f19bc84b52cf85d6) (ReplayFast.packedGroup 6 0x265450089990d5e27ba4acc41f08364a6a208c9590822278a59cc20111f926f639b89bc88c32ce458a406180c211823eec3b50fb94b8e458876aa4fb107420d927c9ff73fec47e52cb8c56187420f841b2702137426f85e90d854af646b81f511b949f60498496a3db0f5c9dd51cf875a45728e3d47b1eca4a528d5c503124d469e2e683ab20ad437e46e81f911a13ffe299892c90f7215c43d4ffb83f623727f9d43310f13f5e27d85fa9de306cc2f58fc49dbf0d7c207495d8b9a17244ae49498b3215fc4a44ec78e523a8c3934e9389fa3bc2729c41d0be6053c93c94549bd307143ec88350ee536d61ab8711075a404c3f388bb06f646aa25fc4fd097d27764ee88329b3b404c9a688ae9b033ec494a4cc9879a1ca2658c3cd03ad15362f3854c86170eec1854caf8e6a3f5c63d4c598766471a614c5f3285130862a58729182f106c2108afd8bca151a4e8c763036617b47e2430b85a60d7c185499785a60d7c1f3833a919704cc39985728e5f3dbc16188ea8db71ccc1c5cf5d1f4d0cd636e935e84ff0cd44cb87630c56189420e8017003a232c06c827f0f1a360495e8c2918b21b6c276872e84ff1c4c4658caf124e13e419a85df0c56187413f838b1ea61a9436282c7243623f213fc713119632bc493801d002e0cd44cb80d909f2177c3b1827f0d0e18ac312841f0842170c36d85ef0da2274457e88fd234e4e1c91288c50d4a191257ec917124e1b444cb88dd04fe18ac30e841d1c421df4362910d058623ac0678db50aaa370a4e8c5df0ec630824cbc5df0ec6107c21089d0866b249c496827f0c56189436d88cb132e18743608c170da22bf42fe8c45066a013c7e24c178bfe1b4457ecc451e710cd600184f90d0e1c4c20e841b0da2332465d8ce719061aac7e4825d10823fec60b907b0669265e4cb88cb883a106c465849704ba09fa465c8cb04fd26962f7856c84ff134413f841d083612544d289270a1623f4485892d075a45744f5c8af13bb3d749c349a5934a249a4e8c1b51ca52696368862b0836107424a86250db6177c3b184f904fe107c210872f257a170c6c085f111fa0f648d38789244a23143528ff28e5f39ac6328d8089a31c4c481427f99621874010800f0c5e09fc30489d113ba17c41f594870c0a103c2ef85db09a20ef41dd949b0e5e24b430e800f0452265420d8afd1d263b1c6f489a493bb274413f860909f2249c46e83e50da22de43528e211889274613f8609132f1c4c657427f8e26107420d878d04fe17741c090a9092a3ffa13fc78d19621c4c315861d083a18bc20d86c1132e12544ee89e313a209fc35586672152176c39389d50e1e3b0c3af8f28932f1e34315861d0d82265c6c08d9d009d265e3c68cb11dbd26564ca89eb0d62265a4cac6ab0d5a26527ffc9e30cce09fa76fc62b0c3a1b046618d9d988a249a661d0df19b132c63898903083a106c12c8498995f142c4814c55859a4fd24f3c5ef0add25ae1f591ce89a318ac30e84d112d51c4e8f68c551dbe106c20e89e7198647b46578467196a36043894caf88b63b7c8f6841b083a32bc6588d9d23da315662a825d1ffd47b6236847308ba3b7c62a845b083a106c12e8cc3198a367477b4edf98aa106c12e8edf08ba119c7774edf883a106c76f84731e0d469e46b81f311b946962f891478bc218127ffc41d08363ffc76a84791da53ffe23384631dc1394e2f885c29c930fc49364e3f8b4e100a6d1c669233d36766c0851098ab106c20e8c5513ce31a6234847f08ea3b52631c45d08ce352a110c0390441316e20d84212809315630e862508b6107462d845d18a9316e30e862508b6106c20e8d4708ce1a546a54c5788e6356262ac4730d2a35624f9c927125a1ab4472496b8bbe1b0213fc5330ed218ac30e827f13e617742f086c112ba25ac35584fd1ca127ce13f8c550c56189485486db18ae18ac31286db083a392427589f31b39315e27484e713e6367a62ac62b0c4a107472286030db617bc72989a11cae15544fc49f3802e4b2a4b1c6d11ca509fe13f89030ed214cc13f89630c56189428589f312ba27ac2f08c210db61b4463349f38ed214cc13f89630a1618ac30e86c113e61aac4934c218c56189436d841d002e107c210801d1b02170c7268e6b0be213b406c8da293e7399c6318d8092c718ac30e800f083600740d98c5512b2258c28580c312ba1b0461084b9009d258e0d985b70c3a18bc39889630e4e31a213fc41d083627cc62d827f18ad316e20e8c5b08be279c62f4c5798ae360420e89e72349360620f84210bfa17fc2e14c5793e6107422e8e4c93e7315c20e841b08c638e2299c533083a106c4f389f31c72119c71e49f38a66117429989e7083a11cc72349e788b6232e312861d0d291c2e16983c324051b3e7ff90168d4f17648f692c48c8b226c37745338c8a14cc4884645a9423602299d1470822247a25bc3f103d5104625b85d90bf638fc4f38d81096e106c43c887b0fb222c4299889b26521a747c292c501ee02a432087090c8a1a94420937513e61a9c4f988cb08221c2c7c386cf279d38fe6c08e3f10f21f64458869d09724b1271fc4b70bb217ea4f3c4b70bb217ec6c0841b10f214cc8d389e69b0312dc62b94750ed21e3a62bcd8128ea106c2fe85ff18ae31547e24d81883638ea4d0c6250c5e1d0225bc4b71205)) (q (ReplayFast.packedGroup 6 0xe3402092a5091633642678c23053e06f41418b3c8cf3331462f800318fe327c1c685b5072a0e6c2dd8c490ade0694a48855708ba091465a833b1922474c18c830919ba0bac5d8463780aa516a315ca3503e2286a312c0e704a91576015852910e60a848204533a83e20d2245c5ad0b76434a15ec21f0a4e0af219fc6750dba0b143c843398ce61d0212ac25519c6096c19c42558c5609546678467067232fc64c855d0c2e0cfc3a28313065e453431b433f84aa333c2458cf508ce000c64486630672154484b8259067e00ac60f448b84aa333c3b285b50b76122c64c88b30c55122e31584670a650cfe0018c890ece1d8c425884f20622234439936704ee1b9c3618cf084ab0cfc67e85b5072a0e6c2dd82551982189462785710ab2115c64c834506422f5c239847519c6122c60f4625867e33f43a991d119c5095619f82550cea1892315c75319f918963128cfc84ab0cfc67e82550c4b1d4c67142558ece1d94327825520490cfe2da83951d02405419f8ce30cfe36943b3876500d6095460f864f08ea330219fc67f067e115460f433f9d02313c19c8003191200ac029818108fe02043d88f81197e081c64c8313275d0ce619c8cad20fa4c743ab8cfc867341f431582130672333c32f8cad000632243128c1f005619343278cf9198247243fc88450eed0ce63158339048e338a19cc4450c561d942da8395073616ec19c88b3067d0ce63158339295918ae1898cad000632243128c1f072a0e6c64c833d06763a04667902f10060d0c87d4625995a097460d461d807a019c0cc80948a6719e42ae44eda4be44e45e444d18a361512264c1d70a8e15240238659099210fa20ed23d27a61e0213fd44504fd106e005910088231bec9e4427f97ca2fac2be8b1c80430454901400f84fe247c29984d10c4a107420d800f09da1c4c4bd858b083e27543eb909b0822514401080f71e9d1046276800f04fe247c30e86250836426c08e8713182e1042210cf3b1ebe417a00ec3632339003e26883d904fe247c00787eb118e483c3c487730afe27e2007c27f123e007421084d11e9a1f8c2e5800f0f2a0f6420e862b10663d7420f920f0f1215644fc442184fe247c2e385cd0a66189420d842113061ce44a847e384fe247c312841b084250fc39c895c8c5724b426a862b11c91dce13f84d107b2247c312841d0e6615cc09981550ee63d343f588c712b21e223b9c5330e6e25d200ec27f123e1344299861d0fc613e42fd88771ec63d7400e84d104fe247c30e87e309f217ec43b8f5d241e22043d68f630c4a106c21087731e9a4abc2ac873912ce1d5c00b47738a661dca3f1d27d0c491dce39a89888c5713441ec861d254114ce29989988a9b3d7490845338a661534312841d084215fc61489668a9b153431545338c5606d430e84d1075614cc2bf87730ec6179462d8c171f8a1c8c07b85f313562f4c7a747738c4a10742108c2913fd1cbe1d5948c8c5f0fbc0a68363238518ae312827f123e394c957461d84fe247c30e800f1ff61894729854d255d1876007827f123e2ce446b454d9d46189430e862f03a633242a644d1801e23f206cc3a701b1107e7b18f5d1e9a232c90740d986aa0ff200ec3d9083a483c399857302663d347b8898c802f0eac3b9400f802e09fc48f801d121617246108927001e17ec43b8f5d0e5d005e13f891f002e0074389890301b217cc287927d1291036606c8763002e06d413f891f13a23f1446885e519ca509206cc01d0c56187436089f311d6249c6228c2104fe4cbc369850f1e39007600b800f04fe247c3cd801d11a23394268401d801e005c3cd88d704fe247c09f8c21036a249c299892d0ec617a47e285f30bf6245c9c68876802f249c007827f123e4cbc00b841f0836007446e91ab01b20b0c47589ef0daa0f846db850f187217ac05f8ebf09c61f8c35f892c987309fc48f892711ba04fc95e92b2984309fc8d5891e92c70f9c4b14a0186be410a4f9c2c3001d26fe1f19494937b389c73482a71b412346a2c88d093430dd47b84995876a4cca4b1c35f23852566368896291eb0f9440f400f801e189613f891f0b322342276c27f123e13462bf891680431874317841b1841003e010800f0c260efc13f891f0f1e1d244f988f4801f184c1df84d1001e007425185ed16aa031426992270f01008601083c1003a18ac162827509a213e4276827f123e18940da83eb07460b2c47288d711d6249c0d783b50e9b0f8c85c4625937e23741f088ea804309fc48f8a0127020dc4312861d0042003c317878f13420fac672932d24ae1d041c387290e261d3448182471e960cf4a4d89bd12b2265400049a1a57a26824dfd2bd027e23aca4a892693433ffc46b49639a6a26fa488c19d0ae513464b1927d09a123d6496891120fe23d24b1cc3909da258c9658ef104fe247c86f85f323564cbc49389170da226847904963924e09fc48f91ab265e258a790c7351e4130e661c82c51216239449388eb1da31abc8914ebf84fe247c3d792bc987309fca55891e89db3afc3b1827f0f1e4cbc20e8c39199e13b467a4ebf802e007416280da940318ac30e86c293df23ac06788dc93c73fac82c499984fe247a2a6c41b0842045c2a64755a81a494a3a8c3d725411d363aa874d1e661d4475f474d8e9a1d6c76847559d9e3d0c3aa8f30932b) (q (ReplayFast.packedGroup 6 0x140c55949f38e6e2a5a4f7c7570e9e3b0a4efd49914b6298c3558a6493b7140c50d49d58bea140c5998b2a93a313ec52249b598c6351a4d5c011000e030a4cdd2c303bd26662ed842f1f5e16e42a3498d823a3da24c4c5830701260e2e887c892f70fc43f8497584e247124b3c79b059125761f888ca92b3235c453495199ae20ca4a4c3a9243124b63268f8e92170efc2f087b71216100a493cf6b264a1a1248fc52302b215c248bc3d903fa0d6c8e08f55002d242ea45884d1f79240e1d691f307fd23f61d58de891d703dc3ec932891cb17c40f648dd8db2413a46bd34d106523461ec81fd074e17649da48cb8be21fc400781ea91570d6c1d6887583ee471a15dc02b00aa0aec119484f80a2064403e408f811e0224011484d8136010c00748459ed60e140ea47f98bbe17c41e684030f6e4a1c3f881eb0136003a002d329000a1a7226ec431017a13723fac5ef1cf515d6023923d088619643c0400f801e15d23f1c00f21dd1f4600794568ee7003ca1e4739801e4aa2390c00f28251c4e00792d082af003c0ab414b801e052a37bc00f27cd0a5e007829681ab003c06a46b3801e45ba342c00f192519e60078c128cbf003c9414639801e4082319c00f0e41189600790228c3b003c85045f9801e4172098c00f026114be00786328047003c011447188e24d1a245c66500aa00ac24582330a5e0d4c040452f8c7a460c3d9448b80aa18f401587ff100640c41a1821f06b20202235c29b21850cfe81286210955095602a86390c6d02b6056918080a7010421e403780a600dc312825506371d942da85bb1166528a12ad11700a700dc34386250006014c130417f95ce15ba029c0370c4a000c1c685ad0ec60e6c2dd805302fe187418394a304131cac86d854682ff0e6c0018765071a1d8c3af817f060e4364001839b071a0c1c2d687630b76151c395417f8b6a0e548e98c9b08e6524462940538c4a19ec01bc03704ba00dc3128053180a000c3b2838d072a1d8c1cd824702fe30649cb8f99060e19cc33a91d3067a52d4601417f8eba3012029c0370c4a091c0018053041209540bf8c848413000c6388c73073e0e541cd847b08ea11a41258c7518f246bc3e8864f08d60a5461582bf19060cf464382a70636266a0bfc00318e2015463985bf0b6a16b42dd820918ea193c0bf8c77213a4204643417f800631c46398395073611ac14a833d190e0c6c4da4053806e1894123802b02fe095419f846b0a5e014c655848b192d014e19f86750eae014a297cca9192a33dc8829091226d11ae1ca839b1d020cec98e4053805632a4645805500a61ecc235808080a7003c32387670eca1d8c45e9031223241e464d82770c9e014c3198ca313b61ab44ef433f805616d41ca839b067e327464594a918a6064ca4887b50cce1bf404085510aaa1ec48958cab0f7e4c7219fc02b067e332c647848ba3921fd4882433f8056015c87d87b30f6240c483d91c9225e32548408cf684ab00dc12a86250ec63e643c88ca7058a37920bfc0370c4a091c0018765071a1d8c1cd817f296a0cfc8e98307272d0cfe01584691996327464791c9032e015494f417f806e0954312824700061d9c1c68763073619d47cc83090f2218fc19f82c502fe0c4423a8cbd1976323461782eb054e299a18cc197275505fe64d8475180901861a7926a80a7192c36140378006189401b82610b6a0e5403086f71822018460486850426197c64f8c4902fe014c0018c7f0056196466e82bda53e4722030cc9f00c23a0432e4061800631fc608802b193e1d8c6628057181201840b880810f6622f481891c919ba0c6465a8649057a452a18cc0030eca0e343b1839b23a61964183872880c3327c6048c1100c2000c63f8c9f071a0e6c18c91d306123374175819716190c660018c7f193e0e341cd8307256a30f2030cc1100c2317c0c88a10840f419484590bc806f18942458207048a000c63f8c9f192241dc005803d008230f465a80370fe63e0483d8319262619742a88e81198a117484b431999220e541cd8313067a40bc7408cc4840f000c63f8625193e0e341ca839b18920c6416f8309060e474c65a82450c9200e419d8c9100be087c3f98f810d6621d466f820719890c66624848b000631fc3128c9f06320bac1748cdd187a474c01e8cb5048a324404a806b198a11744264319891618941228c49193e0e541cd833b19220c64584817b18bd122e312848b19a6000c63f8c9f071a16d41ca85ad0736317c2978199060e30f430182e90bf22f144558e8119be0914648833d06362eca297c39518be16d4a4886250916334c0018c7f193e0e342d6839b0a5e32d430181a50bf2474c1848cdd05d62a1a297c46d19a5122e0018c7f193e0e341cd86790fa2336c297848b06120c1c8e98199048a32d46248c910c9200e43348f95233d14be3e88cdb00d6317c0018c7f193e1d9c2da83950ec60e6c17582e919ba30f48e98199196a091462481eb0676324418c8669233e1ffc818827904ee4dac66c821d184614bc0ed90a3186114be5ba86ad16ed122e62f838d0b5a16ec3898199187a100c2458cb50a8e14bc3688bcc8e27327c1ca839b1892091419d8c91063229ea33cccc518be000c63f8c9f071a16b41cd85bb0cf206641838c3d08060ba42458cb50a8e11742978bc0891730f40018c7f073e) (ReplayFast.packedGroup 6 0x2de427c86088f87248c3b1862d0c4e18c45d887c316660fa447888e70dba1b4c3fe891b0f1a1d0c74847fd925e23645d883e911ce1d8c59988f11ede231c3f587fd185e23323fec3cd03a6162c48647c39762248c47c89370f861ff440d8fe711c124de47c89230f8623645da80f717620f441e6898f119a2e9c0e9893711da243438a894111ce0fb44788737129a402c3c34941854225024c7c1f706b6041447883ed11ce25fe370924c8f8723e425183cd1762248c31686270c620fc41f788e711e21b7436987c30e860d4439b8ec912824f9499c893706e51f0e49188f917620fc447384a30152246c3e186a50f2a48923e1cf6f1182224490f87c311c2141c4afc79b120d25361a482cd27d9206e40d9072928b0eac9644941a66e0b2249dc30106e524de30f8631174e300249ac3c7231d24c67aa9330925f06d43b1893491d71a349bc481b880e1e523fec8d9123607ec47c43cf8a06469a1bdc6d109fa2de217ec3ab0bae071217dc5df215104a61778834803f0dec4a288d3025224a400f89a3042226e417d835b06a224da17dc21304220bec64783d911d50bee1f79350803f0bf4494812906f6251446983f50c3e003400f86310e52049c1e782fb1ed224ec5ba892f1882310c9588fdf07de323a17ec92906f6251446983f50c3e003400f863105fa1ff4394812712763da45ba892f256249e464747fd925204a41bd88d31346324217ec92902520dec4a288d305f6321c64883d107a607f464789a702c224da17dc61f001a007c3188729024e3da45ba8c8c8253206c1a3837b128a234c30f800d003e18c44fd87fd11a625141bd881b13f60d1c1d589ad0252253449883d7252a3f3461e883512821c244d8412987b2234c4a2837b103627ec1d5834707fa20cc4d687330bde04a428d8cd7131e306c17d82fd1ed104a646983ab07fa20cc7b18b2506f6187c109800d003e18c410b821102521c9c4bf830f26fe0e14985895e935b234c4a2837b103627ec4d6834707b2005c59288351162270460d82fb05fa3da463f49c18e6627044fa816127e127ee0fe8c8f135b49e4641481b86f6234c40d89a383fa23324b9c3d11fbd25c638489a290370d1c46983d91036005a3fec729024e3da459c892f13ea174c47e437b928a234c3138631192627ec1bd83630ffa176c28d811d0a8e1d0c2ed8c770fe91ff64a289fb11a6324c1bd83630ffa0d1c1d583fd106a22c463f47fd87a249b44b9437b868e187c318872917ca2dd41d5837b13ea30f41e883d724da25fa1bdc3ab12e226b49d086e30fb20dec3fe4971875630f49db83d107ae49b44b84be58bde176c2688f69033646a45f2873093f727ec4a28c930c3e18c439485ef0c4e003400f8c6704ba06ac0978beb09a237343984c678c3e18c4394888693631f644d849fb9926251446983ab042627ec1c2941d24da25cc64a8c67131d3256109894513f60e14a0e926d12e6324c469821111d717641d583ff11d6468a633c3ff106627049aa4c65842a085c6328c670745324e4a285ef07ea189c3188c932112053c3a185710b52499a649cc8b11a532461e18c88991f07f40f9893096732ce449792b0991b24bc6ec4c8b83e62362475c709106a23ac1864c89842e084418494a5060d321e2ec821704220f0c184870923f131d607b939893730f641d585d91371306e1ec83ab042e08442ec8c3d254623f24dccc3d22ea23f24d3c1fd03e624c42f881ea928b234c4dc83d90c62189c3a08213042e25141a3835706820cf40998c1b070a0fbc4fd8971134e07cc8e08f5f26fd27ee10b821118e925161ec894513f6245c8e0894d119242243d6898f130b07cc00b494587b20eac10885d9190a251461e88fd0e121c4407b89a706c20c324a2c1fd03e625148448984990b0eac90c49b993720d4447849b987b232148e08d35137132161ec88d307563e42641c737126d31fe4948ec5121931e60fb92cc98ef2f948794c75860e047418a4c738b9607ec638c3ad06ae36048094c5f86ae316262dc7310bb6343a629c2cd277d31262e59302988b503c4194c3da6920ff2592c3ab164a4cd24dbc8b1245d25ce1eb83d312e526c699489a381ee3da24afd295106620d47b187d9266a41844db49538b96468a497c953125e25024a9c95312be268a4cec5ed196124ee49d899d13620d5449b4c39876e03a2618c6d9019e48da617c1f920c130ae1d781b104ca48ea4e0c73713811ba63c486e90bf52dd65ba8b398e222ce2611c9290e2223b249ac3eb07823f7a497c935020224ba610c189032606546844c1f8312064c0be8d0492bf03e44af4c1b8426005400f821702ce4d6c0b54c199eaa229a60bc8f903fa234a609c5dd22f130260998e84979b389471b82e9179930162aa8e4c85df1f6445882ed05de387a601c213042e3a1a5f5c00d003e176c2f0812e97cb189c00a903c97af0f645e9d11d1f6203625e6c2eb2561254e07d80fd12a52f160d88bc48c03142c3004bc58942472a4cfc3b103fa4ed249dc99f06960d2449d499f926a0d3c4cf4bb38a1618225d8c1b30ec60f347ef4b778c3e18c45bb87631d8d2dde0d9861f001a085400a821700361ce41d183cd21b92cce0d98b3296eb26b438a89f4967b0e1419d4b398e1e268a599c3e7077e3f7a595c2cd26852c7627e917c93ff1c8c8cc49f989fe)))) (q (q (ReplayFast.packedGroup 6 0x18ec10f87151cda1dd40ee42078052390403f8d2b005a02b445e804d1cbe395c838800104f60954725863b056e22846d08e6d00a21d6c71a8207114509ee0268e5f0052390403f8d2b005a02b445e81ad095a04ec818863b04f6395c25a86eb20e2360c73480011ce20a6c34c88a10d8a39b432b8715043e388a13dc07f1a5602b40268e5f0052390401688bd22fe06b212ac04d1cbe00a4720807f0d1634aa117c77505a1086e14680c4815b1ffc3d9807f1a5600a4720804d1cbe18ec3ac875f1cda38d473888ad081a083c3a580ad02e23744180824306e6389c1898232841f015437e4207809a22b472f41dd917a40c47e4842b04f212b429382770d91073616c91b082eb18a4362407f8a7e013610d828109ce091c7138055005239040168c6b0c9201340ee8dd100fe1ecc3d888bd20623e0483d8fc9085609e410f91c90b9e09dc17082e702ea395c0e691af1c961b7c817909704ca0c5c28b84a110590736736864d04ee00a47208fc9095a10ac83d8f81048e389c324820f082631ac6d081cd010a0004320827b0d52360c9c1902d1c9619bc36f90971f0e0a9428b882f0df107367138e69137a46f20bac0291c823f2425682471c4e0154016820708e2360c0008043226a11ac73491b51b4101fe1238e2700aa00a4720804d005a01fa026c02908ea3902014c0291cbe013410d4029839a392c0268d2b02ea123c72b86ed0052388c0268d2b02ea123c72b8255048a389a014c175009a34ac01487591cda150c25791df060a1e6c049812a839b013469584650a7d01360e68e23009a094c72f41cd809a397c1178e4b090640dc71391d11be606040e6828f0ff50736014804d1cbe08bc72590370906474c736802b0526395c0e6825b05d638d2149c029009a397c1178e4b206e389c02a848323a639b4015847b01021ecc81891c90503096c71a422f809a397c23e8029009a397c234804b0502395c8ea822f1b060004321828307050a0601592bf1be613a46d0806d050108c6323802b21f60bac8eb404d809a08c4713404d809a1dec14987b11f0214a415087b320620134015887304ee39c420682c8852705d422d82930c6e388a149c24f009b05d422d80291c6a122c711804d05c6360c14991df1761013601487b11f02442c3ad8df31cda03ac25791df0f360132171c05508b642f2118c75f13f505d601491d3046100a64458e350ef605d472f888b1c6a22b43068d2b1ba200a4635863d1666389c02a84e505c61ecc3d8813320623e040d1821f04660b7c1898373081a39c2599c88b13f7090c71a48ad8cca1bf2445c1750ebe397a3bdc24f1c451bf61218e268ddb13a46d0463fa22e389a306c1750a7f2ccc72f42318eb239b20bac17504370974695417582ea36846e8807b0052063412d8253048e38d40d58e2305d2073472b847b09d2392c2418a10839b389c6d0805123aa360c03e87b30f6240c47c0821b043e087413b860d000208c495689bc82eb37440e6806d00ca01c40378df31a56392c7138175005227ec37e41cd839a139e1298e22839b37440e6847d848e389a0e6c1cd1c9646bc1408e56839b097469580350502395c8ea8d83031a11a402a8081039a1ec4000877b001208ba147c25d1a5600ac03680711be64afc725428184aa397c12e8d2b08f6095472f825d1a56096c71a81970056015404087b30f6240c47c091c91cda0a3c6e891d30906392c3bd86df01360a02147c2551cbe096c71a825d1a5600ac02a819701021ecc81882e9043e183432188ad00020a8431f8e4b09ce2ce2140c2a109ce360c73481cd2292000212ac2551b06026c81d80010dda0a04695847900ca011c332863d0d1e222c44490311f0246847258485012a096471a906d233e2dd2140c2551b06026c81d80010dda18f40668c6b005611f4890828f1116222415090311f0221cc10f828104f614fc2738e4b00e2431a12ac0cd18d62ccc695805508fa4b0412a4bb18eb639b25bacdd1033237ca59cd1491cd12cce12c8a018ebe38d24fdc06d00e237b20e1c5b30b62418c0e1936c93eb142c9a249c1879a519a4dcc3670e89002e005800702d513762f584dc936311a463148178696205a0a1c5b1028526b62ed921c923f17cc48f47f997621fe24d3c3e7140113462ed84d093470f1c9a0498f8bd2481a4a0c34d273d0a8e15382a2926f0f04918492fa3fa4c4241cc3d510711f461e287d085af0e6416b476d875e1db22dec3e31eed050e2de814292270f74987470785b61c1a47fc117254d206e28f85468f8723e4469801f0402246a18ac31502460c1a36ec62d0c4e42aa060c7c311a6030447c83ab12461b747ac83d90756322c1f883ef11ce23c41a88c191f151b7606088f90f86234c1d586dd182e080464588cd123649b4844891311e21ff61a892188dbb248c06088f90f863f6c46940c18f86234c49187630c5a189c006801b078224bc46c87fd123607d409f83e510363f7c2e089370d9a1b7482782c30b16165427c85070182243447f9063120d24de1e08c650da60b14473481b924618b4313863107d20f9c85588e711e21d0c80347fd8f861e3471086a5125e23641e088d30ec6189c10a8631042e206c466925b11e21d0c39b8cfb07460fa43fe88e690371e3449788d907821d8c10a821703e20414636925111e11ff61f089230da6) (ReplayFast.packedGroup 6 0x47a41db92de8d5307dc47d46a781ee19946df88d48d1f1b44973468b938e26644e24685875a4a52332c1b10832105c0f885d910561f243eb87e5265207c40bb937e8cbf1c3c8d1463f9ec61fac41988c7252a1d5c90746018bba1802319c92b0c7e06c4319865f0cca36fc07b8679121e14d62098419082e174438785348cf31e6c32085b30a163a8c21791e906fa316a332c9250cc348140d888c10aba176446a465f925618fc319850b21cd18ce3198657921213f449246338362106420b862d138a24fc3198627121e260c42e462d8362104c20c84170baa20ac42984bb097a1aac05489c90f7a18b231fc92b0c7e2ecc0d88419082e249448485d50d5620f2320c5dd205118fe1fa87908c7b1fb40ef46399c2a3dc2319c6130c5b18b4318c5d90baa256a316c1b10832105c43487a90c4f105420b84ef0da22492312c6ab2589187e35586a68c1b17cc8d445f98776425215dc3210575157620b84190f91153635b824e8a7f1bd47fb92528a5f0d441a9834d161514a62ef878082af17c40ab81ea8a271334a1744e787520fea272c5cb10c5090e01c8242896b0f641d685cb07fa1d5c3ae8e7d241d122e1d4946a890715642aa8dfe88fb008c093812d016a4f4223bc3c903a911c61c78fe288d720ec43088331eba0f642e586e9035911966f28e6a88c3191445b442b9bfe155470140fb81f610ac56e8101164110ae07c80fd16a103ee5a28b0d01f62f02204c6530d36093a006c00d1099023e006808e880b00344ae43f7801a232a1c1c00d124d0cd6006890a862f003443e400f801a003a18ac00d0fc50a56006829485df00343e842e7801a1dca171c00d23e10b86006872085a300343894157801a055a0a5c00d02950ade00686f6852f003414b40d5801a0352152c00d0d090a8e00692b88527003432f428f801a18e2140c00d0c6509ee006862484f3003433c4255801a17e2098c00d0261093e006852e804700340114243885619248c8405f80be44ca119ca9f145a07cc522422787c63de210bc5e121e50856a36942d0619084e2758d7484231ab4103420fa0c23d947a342078a06172c44c4205819e079613282ac82531abc00040d7962a118478d84771add02b67ae8f63015a077a060c7370051007e39a802880371dfc2a688ae802b39f4905400d801a005447c84050812081a00ac00d068e03041ec892312520eb41fa83fb106a20ec4588861002a234c3e1801f0bb23d4448d401592520eb48ae89070f36238435693e10ba224347518014801b248c06089290422035c47c83ad001a006c09488ed07b207941ff86ad0d5620d4470890705de1e6c4694129842e0844183830919121c244698123121a1744a21401b842e08443e183150f8606cc47c861f0c6223b43948c23002a0d5c6548972802b23b4494820527d617544af88e0801b248c060892901ae23e4316861f001a085400a801b070a0e3409486c311c20b24356820f0e7223b4109822711e20f4c7d9422791da23e44948c031f660fdc5bb8c231d85084e10a838d00360e1400a800d0182035c094820f0e7223b4491892911c21ab4164861f0c5a1b0c47c82171c5e07941a4835507ae23c446692f311b1083e491892911c21ab430f862d0d8623e43e1801f0f2e399a094c0c11252035c47c83ad04220b041e483c311ce234c3e188ed02523c6206bc0d70816101c103c923018224a431686270c3e0b1416388e70d862384356804f066a3f7a06bc923018224a431686270c3e084c31882070776103c36e83e707d60fa447888d901ae239c36981b11d4a371476582a3076e0b1c470420792460304494862d0c3e0b1c36188e10d5a187c318872918463cf2102c92911da308c1ab91f883cb3ecc47641ad8b96240a09dc3a906a22562056d1fb18f501fe2f4878080a301d480c404d81ca01643cc4029809a397c0148e4108e60134028802900fe12640564051809a397c02888ad140101460148e4100fe34ac016804d1cbe01443ff8803117a0d0c09d875f0b2638d4107808080a3013472f807f1a561d6473680511b4201c40d6808302e2065c0c0818d1c6a37cc6e8820f0602090c0758e270a5208cc150831301b6037481f800903ca158c09691091f4506b60148e4100fe34ac016804d1cbe1ecc1a188bd111a04ec0d6904b0a4e12b4738822f000219043738d8322ee39a2028c04d1cbe00a4720807f1a5600b43ac8e6d040e04ec0d68527095a01443d9834320622234825875f1ce238d411780010d5e21cc3bd405180fe34ac0268e5f0052390402882051ba2454c3a58d8302e2065c0c080431c6a37dc6f9420780fe34ac0268e5f0052390402888470f761e8c3a581971c6a39c41278243081a388c2ae8e2683bb38fc0f540ad809a397c50082551c96077410380291c82013472f863b04f601fc69580ad117a089c000868f11123e0401681ad095a04ec2939031049e388c13c821f04ee1ac416f824317fe144c71389370ab9089e1138e6d009a397c0148e4100fe34ac01680ad117a06b4256813b0a4e08bc738422780fe34ac0148e41199a02b2103c04d040e397a0eec1dd1ce1081e332863e83bb01fc69580291c82013472f802d015a22f40d68e57096a360c838800104f612b409d863b040e39a4330868f111a0d0c9d48da103ba089c71141dda06200a4720804d1cbe)) (q (ReplayFast.packedGroup 6 0x253c08b92d713da172430989cb25b6426c28d8419082e3a8c81389af21b62e5c1ab90f1132206c40fd8bd52529105691085990b2a211c43d893d082a24cc422c845176921f6460885527de21ba332c9330f0e34d439989390cca4fc220ac599129648143688503118a1ea420a487b90d216642bf9221128d21ce43d85fa90d315fc4fe47c38b321f0a433c58b1301217e2bf885e908f211c2bf891490bf162c4f84847908e172c20c841710ba074c96d8385074a1c24936876f115e20ac0d888da90bb162c487484d8136068c976803b0045211e2cc88ce908b17cc28d810f024220f4884829300461134306483d8be6146c2f381b303d23dac4228293072a454240fc265044d1f0e2c589428f6b012c8e9920113811dee1d689588ee71cdc313c9131042189a39cd23d13811c862f9896b07d6128c5da86eb801a07aa374c5ed0a361c8c09185488ccb05840aa8932882b105420b84ee8cc33dd482c410d8a46056408691108c7b0fc406a81e6815b08d405644bd90f612f2316c27b2069187e1df83eb07050dfe1e685ed0aea267402584af088619544e041db923a02fe3b981db017e0dfc30f862d13ae27c430987c28c5b0dfc30f862d017e18f42c189d28c7b02fc30985830cce25e4974893c8c3f187c0ed80bf12ae160c4b2462d8c3e1bac1bf4627918631ea30fc37f0c5a160c05f862d0c3e189c31e89e08c4f06bc20c84170bb21f242c188c10c4d18f630f862d0e6a076c05f863d24b61d1401485830ccd18f62c18587127918c61f281f1103d187e31681af291604cc30f85d90be202fc2ae858313c118b60ed89148c4f482c4bc461f8832105c43386e88b8b1e3426a4531a4a6114e275937a83b7076c1bfc45311f5076e29885e1066a17bc301855d124a13e41bf866503b514c61bf85ef0aba14c449288d50c3e24aa298c37f017e1ce449244cb864237521bfc5c506fd104e99485d9229d0dfe1bf85ef017e104c7218605245a1824265843b0f3e279432c8dd30a6239ba2e2c9250f1a17bc31385c5105e163c2cd892b06fe17bc05f88d5121e233c3d8882d0da2496446d45c58c4e1e341bf89ed12b618c405f89cf0b1e166c4f285c5105a0f9431688c1026631ec31cc7330fd9189e2f783350c4e1c844be46278bde1784313860286ff198405f85ef06fe17845a345c592fa339449f437f924a17bc330837e8abb177c3c6860486ff17141bf80bf0ab917162e286310c090dfe0d7837f0c7a256a2aec6d1082a105c2ae863910ba0f4427b84ef019a14043da463188a618c43c689550bae2712318c63112da175c4f646618bde114c2ee8605124a1dec41e88fb0f1a1984495483d88a623ec3c688db24f2235449588f3035e0f7c2ec86388ef717bc2ee8603124a13e4229877b0e4225dc2299279136602fc47589c28e430cd4390882e8ef717bc2ee86030c4e2492390c45312ee0efc390462789f2189c3d4925488a72494229877a905f17748878602905b22c43ec932912e23e123f6c5ef22291f8e14780230872151a229c50108a519e601b85c288a7105420b867888a311442298617000e10fa3e8c43f09a11f0e2c1859b128d1ec6937814f222a146c3d1c56f0f3319fc188479787921f7c05a8403017610123bdc0bf12011dce05f858f12011d6e39b8a988e97010403580948e731414480463d882a105c27e863d1ee11c862cd858f1266074c4c046f789fa13ba31cc419082e18e230fc413082e187a376c8332779195e87990d70c110bee0fe8b24817f02fc28586ed07ea195a05fc6f7017e0bea389c43524fd1bf612d825909390bee46d82fb12551b0e3e486c28def02fc46d85f10dee1cc448746f7817e236c81988d50bb206bc3768419082e47fc3bf46ed91f61bdc345892b0dda104c20b86fd09f2142c492861f12111bf647d86f70be21cc4487857b0b26245467288ce8df313f478546f7817e236a376c0bf11b623ec375c33511a91b7638487710d4a458a354c5f10bc2181a345c78d0bbe32da0edc413082a105c4c8898b0baa1aac36884bb219613ba05fc0bf0d161e3447d86a9017e177c20a8417124a1b4490288c3118a20443d484f70dba076c87986ea8dd3106420a86e88dd7106420a89150dd31cd42af46dd882e24943688415240a23143d484f7019e23243d686a9017e177c3b1875121e6180c2db88e911c624549de918911de21b447946a9817e1a2c3c6850b0cad1a2e34586090a162422353c6d11e151a2e4928665882a105c3324657882a105c47d89250cae19e631e93868ccb13f4902863d8da2217a319c35b002d18b60d88419082e18f205fc0bf125514d60918f68817f18cc34586650bc20fd405f862d0b0e06c44fb8535240a27c446086790aba17544f4462d8bde43cc32084f90c5a2422332c665036225a42c389650bde4814460855d0baa19044ad468b8c66199447d868b0d4e17542e8895b0d522582353c1f70362106420b882b10661a9a354c3ad0a16176c0fb90f3259a2592345c8fb075a06c436e855d0baa1a2c09b89090d522452345c3d703ee1a2a36ec3d703ee1f9441a81df03061a12361c8c123811aa628582168d4f0d6c34240bf8cca06c420c841701ee05dc35386a926fe1f9445889830aba175405f83ad07ae1a2e1ad899a817f25544e3868b138a142c217936d017e152c2dc89930e12) (q (ReplayFast.packedGroup 6 0x28c46df8ea31582174438782ef115e3d7463d873312c601cc4d342efa8fe0bbc3b548e3819e236e36c881e91b30fc44bd81eb028a03520abc5e10f6e100c021815691ab1ab4403415787de055c04d87f0919f05a409a8745246522e65da800d094521a606688678db213ec79f47e98282080c50b8201146248845608b55150a2ed407b81fb14920f8c3cd8ab91e761b6427d84a110fa23047858819019a49c4296894d15291eae7328ef28ee31b4c132874d044e0b3406692711529142627d84a120be033c36c87e889ff142498d42ef94be1aac3b841ad86b60bea0a0c141149206b456482ef0d162a8c27f8a310ff20fbc1f88a9514e62b2c2098f6f074e232454287ad16aa3d1c50b44ff8f5613fc50b47ab828229240d68ac905de1a2c55183ab1596422454a86d106a23f6227fc141149206b456482ef0d162a8c1d58acb06b63f72209c3d91eae3dba177cacd028229240d68ac9082628c419a8aa3075a17843d58a1705de297c1e487df080602ec05a840507ee29cc1f78a95069e13fa177c7ab142e050452481ad1592104c5188335154617c41878a7307e225ec0f680d305dd1eae0a08a49035a2b242098a31066a2a8c4348acc85df050452481ad1592104c51885e105de2a1419a8aa307b22b3406c8bd3106a2b04458862d20b22ae405e815710cd104e56687ab15460ee42094869a112219e10c8a948f572b340d68ac90f56219c1618a7290cf050452483eb0be20a8479d92d511821f6445893291f0a4b1407b87090e221a9475c8a848f572b3452f8141149206b456486cf15722b2c7dd88b90f5622bc7ae85f10da23e2454a8f9b142e312c7fa8ac10a0243ac55741ad90ce06b41e688ce89ff1b647ec430f87b20ea498441ad959a06b452f85cb10ce1e6c55c8fd710ee3d7456589a101d106b62e58867076e235455183d9061e2ae4a21946b035a4d3c38484f909fe1a9441a8aaf116221a2187c5cb061d235643383bf119f162c56081d3226121a68b18ac1223a1634542917b142d219e09f8acb0da2203c281904f15460f8c42fc2c514e5203e28186d128c91f4e44087ad27791f0e28194928ee31e6c55c446b8d564b8a20bc833115e0ff43ae8c48861f41644418fd6828305042108a72855f0eec1698c6106e90a161698361186508661d68d7881ff4dfc07f937a828305041628a8515460e9c209414187ca05040d983c5082e2b242f08ba7142e11ac5668763020a2a541f682d310da44ec1d18a5f04c609bc3328aa310fe0d6c1d48833106a0abc7ec899b1eba224406686cd02661e1c3998fe5047a08ec173828105a21a941878219050919963c6938e88d72e9c50b83e508d62a8c9a783ad00c220cc41a8a951ec63d7445883ed05a64dfc3c3880f02661ccc1a3834504763f3456091b32252222455c915d159511ae5d38a17058636fc52f812315960edc3568ac10ba21dc445788b11ec60dd48308a94882f050420b8acd0bda3eac89844179596105c551845388d64d3a20bc2c314be0edc94c80e9115e22c455c8f6306ea17ac54a8fab20c2285a0a0ca31082e297c1da8453159219945668acb02823d645514141878e0fa43c68141081d199620b8a5f0b4b498456544539462106456544319fe6335220cc5cd2565105e1618aa30756104e7ac8aca82830db41af8a17020a2a5207fc0bf0e2201649c98f93256222e407280ff0f56050434e90af0fa50dd63f288c118f64dfc399813312c5076e21892728387196421d40bf919e02fc0ed85cd0832105c94088c10fca21e42fd853106ea23540e18ce511b5070e209845306ea076c05f85cd119e106420b928110f217ec27c85a50fc223042bf85951a6a261c27d89e913ae26ec97a8f9b13520ec40e1441388a60dd446a81db017e17344678419082e4a0443c85fb09f206bc41488b90b4a1f8433287c319ca21a41dc84130d3a3e143b8930501ee02a438486a528e241142bf89e88f87114c0ed80bf0b9a233c20c8417250221e42fd81af105222e42d287e1132216541dc84130d3a3e14982897901ee1c248e6897c8ccb076c05f85cd119e106420b928110f217ec3f288c10a61114e1ba88d503b602fc2e688cf0832105c94088790bf61f94460885f19ca14c4433437591b202fc0ed85cd0832105c46785a50fc24a0443c87c30afe16544a3893d0a36114c1ba81c501ee4db47eb893e88a7236405f81db0b9a106420b88cf250221e42bf89470f8617ec3f288c10f12114c33248d98b32076a46ac8fb03b602fc4678419082e4a0441a88c107560f64907875707f9233e05f81db040223ec46783eb119e235446c926d1229238638484f291b323540ed8419082e02fc94088c11a6a233c0ff893924f2251a46ac57f03b5234e1dd84f2919f02fc0ed81f511b5169605f81db0b9a06bc20c84170b4923360fe8632882702fc0d78419082e104a465c3ab03e604f44cd48ad8a424aaa451c25526c922863a7876e8dd703e41ac8fc0882b0fac2f986eb12d502fe05f84151239072e0e58121107a003415280710c1907be2f9829303dd22667e3894c882b105446a485d874e5232056d2a1015a20ca20ac41510b91ed6267837e8e730f343da8c250e722672445c15311152236044888b8946222605b80bd004521ee326864b1381211e0e9838524d910562f3884710f610542ca859913c2) (ReplayFast.packedGroup 6 0x4d740e9815f03f6073e2c58a4682bf00c43cd815f14810726226856e82bf29ac1f080cf045900c60da85f324f200c41e4879b02be0fc41348f6b03d6034c45c829301764c8c0e78477009216b414f83a3104a14aa0afc03102be17cc39083eb03d605644b58ce50bea0c8c17b81c886470fac99283c901b64b54004847d292d0bde2f983eb03d6056499281b52646187496a87af292e16b417b41c98f1e521a0afc1c900621e6c2c482031412284c2e4864724f228341e485f31ed607a4178839102b2057c50a832300464a1c05d9323143a073c505871701ee0b341a487e68c8f0f543cd8869142518560e584028b13283c2c480cd14d649e454683db0f3608b22c4d279151a17cc7b581e905e20e44550832305264a1c9918aa905ea29f2191c0b5014e16ac23b42f58696314a178cc81107908b65358867153d0726018926f019a49b41c7884724f217d43ca8267045a0d1c69a88c90f5a162c5508a7103922b12116c267004208b2133c58b152500861e48020845b41cc395908f1d9e0d441a68a7c806300c41f8926d0bea0b0c6164031858e4a1493780cd24f200c45118a29144e0d4469a88c90f5a28d40e4c6d30f9e229a018c277250a080493c8a8d1a6a230c41088c110321f6439b88f714d606bc09f926d07a2053c2c481a3035203dc1a3836f14fa0ec4166923b05e2072417a832304ce191c018822d275a18522c4d285012650d448785891541243e0a785f323520ce6573911485571b641558f3a85b70b6c19c490da51602740bac3a305f214ac4e0861b02e9242e0098007025924263688b2e920f0f64a014903846a0da49e449019696182247dc50b085e125a359cfe5047a1aca47cc23b1fc923ce1f887f891e302ec01147018e0203cc29247478d7a1ae412746e3859a0d34371433186621c0c3a341dd828a041c0ee46ed9ec61bb2477c68d0a7d23b630d904c91d717742fe850b0cf123a6033816e91cf0f24a044895a1d22252470c8890fb5220e2e585fb11064162467c7371749217e08a81a48fd3044c05d94968f9f0de411347978eca411a05fc5e10f2d013605f804c800b02fc0024615817e18523cec0bf0f391e0e066813321611dc61e481568dbb4d4c45746d7891a1512354c1811be919ae1e281568b4b176478f44058dae1e0c33584ee863f03549b942af817a18b2108c3b704210aa636e876e851b179c23b420786be0aba039c20700e60a343458aa307b22b2c1549089152a0d447c488c90f5a0fec1d583a714622d5454242a980e6081c146868b15460aa456583cb0282285c0fe8a31176a1fe499b815707e22a543a2893b14e60d3c39b86d30b490aa60398207051a1a2c55183d914be0ea41549089152a0bbe39b835111690aa603982070d162a8c0a08a1703fa28c47c187f8851b081c3b18073036a050456482a905de0c7c55182010fd228c45398b55176a128c99b83f1056e041c8dc828c863f0b1c154cac9040e050417782a9154608045188b55150a0d5c1548aa314be0ea41ec88ce8553297c103807315960b1453982a904ca1b4c1f18227019a49c454a834d19422a142c586a526fa2b02154ca5f05522a141d78405159610340398a730da632943b842a9880a103452f820716aa28c41da81af159601cc1628a7304ca1b4c7b783e30e9a089c46280cd1ee649c41548a950e8a0c7c2d2c0df1d911016039820707d60f041b8840e840f1f3c3c88207080a0b04539440580e6169456487cf154605042028a3103fa285ca428ac121122a5456693fb150a0dbc3a2932a880b2b2c3e78aa3159a169456483ad040e01cc1e485e10fbe1aa43cd8403017602d427c8ab9080a414c3698a728b4b1f3c5518207159a05041008a310f362ae456586ab0b491f3e1638207959a297c1038aa315961e4403986ad0b4a2b242f8922317b613e43e78ab88b4b140c90d420794be2b340398acb040e3ef419a80cd14623eec457880d03ca217a103ca5f159a2b2c35683b7040e2b22177d1311591081e368820680e70bbc0a080731492169455181f314622d545428357074e0f5c467cfe91595169616382ef00e6292452f85a51592496c54a873718f623147b98acb040a217a2d2c2ef00e629240a081f514624884a1142ef959a01cc524814107ca16941778aa303f62b245d38a85119e409c62f8ac0919f297c03985a5149205041778aa303f62b245d38a8507ca4fac56542ef8b4a01cc5248613158223845648ba7150a44744578f5d05de297c16188cf15950bbe03985a511c22b245d38a850f7a02a41778aca91c3169452483e511c20b0c3cd8acb14e62ae4369924691c3297c5659299115e3d747b7885e8b4b29240a08a3103e62a8c56585a5152a34d446088b11f76239a2d2cacb00e629240a08a3103e62a8c474840b0b4a297c1618a73249a23044588f931d8a3e1454288e11581169652485a5146123a65248141146207cc55183e7159601cc92b8a851f2622bc7ae82c5119f493453940739492050450b81f703e207e45518a31159201cc566878d11d2233c54a48e98f1a0efc1b240739492050450b81f7154601cc54a81690e8a04d41a987371c3a103470140739492285c565814103f22b240fb8aa303e228c43de80a900e62a1417788e7858e297a177c3b30d5a201c42f40739492285c565814103ee2a8c0fc8ac903e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x69c53e8a290b162a842bb88790fb22154458948901ee4dbc54f84a109f63e4c55483cb0bca49fc21184bb0d4a4c647a945779ea22a9a0d3c03112761f4c070800d027e24cc49d81a70bea24f40188f511fae191c569887d0aed191e0188fd7065a31cc52241a792760384499851b001a00c42fa81b50be624f449f8763079617942e1887d128621e444087d90f5a3d3c83a885d0c8e03dc49480a30a9249fc0a78c2921e212ac38c84850cfe09b43a190d5034d250e09f80311ea23f5c55e493f927a24ec499851b001a04fc0708031127e21dc43c888110b61f643d68f4f20ea217432380f7125203349b78c29088a13c49d18abe89e3128427d84f0927f00c47a893a315a524f649d800d00621f4c09f8f51146924ee006813f006224e64078a88926700c400689270fa604fc0188f510b162b12495c58b145d249e2c58a8290fb1e5426a432da6ca52949b740e190fa27e4006813f006203841eb85fb11021eb49f191a71449038607081d78b2a290a070c9270062003479185f50be60cb41e581d7029e509c28d85e50c1a44543d1867f198e153c07041d7806217d428881d6865b04fc2fd887911021f6419687ad20ea146c42e86470f4624a693c8a0c8c8f331c32349278b2a29fa442c10111f91e8e0a785f30f4643c20ebd27903ad21f62ca8a9c907701047a2432d8fb222c4196883b146e2b1c9d08a8a90cb0eb41d58a368c3b06a495d81a48173187405c8022838307045178a1501f22a0a430c50309f62af2428d05f14d521361eb93e29077423c98147cd8c2e110a3a3c4fb157d1ae60678a7088070f2420141d783ae0dcc715452f8d72038c4e044bd814612aa0ebc4bd0a5e075a25ec52f097918fe0b1815b004512f61ad83571611075e5878359175d003e5f48bbd0e1e2ee2006c79b001a12f40eb86e90062003c2e48a8108ef0e9c1ab8fd90da22af2007c79b001a12f40eb85f51236003c38c86e919020f6401884772136045c31b8423133a02d435e857710fa483c3c487330d9a49242b9844b04aa1d1c8b6457795022914275d3bd074e0d5c41d863f1fb221849bd84eb0bf511de3cd800d097a075c374803104d215dc23b883a8aef16649de8a0a84d31664509400f8792074c00741d7801a1e6ca2780310bea246ca1382ff0aee075c0e7866f0f9a09a42c5842114e11f361338d3508ee231a337c58b156d075e07185ed0ec606cc2f98f9b029e49bc43293a703ad15de2f6871b022a15dc003815325d6113404481a70f760d8c3a14647a77a29ea25ec00d12261e6c54f85c900621664507909b022e108c4ce8fd709f6128405484bc88ef21847eb432d95422aa488e8a7c83af15cc146807108fa11da006c79b001a075c640832d0c6f191c84d432d801a51720ebd427001b00341e486370bce3204337909b022e4b6c32c81d7016a1af419690db0dfe4bac8d8847c865b32041e485e7022e075c05a86bd25b625bc2bb871d011e11349758079065a069a337c6370bce1e6ca1b83c900623a8c20180f70b32282c5078db5143918de00682ff24de073c31b858b15422b1c6398a828c6f003417f926f039e00c4337844d0aee16a42d38cd7106618da337c00d05fe49bc018866f0e664bac3e685768cdf073c63d88c90f5a18de152858b096a2a822bbc3c9022a25bc2bb428d8b52466a006c3c9051a074c2fa8793006218dc146800d00e225bc23e8fbe854b162c563428d801a01c41e482a505fd00363cd800d051a509c84d8c810c8f479c96d46378e56249a006c0cd0792003414686372136179c08b8c8125b6075c86d80b50d7a15ca31bc79b0062191c2f98c291f36053c31b88e70a42148c2b980b50e86023c3dd4647839e421c399857302aa162c3234637985216a423b428d8bea1e4c1e4803105fe0a3431b806d054918de06685730c1a1ccc8518df500ca34b40c090871409003622d85f50f2600c42a88637016a02ec006866f12de1af442647bb8c2e19cc22184988cdf3a8c17f46379f7e46cc17fc58b00df166450a400d801a0b447268df500ca01bc6968e290cde425c44288511c6e1eec17f86371c49249e8478e6e868b0b4c1a2461d8c3a008a492c48f09c5248e2c58bac8d834b843604873816a21ca478c33f0b85223e21b842c8c3b1874835487381760a4a432c0190a46219200ec155003921be439886e8d7b054c447457783ae11f605a88f084d30f240d9826907da1e5c3ca8ced244a1af439642f180d64f1a007d2790be61e6c1e481b30a36179c75190b319020bc41c19109080611f4007839500e2170c2bb891d895618a4310874292371e5467641598be60fc47b581eb02b2035248ad173145d057e2728a26806300c42fa815f121f0b1ca57415f8062057c48782c326b9243e0af82c30792074c48781fb1227162c550490f8792074c01881ce9173139451f488f8292008a412c58b1429057e018815f10d200c44124869947607e450448258f360c8c2c487e78b322812191ca1303f229120afc15f0fd20c8c1b6896f1f7e02d4011815310bd0c8e0af8323176a041c25180b50fd2008c3e7c153236d0c8e0af861306461c5e2c58a70864700c40af83230f36184ca27858b158e2a0c5629013249e22ba323cac715061394549458987c2033c43343238c26073a17bc149020e0692116c023011e223a0afc3c90062) (ReplayFast.packedGroup 6 0x2422207c78d20e601cc3de877d1c42194c345878d0bbe0f049458085013a103c1b28a171461032616389370efa3884329868b0f1a4f0c36286290e820b1406449378f1a41cc3de81b30efa3884329878d0bbe0f043b1928b0d8a24dc04e86990bf2285c50d46078bbe1e343034a3195e22c1c6188b12942f1d143688f4113eb1cd450b49f18da23ce2064c0df13e22cbc5788ae3160e1cd436c80cf1b2a370c06490c493e31b447a0873513ea27c440a8aee8a2f12840d883e50a2d278e4f191c092f7146c2ed85f103da25ec069815904f64bbc31649fd8d6227f482c4a178e6e2c424ffc1b1173127f68c688b6914f284c5078a1913fa229c50d43db87b620ca453ca17114e27fc1f88a08914f13f450b83d50da60c9445383ef1419229e3f88783819a3cfa192c351266223243d688c51ee6230c4108737114e0de41bb82ad0f060c924ffc9ff0fe11be625086d10df1285e5078a13140a286c27e83d70da2128478582c10c2128063848e7493ff13f406683d927f927f65098a1b141e2f7450345178b9e145a4fbc6d3094213f44fb48698db221a24fdd24d074e0d5c60c49f987be492a4fbc0cf1e15205627e881493eb1cd457d49f18e6a2c124f6c5db0a911b0e1c4826f2515145e28b86c2881f0fa4207928916a527a62eb945293cb3b8423a8d64936b31a44da49e1893a19d424b49d7940602bc50349d382c6258a344c6890d1a1122002c0e500090e0e1e48382939f04cc3f649cba40a3fac31249c9a4124ee24e3c593156d25be1dd8ede8a0f141c4b749c5a0aa26024e1c50f18b904e61af9170826f04e409b8a3e937f0d6453e49bd84de1632143c287138126ee52b9017145126ce2c08072935f1604134807291434a1c8648bb4896b1d1400f4417875a0f6425a8417106a3d7445888a1241d03fe7c988af1ec603fa134c00d04d120c61db87aa801b16644ea88310b3217cc00683f11ed6033493c84a1141a286c36883df1e15260e1d483a714a520c63f389af1306166449d8a07059e286c25186af015220c24d7c5991276281c50d88671439260e2cc89830b3217242fd88771eba481450d49a996c21ac45c849a1846a09824c9c3d925411c86a3c8aa88b1b0fb484a458987522d62108c6d504210c8e2c58a5c801b1624390800d0646284c2f981ff145a187c2c68ab690d3033c11345898b121c840068869141217cc4c9861f0b1a29c2418d20510624232433d2092531162600688670b11205613283e109421b5440a499b947226662838ed0932707fc51145898b121c840fc87e68b13162450248dd87c64f62390c26909f6264c46e8721110629e24c9c8dd127629424c8c59915a9262e569905914c5219e4b580cd10cd261e4c384aa92e71aac3578b628e4313ec390494f8da229da390c5c9129e003449d85c90e4217ec2cc88790fb221dc7ae8f3b12e5261e35083a28e27179438949838a0e286a3c0c04b0f01219e1f1886691970f7c85b43dd87ba232a107c1f7041d26062e48fd6899316e4264416d984205b2499c3c912651bae1d886ea90bf0db442f490387da240a010c36f0041222e0a4888a8bf30f9c2fc497d885e27d24bcc93b00e51d2e242874a828716ec0a143db87b647824bbc3ab187925c61eb899a899316ac264496f83f6415a28cc93b14b5003628c800d12de080c509496f8a3224ec006897714dd0fe61a783f8801b12a4006451989f60032136c5190f9109ae135826d095525a60578a56801b25c4006896f12d21664581496992d225de1878a5a92df25a44b8800d12de17242cc848b15e925ce57a901715ad0fe61d583f892e316645808b1712df25a446ec5c907c623724b6c3a9114d25a69ae8961040649e42f98a09141a25a45094661875a19824b4c35107aa1cdc4338f3b019a230c46481e910421eb40998fee92cb0a4c0f449618b32283a254c4fb153d09ce2548272808b08a40248045133903a65a080e91725257e2108a2292bb29e40678a4e92b719d42b6495987ce3b7a4abc0410885253e4ab894f137e142455e4957949a26fc51d49558e7a4f224a7ca77256628ea336c87b0d290aee33682ba925324a42b947158e2a2e3a4a5c28f0355251e96989629287146c57e493fa14e51da49ec61b200924ee163800c926742cc23e49298a421d0a392c51b10fa1c9404a488f84d6029a3c0cf4523a61e0243ec041007a151a392c06700d646a2383c73d049d1c162908704839b445c573834082b7056c0e647058e7a1c1a104c2090a9113562b985211ff90b761d184d505ba15c2371c1ab095e12620c7c04128f905b60b68d07031e3472323c61722d513562dd870507450a2e00183bd0516479210cca29151a2a843718a7c81d30ecc1d88b4e81c311fc2398d48806310b4182901c801b4c6407084d510e20864006803114522a9c55480e9065a2172074ca29077203a454f44d58432244a110c5e513fd086698c864709aa0384392803118de31b4436885d0442162c3e9826704322b1a42ec5f513f24f12392c2210bea00c432380e10f2a037c735858b0b2a379439287d3823a4dba392c6d914e108860708647263212b416f803104ee517417f858b26ca10bc110936e8c8f00c42fa87950bea143c4308e588aef1c9444744bb8a3615b403a911484430c1472182211c49069e33a857281c3003401880e1027e)) (q (ReplayFast.packedGroup 6 0x842491c1c500e5209e35584be902b26d463489b118ad12d62d491ee838b154425a40bb81761e4a045c3b50b9a071203cc237011601e2404c6910d26093a3eec9290add1ac628d9376821b0fc4086926301aa4dcc0f7451995d22bb400d8af28a1315ec52345038aa244c2144c3bb12b108462bf800c80b317d43ca8058801b0034039405990e22cb2006cb0d00b201bc10885030a1207d41f081b1095a00341b683bb12761ac45aa8613022a3efc054851915a60a2453146b1946a249c510428984ca0a2228cc93b0a32202419145199276205453245099276266c5264289a0b20edc35882888a07016428185090421140e108805900de140c49d8519166a266459d451994721f745264503842212b40068b5512f212b436385f509f6143c4ef8e5084232c3402c8211104e140c0fa8923145a0db41dd8b550c26045455b8abf0a320edc3d58a9105a605544a34923a2f607d449d88e3144122562ca8b9c904f209c10845038a060842413c059127610840fc88e3140d084602c806f104e24ec1088221039d08465278a3904222932413c06f0fcd2026132889525310a2645788b7104e202416592dd0511233e4d78b1a8fa726bc5974717a6ba45ec91a46cf8b162d32281c42100b1105e2818a4c80b3299c017c5bd00de00bc02c89230c261c5a02ccb030b7a233c0178a510e2e0164367857f0b2a01cc53787d314d901663098a22805f16f4037805914d607ec1008b37005e162c5b34059919e172c20b8a6a800b016400281c4961b25e416448cf8b7a01bc4678a78924728ec0fa8a22919f233c51d81f516aa288a467ca3b14f215fc2c589231756268c467492396aa088449192b30b9a171c5a146f386c6055439f83410d0615ca32fc6d10de501be32f806f161a2c1c5354b0d8cbe16f2582c6232739197e582865f0b32282a585ca0b03fe289232fc65f160b01bc5828b0799ca2c22582cb031612295c1f186d91e7623147b9926f019a4392456c93b2855197e456865e960315ec550465f8b32197c5014afd84d207562f59113082a075256fc55309dd22b657e8adf22620bfc456945c95bf2b7c57ec26922612b7e2e68f3b118222c42cc8a1d07721dbc3848ec516162852493c6d30d5e4902467c745119e00a2412c5990afe2b823f1c59915bd04ee100947280df01bc533806f027616f458482210e2d16f62cc8a08827701bc53c83ad0b96105c10182011412288c7d58ea30b4e29c47cd87ab14d101be09d806f0b7a1f8c1e681d3124d1f8e5128201061e15fc4bc8a528b7b282c3f1830f14a6161c4bc413b80de2a2c1d6882504021f8c5128afd00e604ec5299027124d04ee037826502761cd453d94010b792bf6423927915061eac53d482580de2bf4545406f80de2c0c4128b55160208045828a20960315fc2c5807304420c3c52e482587ea17d405d82fe854b0ea451040bb8f2a21c2037cb01078a01bc49d8073104a074c05d8363054a0eb45834825961a209457e406f878a5064037917b1f7e074c7d585a71f360a94587926f160e01ca587d361218501be586806f104b080c32fcea3104901be1ea85cb0cbe3a8c0374b0d8b322872585d45d26ca44c2583c01b24320d445494b01960208045838b0314412c262bf8072960f08041fa9285160b099436c813b044e50045134b01960204fc20b4b01946e2c045328b038afe25e2580c20107aa3f2c4a28abf0afe16542c580f700e62ad49b78ac695fb172c20b4af591620aa2578c57900e502ee08a8fbf224a02ec05a85a7029607a49ca81a08fc7080c50542f387c246fa081c2cd075e20d4081881905e509f62ec93e9213209f48cb47cb8bc61f8a081c833106a209c458937081cb051c9d8404d809a03943e5810293cb0e1c07a41859a8638bc0c28dd681c32bc407089e495e311b423c847b1a952bbe693818d1b9d2b8e6e381811a0d2b566b284671aad2b36025843e959701d40b34ac997963b3a093c007024d09ae13585c2958306a418081a295730d4439b8984955f1cdc1ef88dd118237ea551c38716790b6616c810b23b526169c58984952b033446d46339a2618ca4b2c5f312c92a161f18b3e94e729cc0c8817b1a2d29ce6a281791c01297e066896a928325043c349758da2207a456c72326c90076399801c914725d47f2823d1146445a38dc71b115901161e685ed24520112524c5d7133d28c63d1926e942f03dc47e4a1380460a3c38948d791ae25b24fcc819106a25b24fbc3e313ed275e1ec93fe926f07cc49b49c9819a1be249bc3ab1fb924261b78f4a914f13f48f544e786ae139a084c1090232008a1eec5ed1f564884912880519d90e2e1a883dc819328644538a1301920e2c34c833524f23ef40668a1b1406283450e84fd0d560ee44fc438b94260e2c50d80c90d32287435585d5140a280c1dc923e8d3317bc2ae438b942603241c5922d1d461e3450d8a05143a2724505438b819211ac50d8a05142a0f941c5446b8bde451a1c5c5cf0f1a3dc450e88c10e1e11aa064ca131436032434c8a1d00e6280c39a838a8d33032434c8a1d0baa3a8c19a8073140a282c362c7110766005234cc40f00e50e2e312838b115d103e2bd8a148193284c345878d0192286c20782c30da2037406f86111b89103e207877d0e323884329878d27861b1406389d70e821a646cc8d970e6a) (q (ReplayFast.packedGroup 6 0x294c4c180590802045c17285eb036610645328763079a267405b90b51af24ef41ab807314aa20cc7ec936f0a36222c20f81011ec61b3426487cb00e210a4451905f14a1106617283cf08a6298a200c323079f0f3c1eb83a905ca01642008b091ce6045c9b7851b083e335c88b85670ad20ea46bc83d71eba1e243668f6303c20334471859514da3f9454742e1879a489435b82e088030f3c1728401083220ca200c00d0b16100220ccf5d0b1648145624401a77a2a0a1e7c2e500b200bc0068419079e162c1ab857f080201cc41a88b1245e2e3c2ca811726de2e1220cc02f00b20b941d485f50b1615fc0398795244a105c7ac8b8c882f045c84d84d913390f3e5b687c316dd0bb67ac8a4c85cb00bc16c8a5703f628e216cc2d905ca2a9c176886715510bb616c80592442244a172c02f14820b6601781fb149a0b64527841724450b6602c802f03f6073e91081ce84fb008c080c14705b10166080802f246a09f42548a290b9a17ec43c87d900b109f6017810104fa48d417282ed001a294c54084fb0f8d0b962e68a3913a2122a13ed235143e2884516898111021eb43174101805e48d40808717148217349598aa6820300bc91a84eb04fa1734080802f0bea48d400683cf151215fc3ca807310ba0d5c50b936e84fb173401784170916203c5b04101805e48d4278827d08320f5c0068ac502022a2213ec5cd001a105c13e82e50bf513c601784eba46a1c5a065c1b901950f863eb87d91ec63d7443c85310bf50406080894485db173427542e590f21f649d0848b16bd09f65b68fe716b1080609781b722bd03a652b87511551032e2f185c3094e1f2a017c57f07c2032c017857f00e6211c31e800d01d217cc0a791150e6613c43a384a907b2483c4608f5d09f6296c5408a2d035e080417682e504f913c6065802f0afe01cc2f9814f222a1ccc28d856f088a49bc066926d1c920f443c388c50f5213d436c84f114dd18f6017857f00e6032c418442d98ea2302065c02f0afe00342fa807324de032c216851b0be6053c2b787a300e2036c9b284a701360df49e540cb8a3617cc0a7856f07e2032c3d1807101a618f2216c51b0be6053c2b791150cfe06d43b19039094a09549b2842d0f46131c9a5838500fd20c62f9814f222a146c2b781b50ec617942148831198e0b643d180710146284a418c5f3029e44540da851b0ade17943b184290cfe1d0c31484ab014649ba3e9c2cd06923a123e3c5cd150229f40578201113e27a238bca3514423f9c514463d851e4db21a2ce0d0aae3bf218fc133056f0d3416688ca850f1a945bc427f8d5e12fa0bac3a7068900be0ba802f00de162c5388ac704df3cec4db88c082eb09fc017806f0b1629745388b09094602a45da80f719ca49e455082871525052e0a583f1036a1d8c5da85ed056e0f34945826f02e9077636c894e829707440ee8145063e052a0eec3f10c7a07ac08381dd0b622792143c265074e0d244fc896d129a20d43848891050d09fe5848ce50b1609fc52e8aa11fce2b12367c3691ced17de2bd807287c3339403943458692275a13fc92b040209fc5838aa084ff08040d7800d0af201cc93c8ce51c922a3452b8a7d155e29aa0afca2502be28da01fcf3b07520f641a48f90803b28540fc8a46801b00742fb8927001a0074086826900e626bc9428ea3007d04369428ea305be08449ae85f5021a01cc13f8203007f15e450a400d85be00fc1a28ea3001a073a1a2c927003a0b7c91a803f80de00be1f8926d1611003600e802f1d46076400687170d9e07ec0fc803f15ee2c7c58c8269076e233c07ac70f002900fe00e802f001a1b3c08a8ea303f62aa45508a57076e1eac3878a8d002a00fc586402f868a0036367802f003a3a8c0fc82df0bea003410880f5143a281c50a8831141903d61f4878f12dd003616f85f5003a0b14006855103b20b1408a949722f64b641dd878f0d8e277c3a48dc101ea48e2017c01d03b20b3c1dd86cf003a07d416f836d058a00bc00683e1036228dc51091c1076e099446087c7002a0b2c384870f12291b3e493801d03f61b3c5aa8ea328351b3e4938345803a076491a42678da214fa00ec2df003a084208fc3df0df100fe1e2836f023e000c8b8401d807e17d43c7801d006250e442e403f8062007411089a31245007601f801d039d047e1b783c505a6407c0d09213023e008a00ec01d050a0d141d48d7904cd0d161628912803b00c400e811512120d12121cd351531007619182430d9e1f4c1eb80310b164a844198f5d242234d463d8b57003a2d223e9c6cf0b160f3c56246cf8fa60b1436747d38b1610641628be68ea31f0c553462f8ea228a21a2c58b1129090e01f81ce847b055458441c585a6484c08481a1837226f207acfbf22f651a49c1816e807f0fc401881c505a6053431783632426434411e926d1f3649c42d880d30212068407a863d007e449c1864237846e09820e2c3f1006249b4491405993762a7a018c24305be084402c85f50062071416190c110da27544e141c580b207144bc4243806226ba11dc3ed04760d1205dc23d0689022e07b808a80b300c402c857f135e09a459487d315f630e45984059806209a4493805880630bfc29382df017615fc039851b10ba116c2178e430062090c7124929a10a502a05dc5f505fe02ec493c2df058a) (ReplayFast.packedGroup 6 0x285201ac02f001a080c27d83f5006201cc232810d141607ec5029279141a0d2449d88d7140d00c627d8502803b523c039400d803a13ec01781bb250a0b3c1f581ff0afe01cc49d92790be6003401a8a0c803b00c427d801d00de01e4017809716160b0c0064097805e0b3c16f8097140501e6017807901fe0b3c04bc76902be49e44d94079805e2b5c13781f480df007427d9285005d007600e82c5003a13ec018807909e2025c3cd80d3001a29f4037807324f217cc0ac847103da0aba037c58109e1007627d803100de035409f802f01aa025c0fc80ff0b9628f451d83b30b0201cc79d88c1116244743b7801d0e124d942cb866681ab172c06a8d9d1411035607f8a0a80df01e403784fb0062283c2c0807324f21394546407989f64d74017403583d60c7c5854031806213ec7ea4031805e00c403c83bf006a287404b81f90fb621ac05b8a4f062a26ca01ac0350c2624ec5788ac680f32aa4018c0310a1e0b1427d857f00e624ec3f3802f03f2114c4718a08806300bc94384a300624d7450780970f3602dc52b807900e617cc0ac829303d22a545354079806216045074031806a409c456402f805e13ec018402f80f200bc2cc841880f3084403c85cd005e24e453e4079805e01e4512402f805e13ec18784eb0b32162c2bf8073142a2874196945c805f13ec09d802f07d210c4134857f05fe1664039851b0a0e17a42e68763005e122c0da85f30b86276c25284a70bf621e43ec948901ee250c2a4843904aa07bc06a8293123e19fc8d4426980f215fc4bc84ff13220ebc2cc88250fc62b6c1668d35069a1654460826915b910c627d813b07821d8c2bf84310a0e17a403982ff131e146c28e859909171734245451d836a05842f985c3222a129439f870689ff025c2328ae0827713ec21885cd12c20f644cf85cd13b604ea218c57f08620c3e03c8fd48423084401740d381a64dca134c81926de4d5c9b240798b3201e2108c2c3006901e603c84fb083101e6017830f09fe184c2bf807304d2084450289db14363d8436892b3240a0334973859f118a4dcc09987a909de1114a2e936f00f209ea27fc57f086201cc50a82110b8e122e50292b314350c3e187843112f2283c5038fe714350c3e27f848b061d13fe27f8431141e4fcc50d44ff85be13fa017c5990afe00bc2188a0882b7056c444413f812e073c4d9402f8b3200bc27d83e3027e1b644ed904e89e313ec507402f89e200bc287c57f00e608466728210805f13c42bf8979005d0c3e85a8a0e805f00bc503830f141d141e232807289ff15e454190b5154113ee581803489e313c42bf8979006a1f9a27ac7eb118e4702278c4eb084229dc2788979006a16f2278d2b30b8e04fc53884f125d22822278c8ff006913ae2328b0889b3459452044c98e5e28d2254ca9b239e2a42245d027006911c65078aa105ea2a32232c269127600d2229c035140d10c64bc8034885b4e4c51a441f819e288a038c07108e110660188a0a882f0efc3a4440194d6033c52043f98b4613ba0fac0ff07f207d456c43f981fe01bc57243e1939249ba1e7c0df08c90e0e2f285490f021512198c44528950c8e1d691f48197032c3e5410d821a00c20e2c36303890ba660f8ae285c317448fb40718cb601c215bc5f30f6108f61d382e084230efc57e41d78be20e0a0eac1fd07f1073e1df81d481ff0b7c108409782e226ba038c3970661016633f87ba806b00d4038802f00b228e42e681ce8117499407f407180b200bc01a81f5147100d602c8035012e184c510405980e201640eb81f50b9a21842fd887710f23d743ec9017240a2af2038c05903ae025c038857f03ea173403983e101164dba0ebc035012e016430988e3058a288a038c05900e216540fa85cd25662aca0a0c2c514ed01c601a80970c263c8a02cc02f149a08f401a809703ae016401783b50b9a10c4522857f028201c4216936e847b00bc01a80970c26287a0ebc02f03ad01c67b7823c80b300bc01a80970c2601641b88071047b0b1451d407180e23dbc36988c5113613fc3338093035204cc15b823d147d023e0478f7b00450b664f7800080b300340178035012e184c02c4097812e0c8a0e7d2b314c5025e01a858b158a00bc5239205118a3dcc10282c514e101c652681f51469016651e81f5144901361a68c54806b00d452b805900e200d416c81cf012e045c2bf80732136108c174804d15510ba62e4899d015212a4437420d9eba482c03941cf806a244a04bc071006a2a7a026c4a9110500d6106804d03f6073c01a8096841b00d40388a5a812f0034529404d806a00bc51c4035809a07ec01a800d012e073e4e283d703f64f8a04bc5c90752141c544404d806a2c24017800d147a0d5c0268a4f223619844578a3b1eba025c2728a3f27361b3a04bc1551171013601781cf00b1011e0aa8fa0806b2c240388059005e00d452281fb07ae100496d870912a62afa01acb09075201c402c81bb02e2003402283cf0802149c08b909b133a011c06290c3012e2a040fd85f50f2a21842878dbb1bc2092c10682e9006a01344b8440180e219ba1e7c071005e2912172c89905c30f4c28e40e986d22682038c02f00e20b9402c85f5148203a43ca92250b162a8408b82e1082e267403984d309b246242c18a8d153a040444689e080e30f3c0178a39001a)))) (q (q (ReplayFast.packedGroup 6 0x9a60068bfc84cb00345cf422d813a09740d4421187ca20b446087e518f6077c39989ce8407039409741ff92a221320fdc11d0e4615220fac6a91a5907be2f08fab006107b62f7864083a3231c3f588c50f52033c36c82f3066213da0cdc5f10fe244241fb414b8eca1d9c12740bd8ba602f2094d3d51189041e2e98106822f10bc8f487750a89041e1ab80bc81af07cc85a40bd83e62212044c08916d61c3c5b740898e221c52018c0310112035a04ec0b7017900c65da80310946041c04e80d3810e222205ececd1d761d5c79740b78e121d3c766875d1d790276037807301ae00c42f0809323b900c603780730366035c2f785e10ec643cc02c84a3250e41442e185210a2a02a45da9221079a13e405e809d10f61cb429486a509a6011c06983d10062260c05b835703a102f602c814b0591027606b84a30bc20f3402c806f00e643cc05e852909a617bc3528bb5022e066c1a381b30ec64a1c82885c30a2a02a491084f906d202741e881ed006329045508031153d02f609480d700de01cc2f08117068e43cc02c84f906d202f41ec81ec817b02f43688aa68253035c910806f00e606cc2f785e10ec643cc02c84a3250e41443028775176a045c0cd8347079a19040ff842906d202741e8812903db260c0e8c3fb10663d747b8875b241d04a652b8aa7153e04a439b8a8c822f035c2f0806f00e643cc0d482031116143206bc0d704ba01bc03980d7022e053c12d81a8822f045c02c81d303dd045e06b922104221e540fd8cec81af045c06b805900de01cc0e88847068e07ba0e8c0d700de01cc08b81ed24f239240e841ed868e0da40068a87154a2b445618b7318b1045e0378073045a09940f685e7022e146c7e8887d0c6e0bdc0d28153111107b600681ed01ae1cac5e581f50ebe3cc2132c093045b00340f680d700de01cc0d481ab02aa045c5dd81f483db1e4c06bc21124422ed403780730f2a33b4912865301ae06640f640d780b21e54108800d24421ce41ee8b4b01ad08462518bb5020e488402c83cd0bda01bc039879519da49d4071813125d622241ee420389464a1c5da8107045a027c91085ed0ec606cc0d4914503ff126c3da849883f749d433640d781ae2ac20fcc4cf235907d6006872b159107be006802f150e29845258acf15a20f5c3888f3683db49d439686fb08aa15ca04ed469018a027416e41eb801a2ac20e9c00d150e0d5c552405980b20b0c02c806f00e6074c3e7827883a701643cd806f00e633940068abb14ea292c4fb8ace82a300345438aa5152e0d240a841d1801a2a1c53a8aa515a22a5c9fd8ac282a300345438ad1152e0b84561413b801a29d498a8a4a817b2a9c52088ef1539016605e805901131784037926900e501660378073017a09e41e485e111ce1e6c0e987df21e617bc2ba852f0ec6004403780730366143425592eb089a022402c849910f60b8a05ec2c101790436222856e817b00345438a75154a0e9c1ea8357260d01e61d382e480df01bc5d3813a80df01bc0e88078816f2a045448bdd14a501e603c80bd016e1e445d9806f0b0629fa05ec0790f36043402280b709464884037898324320d4405e8a7a821b01bc53e407980de02dc0f5807921ce13e453e8a8b1512488c5294079816e01e403788f32442054408641eb816e01bc03c80bf204e0544813810c82a328f45408a8307b227fa086cb69176e145c5dc40e98be22362037c06f058a01e2037c735016e15440378745005203a43b487910bc21c447a1872b022e409c7e8948521ce18142d885830a8e199c267848f28d24e0c9c440e9a91e01bc05b8079151a2aa41a688f318aa2902037d48f00f202dc074806f0ed21cac3c8800f211204342bd8b7a821b39bc84485830d8a199c2e885d517662f82074c5e12442045c3c886050b62151c876865921b6240c394406fa91e01ba05ec0790aa2407c1b480bd1112021c909815105b603a205ec079046a407c5da83cd0ec60fb484485e10aa206cc94486c325160dfc1ee82bf0f2e027c36585250b861b3c7e185fd0dca400424b918b01d102de0068a87017a02da081c3b307f647e42d08102816f523c01740ad87b202b203cc079021a2e9c533810d174e01e405b81d18c26074205bc0b703da07ac1d6810d174e01e43fe8a7a83d704345d3807914f902de0f68769021a2e9c03c8a7d03d6006c5408a83016e3f420f6c10d174e01e4545922103a107ae0868ba700f22a2c0f58a5313fa02a47e881d083d704345d38079204e07462bd8a8282bf4c843b7413f801a2b4209dcea3012d043603c857b01aa03fe0068ea3158503560068a868103116c04040d389460f342f681b3121901e6a478078816f074405b83691efa09f203cc07914d6184c06a407980f2034c07f87bd0152184c086879b076615ec56288d514b904361d9857b158a504455b40ff81a60ecc553857b1542409c7e88a5701520994405876c80f30034552861300f1034ea4780d281ab15ec53840d381a601bc06a80ff0f1a240206ac06f01a6035407fc6130af62b1a06ac78d20e60f72069c06f017b184c04bc00d00f315ec561406f9552488458040358a560fca018c5cf178900be552800d89f600bc006820303f60fd49428a05006201cc23292790be604345068a0b069200d4504815901a607b405e928721fa18b450e80f705c2) (ReplayFast.packedGroup 6 0xd9c0aa80b11eba06a42188c7a817b00540ec82dd154e0e9c0878a3521060d5c85a8971130a02f403981330e661fb4562410f81b2286c00a82df00610366145801501b21dcc54c40d985ba036455385ef002a06dc0b882df037e07c451a81b30bc236fc3de804306a6180c235810f04ae1ccc3f687f5097618fc178893311c2027c4ef86c70b86064c60a4257802a06dc56982dd18f6166c460882f11624f5c55e41bf802a06dc56980d9154e0b740df817105be10b40d985e11b7e1ef4021835305ba17bc12b860286a7146c291812c84af0b742f7801519ae22bc80985d5157a131447541bf85ba17bc00a81b7037e2b4c38882df05ba48b49ed40d985ba17bc0db8ad3002a0f5c0fb80d917ae095a14ec1ad158907fe1f686b2836f11ac16e829d00e617bc0db8aa703ee005428d81fe853b06dc55381f7002a1bb4a3d41b7836e0a2e2c38072837f07c48a38a34836f0b743c68593245a2b1205bc78d135a1df438c851b0bde177c92e87630b86130c204873f0fea112c286401585ba2a2405b8aa7002a2b4c3be8723158a01a62bd869900e500560db8a9900d22a2416e8105002a122c50d40b7816e28d455c8a99036f2a2403481b6816f0b745448ba714360a2c56981bf016d0a2e16e806925d201cc2f7835b07ca3f343428257988a2b120dfc2dd174e286c391846a836f0a1424840b785ba2a245d38a1b00d217840df8ad328de041454c82d3078a1edc05b8361061102de05486a5151201a414e828514c620e453b40699512076416e806907ea07dc1d6406995120b740348a350bc23eac751846b143501a60348aa706a60de446088b105ba1df45698a8903e23b1450d898d158901a60348aa706a60de446088b105ba1df45698a8900e61d142bd8ac51d4628d40f88f8514360db408e92fd016e095c0d54069954e0d4c54483bb00d201cc2bd8ac509e63a8c315406995122a9c1af835307760b4c184938505120de446088b1051606e40d981b70c7e008c51a899703e201a40d48a1a85170b742f780030efa2b4c1458a6313164d6455e8ac52072134426090f486f32a241dd8d3518f62a6439982d306be269c120830886a72a9c544835306f231ec39987371532258c0aa8a1b03e228d4751846b8b262b121bcc2dd06a617bc38488c111620de42358a350aba3e14569446b88d60b721bcc8c51ee62304458870915120b743c68ad31f0a28d47518ac51de64d641bc8a6305862a1453b43538e122a2416e807306a61e349058ad3118222c47c28a351d4615ec562435380e61cd43848a8903b20a2454c90ff0e8a133c56984e5143605a40f88353146a4cf470144e595120a2454c925707d230c453b44cf8e8a43fc54c80730e6a2a240ec82dd1a6a230470e88b102d23e14245cba714690eb68418ba7143506fe1eb8a8905ba0eb42458a35174e286c1ad8c791f9a06fc0394491884229da18ec48908a906fe29a8ac4802b122c5538015040e2a640df90610922286c07b836d26520c7471b4491a6fe04cc54c906114360db40d2448b87ae0ee424583ff106a1f644198f630bb22484248807328f63d9c0ef9293000912461dc83ff106a0b7441692931589122e1eb8fb4802b1da456985d907720b743c8848b158a084403980150d8a4624974870915122a644698a1a89170ee49db8ef3151222bc4588f5d06ea090a238c15d1fc10f5630490d70c050c961ea832488cb159448e85c288a71b441d581fd1fb10ace0da918f0b860acc35091d888631ccc01e80e5209110662c9826e865b0cb4162841908621a2c51d4431858a0fcc53c441987e60b1453c82c508320b1c3c683c106ca38843be93c30a9e037c53481dd1d21106616281d901ba037c71086a50bbe1e341e081410d6e0d9453481dd07ca1cdc6e28b791e8213a4098867f1e1d0fce16282c714a20fcc0a082c7058a106421883b70d5a29c40ee8a3b0ba21d52218c7690be23ef40e783eb25aa4f349b0949b08621b1c2ee860488631ab47338d931bce06f4511441987e6050416382c50ed21ab420c80df17661b1c4f844198ed248b403986ad08321cd406f8de51e723d04476815d0e81106691680730d5a1a3436886f120b50fce162814107e6106445792091eba28ec0e78a2303ba3fd482d84f921ea01ca20ccfbb0eda288c7518a6687e7101c1db81410d5a0b1453885d108320fcc51d44198af601cc936859314110fce0ee875482bb185c0ae43dd92e62d743568b8886ff26a45c3433593be388416d82930d5e0b72198c39b00060c1a155c2ab065b0b1417042ab81aa0aac14981cf055e30ac17142ab81aa0b8c0e782af00b209bc1878626839f0aac67281cf001a17cc30f8335063f164c16742ab866a01cc03781918b0e09ba0c5c587001906160c2818b1a4e061c685418b831606446e7422b917e4ee20e9c02f03a60d4417141d3863e09bc0e98347022a0d1c155822b055e0a1421082e084570b4c11542ab85a60d1ca57822ba4e21efc9b180cd04560aac170411580de04540588072863f0d6c01742918922010422040c993820f3414884a281770fb439f80ba801b0034064430f801a27ca17fc00d0f810b96006891885c7003454b42e1801a29d216ec00d159d0b6e0068aba859f003456142bf801a2fda157c00d1495082e006820a85270034530427d801a28ca137c00d1431)) (q (ReplayFast.packedGroup 6 0x349749061151e2a7405b807289ef07bc51540fb81ee36fc07d417782ee0032279c5b30c0913c684f948089d71fd425d8d30884343cc09d43b583e628da172c1f703fa287a155c593154109f621f949d0879079e9948bc883a72ab42c98a10829b199c09dc745230e00a204bc2ab0029022e00a87e900b201bc7df8073016a1af442f4015811600540a6809703a60c3c161813a83a70a4c157803f10260cb2045c1e70aa200540c8814d012e0abc13e82e503a60354045813f07820d920f3c015029a025c0398735065a0a8409d41d3802a06441444015829a074c017827d002e20cc7ae9387002906463ca832d012e0abc210814d812e52bc2488097055e053417088e3052505364878097829a09f404b802f0756074c93c8242829b025c2754139877604e204bc03f07d6025c171819104de053467283671f36079c03985a70b66033419686d1103e0a841f1829326c24f342c186f9077a07ac16d8749011e06a485f809b124a1ee20c8c097021e0b8a04bc03f04fa1cdc1ef878711822064458809700e63394137859b03d60c7c672826f03221c243758f8501aa1c8c09f419187be4d9416d8a5f0df1025e01f832d03220f7c39b8787118222c40d782c706e20a4c1da8fbb11ba1d3409f80d5059630fc04b42578bb2095a275c02f04fa0eac0e982e307a60c3c45a44e5805e0c3c0df44cf814a0e8a264d2870be620f445081e88963037c6d4449185420cb208ac3630229122e30d94a689072c14893446b83e24e4a230cfa9240910c61fb87d0885b19a48ad4415954207f4517440997e21abc5d143f789a2012c7b443ef8faa18121d6c7f501e246a21cec3a90a660ff21bcc6bb0a990d3e1b0870a85e3118496242e99752033c5c142dd85ba11ec23c84631ab10b7656a847f08d23bda15bc6d1007d0a7669481811be1060e6f881831c610a660ca817d1c0103b625780ed22525102135c5a9232506362418eae82ef307c174818d02ee343212bc6ab1d2618920e5c2990d8106de1ce826a80ff480421e8f9700fd05062d590e2824b0a3487940bd995e022a01fc025158a15ec01f4015807e0b7400a8a4d017a2b4c3458aa70756050490c403f85ba02f45698015149a17c401f855d154d00fe00a8a4d00e649e454c82dd017a2b4c1fa83d3007e286c0928a3511e6128c0db8873059106de0398015149a49e401f81b7017a2b4c54c83d31436049451a84a3002a293416e85f103d2026c06688f314ee009483381dd279a036c46d8fcf00ca298c99d8a72836f01cc00a8a4d24f24c0454c403f802a2934724803e824b009414e403f802a293493c8a9907a60b7405e8ad30bbe43cc93784f9019a0b7400a8a4d0be2009456281dd1e16128455e858f105d009616e80bd15a6177c3b18015149a17c40da868b154e06dc01f8a3503fa286c0e580730a3604940a7926f0b8615bc051802483970b7400a8a4d017a2b4c3458aa70282095c90c403f817a2b4c01f83cb002a293416e92211d46128c5da815714362a240e58a99102e01ca0dbc2dd002a293405e8ad30d162a9c0a0825707b20ff44198f5d238201cc0db92f11531095e16e8015149a02f4569868b154e0eac1d38a351d462a220a0c015149a0b741a8835b1532422450d403f85ba005452680bd15a61a2c553803f07de42243fc8a1b146a06dc0a041bf87b24be20dbc2dd002a293405e8ad307de1fe451a908914361a2c55381610fda1ccc80888cc807f298c16e8015149a02f4569868b154e0ea454c803f14360d3c0db80730e6e483c46487ad291a25b40928a76836f2a6416e8015149a02f4569868b154e00fc50d834f1292298a01fc03f1532298c16e8015149a02f4569868b154e0ea42f88641056e0d44121403f9532298c16e8015149a02f4569868b154e2af40df8a35036e07f450d8257024a088453b803f1511095e54c82dd017a2b4c5318015149a1a2c55383510752090e90c8072837f177c1e69221250e128c94490b1107a24ba0dbd0170fb220d40dd84c8824b005452682dd12f6392451a81fd143502f609280bd154e0b7400a8a4d036e2b143bf88af1eba164c50d9089048506de16e8015290a29320a0c91700e5049605e80d98ed21e4205ec0d915121c4405e8a1b06b2005452681cf146a03e42ec812523762a62087d2790515036606c8ac5017a164c50d40d985ba049454c80d9021e48b40394125802a293493c8073017a161c50d410f802a293416e81cf146a0ee42ec80d900e6043c7b487091cca1dba087c2dd002a293406c807321ea13e428d83df0bb6073c51a83b91f7a03341f585f1036a105409283f702b2028c0ee80df0b8623ac69a8f0b184e2af42588f5a81b302f416e8015149a0c4c2ed81cf146a0ee42ec948b1f7a01b42a8815f02d61c2407580f30a9102f600a8a4d039e28d41dc85d905ba0fac672908900e62a6405e8a8906da31342bd815f158a1c247ce825d013902f616e8015149a422454c8ce500e6073c51a83b90bb21c440af401585ba005416f80d9143602f40878a3500de184c0398ac50d322b4c39585d110c6404c54c88af06ce05547ae81a918f60974399809c821f043c0db8ad2821f043c03980bd028202f416e80d91436496c6188a98836f176408780730d8a0052087c1bb01b2286c16e80bd002a17bc34c8ad324ca3e4c54c88af07ce) (q (ReplayFast.packedGroup 6 0xdd48c2414d83d61e341e7412b8fc222ec3eb8f5d025605340c881e7004228ac5c18fbb16b63dc41618b6483cf03ec06087d71ec61f640f58021145623d410885031785064609580fb01821f640108a2b029a48345bf85031781053609580fb01821f645e48503170904ae09581eb01f6053487a834e829b07ac039857b029a176c556414d83d642a4095c1eb0be213ea07dc0bd142103060f580fb018204ac3eb8f5d017a1a2c0a6819124162c8a0c8c0fb03d6030409580bd0d1605343eb8f5d1ec623d49028bf8829b2bac2c38b80825702f4593858717f503ee3f088bb0fae3d740f58021145603ec3c68f9317fe3e345479279240a2e1207dc2df029a02f4010812b03d603ec6e9414da45a07aa060c7e1117600847c98a2a817b07ac05e814d245a1a64672866703222a3c0f3836d049a0894060424da1ee094c44341e7829a339433381eb0d3202f491681e683230f9c1b38749051205541c3872b03520cec1268886829b07ac05e8021145605340c883e706ce422492d8667156a0b7c3888bcd1cde2f3c120841083cf1cac2768e6e8323053454782cd069a07ac09d866729163024039414d817a079c333819103ce199c0f580bd178e05343a4925b077a2f245ca86ad1cce11c41be815d11da1d0413b414d829a079e0f580bd07d6521492b80730af62f020c8c289027502f605e878d032102f62108ce500e602f413485f10af62fd45ec8730817b10846728073017a2a3c0108a2b04ca17c41ef91c10af60e0446088b1258a0b1c5d08b9d057e079a1c0c021145647042bd89e3118222c47dd8bef17e60afe1c0873084cb00845158ce5017a2a3c01f826527ee0afa210c0bd0cce141c287826917e217741c084208a1f141c3c78667017a2a3c0108a2b027617bc4178b7d1a6a08444608bd117d9141e55a80bd0a0d099604582648a0f199c547813b0f1e290c0108a2b1a6a272c10888c117a22fca05ec50703221e34844850f156a199c52180211456081c4e589d9017a2a22287c667004228ac4e68bf116fa02f41038bbe832300840c84507804206442ee838121e64224333878d00e62ad452180211456081c6578a7e804300842f58409077e07ac283850f00de1d24039838121e5143e508850f081207ac0e7866700420ba627b82e88a1f10240e78a428a0f008420481eb039e199c09d84f78bde20ba1cbc78d1696181a056d22d0275008655981eb072e0084056850709ee4ee453f4507916e215c457802108121ef405483970a0e175425f45079eba10240e7920516f902b601084091d4602b42f08fab001a073c333839714862ab48078503820a0dd4547402180422ad227fc29b0d8d13de27b80ad1d4648ac5df44f78ed6404c3878bbf1d462fb2010c021227a1e3454e4397a27a0e5c3c6840980422a721cbcab50d562aaa0f3c4090d561ab45cd40ad8ba217545f6402195660f640108a2b242e02b2081c73500e502b61d583d902060ffa010c0210f3613fc52c402180422a3c081930080430f640818021015a003490b887e815b07ac8448a428043040c0f38a8f015a29b44bf841313f629fc1ad83ab07520b4c0068a2b00422962056c2c10159079e08181eb07ea041455c84f7001902b61ec810307da0a1411a80ad03ce20cc7b18f5d0e1a077c63d8397261902b6081834706ae02b45ca44ff9fce040e0f586670be2140c8448a8f0206177c27f84fb21e513fe0f586670a06422454784ff14560d441d582428a073e9427fc1eb0cce17c481984fb905e1432081c1eb0cce0fd40818fb9156a1eac55683838f225212081c6670be2040c5d38ea3064e0d3e2c98aac864f20bc00642fd874e1cdc1ec82fc82070fd40188a7f07a60d44193800d164e1e6c388810315f10c9e1d3873707a62ad417ec711128109de13b87590e9e3cca13bcf310ea63d0a0f3c1d90cce4a549de83a9172901161a7804503d612b40ec866704ee079c00682fd0bde146c66b87d7064d0d3e02281eb095a07643338ab50baa09dc0f3800d05fa17bc28d821119ae28ac45790131d4629fa193c1d90cce1e3443891471456175c78f8a7e85fb076433382e9a5d201ca0f3c3e503b2199c309925b06ce28ac2eb82e900e6470446088c70fb21fac9bf8133034a03dc08e948903cd0ba60ec866704222ad213bc1d90cce04ec11bc50d21e901160f584ad03b2199c0228a8f0e6e462463d8073118e17bc28d87eb26fe04cc3f6856f127a19fc2a78430808b076433381eb008a02dc419823703b2199c05b87d714b229fc54e834f01ee048c17e8a2a846f4ef454e40b787ca3d8c7ae937f0f0e482c09980b6808b07ac0ec8667008a1f949bf813311820f949058787016f18e4039404583d612b40ec86670fb2405c51588b120b201147b18833016e490c0228f63106612b40ec86670fb2405c51588b120b202dc75192211f5a2a7205bc27704d2179c0d981d90cce3a8c5e493bd17be0efc3de86132516003404f858717f617bc28d8678808b011445890591569011605b81d90cce1f6480b8a2b095a07ac1e6876303b2199c9bf813326f603342f381b304ee3a8c9108045001a23d48308073151e17bc28d87ed0e7e170c1c1872523521c7c12a90090d3e1a841749025064e08da05bc1eb03b2199c3ec9017145622c482c920511921eb44c984ad03b2199c0d98ab52442) (ReplayFast.packedGroup 6 0xfce00e85ef0bed0f0600e85ef00e62c0400e85f114820f942f780732382230445883f30b66169c2d883130b0e142c50783c11552045c5d943fd8bae28a21f9c01d153e12842f88a4107ca06c42f7807307e628a42eb803f0da213f48e088c1118a1f243d48ade87e700742f7807300de161c50743c1803a17bc03985b100de28a47c28f930e1229f408e89ec877b0ef43a4413f8bb61e341e0813f0c110fc6244848523290a361468cee876f0edc72382e51c790fbe1a782e11c750f761328e4e879f390c1a78e60876f0bf41a78e38875f33bc1d6c5a9051a2b9c4f343238baa0c8a108c57b04210e9e27e803e873b0cd4108c211148d0e36020837d08790e06189807286ff0dfc17482e51dcd0dfe76d82651df50df62ed928e82ff17bc135817f02490dd62d584f286d70c4c19a8b8a86cb043c01f435d83de00720dfc735037d0d6622d915886ab116c224408388b6020a010c47500410d3e2398020869b140401043358b1e0082198c46f00410c9e23d8020863f161401043138b060082187c46900410bf6233802085d3118c01042e788be0082172c45d00410b8e23f802085c311e40104071873201c2012c5d100490a7693784c881db03ac07641b7873e06da0cdc6a50669045608a829c824304840cd40fba28203ea16ec5ef07590b6e2ea882683f717940fd405b80b610b2167c66500390b2e07e82e6857f159438042af871a0cc2148c64f05210a4e07e946e84df26243984005877200120edc00703b509a68378f4901c1049e3278acc8027004c093426588da0082126c591004108de28d84bb222a05240654211945e07cc550420b930e170a0f5c4990116142c257413d8bde0fba094c03f0da2003409e850b004213e40f581291f1104f60f58313001a1e6c0e785e1007e180c30485ef0f1a01cc0b48d910e8a1cec46188c7140a20443f5813d282a38345038a1d076e1ab436884e90eaa16742af41eb801a1e6c50381eb05be00fc36881cf03760fd4162836b01ba184406f8da91b3e0d7441187ef041507ae505803f0f7a02a41d781eb143a1ab440383f283d700fc3de80a9077e38843c686a506ca0b144038afe829b400c0a641e787ba0dfa0e9c60b21e501de34180770bde40620c8c35b137d05de1ad8a9e82db06cc0da816785ca29040f88a2882b71d1404e415180ce4c4c7168166827f3d4c30292a522cd04ee0d5816d001904ae0d18176822b064c0be8d16821f1a3401040e181c2127401040ff8a0a008207ec5df003903562238020819317c400e40c18c820072056c3f10fe2007204bc7f527ba0fda045c49b05ba0082030c815004100be2128020803b00bc00e808b04de0054030801c8117045400a402f805e005400e80ff012e04fc1718d35118222c42c9935904de022c149402f812e04fc171801d002a00bc69a88c11d4622c43bf82ce812f00542f6801d1f5609bc030cea3063d007604b801d059e00540188418803b0074030813f002a02b42ea879b05b502b600e8061027e02b406a8711002a320404b802f260622bc7ae8f3b07b24704170815900e502b604b8015005e00c406a82af18761e6c63885d505b5018600a8097005e0354018826f06aa0e9c01f8061055e30ec4ee929480c3025c00a802f006209bc06a83a700c20b8c48d830f0e1202b2030c097002a00c4087826e803b025c01780d5003a035404b8015005e00c41378355074e030403080c9056e3f62064cc3b250e0562030c097002a00bc018826f01aa04fc03082cf17ae03f461d927902a1018609f8097005e0f6406a8015006209bc1aa83a700c204cc06483fd10663d8c9bf82af02c21392064c015012e00bc018826f01aa30ec93c82fd05c501860608097002a00c4030867d1875018600a813f012e00bc1ec829301aa00c41378355074e0ff41ce883305b63d74907873327e2025c01780d5002a00c41378355074e0f641fe88331eba483c3998fd90d9a3d8c06082af00c24dec17180cd11f24dcc316827b02b5030614982e1012e00bc06a8015006209bc1aa88d6812f00fc09582cf083200540e782af025606c404b83e7077e03540d9805901820a4c1968c470f1e0ebc150874d09460b2c1d180c901c645a2095c0d5002a184c1378359012e073c15783bf065a0a8406786d501ba12c4206836481f71ebc01840c1802a105c04b40bd8b360082056c3df128101160b08cc70c1a1e649f8402180421022012c70f02bd00860f58021004a0a2a010c021017a199a012c1eb0042199c2f9882f046e04ea010c1eb008a17c441781eb008a1a2c55a80ad01820084515869d256e009455582c30c4a1b7453640ad815a03040108a2b01f6312c55640fb83d6011405ec5f1017a0c9a056c1eb008a1a2c06080bd004228ac5938bf5132a0b1c5d14045808a07ac07d82e914850116521804503d60644095877d1c4202b4402412b82560642022c0451555064607d80c1004228ac0c885a51569064653f80ad815a04ee05e81d2815b290c0568289004228ac10381eb0f1a01145f881eb0f1a02f459392e909ee2fea056ca43018207ac05e802114562a3c09d80f7265202b43c68190815b02b40f5413b8276290c54781eb017a00845158f690e4608440c8c105164d05362f78ffd09d504ae161814c818307ac09580c10d16290a060c0c114fe1f5c7ae87d918f6))))) (q (q (q (ReplayFast.packedGroup 6 0x19c005417b819e29ba0a8c1670019052e0678a2303e629aa076c78d03dd01665d380588147066c363800080ef01dc05180ed095e012c221864f007211ba076c30d031e04ea051c07700720eec0a580ed095e0474a3690f706120e641cd80a3159a049c23740a3803a003429c84af0bb605440c185fd0902170c0bd81870ada119400880a30fe240aa0c3c40f02d223940b5417b803a3bd40bd4183803a42a4879816902f71d14081842082a30074674848f21e6056a0a5c01d0bb601dc01c83bb060e0c3409d82d50a6e0e341f8848f049642a40398745020600a447481a5031a00340c3817b1b9101de7458223003a429c01c82c52872037c0ee800d00ee103c14c818280ef00740cd90a70bde43d42ae848d0d8e054201cc3bb003a0a241f382d30f1a00e42f780770272000c85382c70bb6146c36389df009e050a09cc2d306be0eeca18813880ef0b1c03b801d007217bc144878d05a60f9c1af83bb0d8e277c027820b0056091c348825302964c9c4d3895502720c242b285410285082e00e82890f1a1b1c4ef835f058a054606f81dd1e4e1d7c7604077803a0a243c683ef058e1b1c4ef81cb09920914281403980720d7c274813a80730074144878d05a60d7c1dd803907de01dc0a882c703971b1c4ef805a82a33a2ca40407788ae132201cc01d02460a24167878d05a60f9c1af83bb039601dc2d785db0bfe0e8c49f81510566094c01c415187ce0d7c070803d012609148344077858e0eec091835f07ce0b4c00e82890f1a0b3c0e586c713be013c03b803904a609441209327134e116424c849b214e14e42fe8143899e082a03bc2d307760f9c1d1835f095e0acc0a886190916258c19e82b1028609d412284cf00ee1262159c247221a269a0a8c2d307760f9c144878d06be054419e824522c212620a8d1271f1e1a0433f811d022214ec9938499092a1b940a885fd0565072e03983a1073e000c18481cb0d8e277c39a8001221a330a0e5c29f0ca6072a167c2c7018d048e16282b7059e00743de80a9039e048c5228a4f14760f8c3c488c1007e215416d4123803a36fc09183e509ee29c455b80cf0df200fa167c01d174e00343de8dbf039e0b3c3c6933d07ce41cc06f93831cd63b2c815817b1c3113de00e8ba7093b164c0064475a70e1b447fc4343957e1dec53742eb8982012c8709448849717bc28d913f091e1cc2074c08d01d1002e2ed80950e4a002a10fc02b0d29016e24e84f705fa3b5a01cd2c70bf100ae12390010ca21534015824b04b6193c32686930c2e18d429684550622474401c821f05d60d0c02d8da71b6e368c6cd4343804234da02dc05b004235a2175ce971dca016c6d6421f8ffe40c410f84750ffe40c410f880306860bac0108d4085d70bac6b58db9109e3952296c54d0c9e1a4c12e857488eb4b3c754402b84ba091c12d864f0c9a1a4c288802b1e92474426881a9017a0cd450a42bd817a1842015c25b0d26143425686510c9e193431a8475005615e431a852d0afd00ae015805700aa14b474a402b8af214b418781931d4e39e401582bc8a5b008429685788aff1d7469e452d85ca14b469787a51a7d11d623a8021061e38e2271cd03004236c204dc0a30136138a2bcc5791aa20b946af4579861e008476d45758aea35241878ed28aeb00841728d5682f305e472c456988523db22a7c5ff0cf1153601f8693069905e670781791add151656690e10a7f185c21b8011204914cea478589243114c61a6921a8a5f07cc5ab42319d823a3c6ba8f0904623cd228eced9061e353a28bc2a52431143e3ba88488a0f141c17e82e31ab5141e6b8830f1e011416784830f1ae9140e2818d4d069e35c2281c02105c63baa267c4cf0b8514062808d5b05ca3532280c021061e3b5a27dc13b0f3e038227bc49d1dd500e6125948300723522279c37f1d02027221bc619086e12aa152c3ab054913b617e8d2089d713ac77483271aa913ae13280211add11fe23f8d2489d3094409c424d849a2a8200ac0150bba0eb4272c0bd00190fbe1af83bb05a6513480483dd848e269a1d6c01502aa0d8c1d681a8879f0f3c2ff83ef07b912ee1b18997048a06a200ac4bb002913264cb8e81134d12c62d385a9096112ee2f0801c896342b42b6449d869e0b947804491869a1b44087853e88c3035477b4315803a0c54a458461058a00fc30889751411118600e8315291600fc094800d0da2281c2e28073140a280c50e92531fe20c4c2ec83b9118228542858af4862b01cc01f8313003a12440068315026618442308a04881f05a48fe83eb0be2491218ac5f121d6103a04bc1ed1f7a1a2c2f881b521ea40e425384c1062a450c3588b050622025a0b2c6fb27a503ce0798164868b0d142ac85551c1112166b9834f1aa911fe1a78d1e88f711ec6d5834f1b6511ee17282fd1b5d11e66b982fd1ac511d669082e51a3d11ce1728d8888e3361c1a78d8c88df24f404e446da8420272234cf6928be27b2233c06f00e5116e04f845a88c71c0c3a0445f85fa0b94776445d85ca354a22dc4c50955112604d90a302b2036a223c5ef20710f761ee8e3c885b0fd451681ef001a07dc522442b816e20ca0c6c42b0aae0632212cd1d030237aa210c029032605f468c40f58ba203d220cc6090039105e94e916909c110462f0806f19de01ca204c4fd0cbd) (ReplayFast.packedGroup 6 0x7cc216404d804a11dc54f4025804a00340268a2d00da2afc06b828a80db000c2358a44809b0094006804d05be000c522801d0f7a36fc021858700e617bc1a980d7157e00fc66b88af0eda0b1c52d404d803a000c5228025001a07c451681b30bc21ef46df8043009a17bc16f835300da0b1c01f801d157e0ecc3de80a914b6066c403832c80db1d8c71086070b860a6c828404d804a0a2c00640258006291400e8025156e184c516806d00e632bc55f925b009a2a42036c01d004a2adc3098a2d0d322afc932818d1521009616f8003148a007429380251522496c1b38abf0e560ecc77988af1eba01b4516805903361b1c4f78c7a80db00740128a9124b62afc1d983671de622bc7ae83e70a4e0b7c0018a45037615ec0398155016206a463d803d0e66080a012c02527f22afa012c0690039000e0018a9124f201cc012818a8007000c5408025001a0d2c16680d9153e073c51680f9003a1a2c9c88abe8007036454f801d00722a441dd8025001a1a2c55f81cf145a17641dc8fbd291601b406685f1036a0f7c2c98ab70bb603dc03990f50a3613e474e803f24961a9c0cd849f0586170c00190ba81ef176c2a8815f02d61c2428f81110a91009600e80d9153e1a2c55f81cf145a17641dc908919ca2a4403980f715020db403b802502be2adc384915481ef00748448a9101b22a7c1ef8ce500e61a2c55f81cf1e5628b206cc0f700e6062c07b807301b22a0400e908902ea2a4207bc0d9150249e4548834901ee2afc0908177001903de93c8a91003a07445378e4911e6003451681fd03ad036600e80f7001a422454881ad00e6392406c41ad803a03dc006908915220d445d38c851459036606c8a6e82ef39241a140f781ee28b475189c681ef0f6400e80f7157e245c0d68073156e49e43918a9107ee00fc192815914dd03de0fe83f50ed205dc55f85d907b20eac00e88fd05f625dc07b8ab70e123da40df807283af18cc00641d181b20072090c01d11a20bd45168817156e1784039851b02420e1430a87b6824317840eb87f102424f7c6c241579c1615647884107a27a007205bc4e1096a137c92484a5062e279a00dc01d003601cc04b8a57016e281c0f78a21054a055c52e81d1040e28e455c810714aa294c1058a510443104c01f420b840e0a1451c4207803a42246bc8a5483a3074400e4157812e295c00e80b7140e07bc510801b00e6055c0e8c1f31472422472481d114a9055e00d8073012e295c05b8a0702ae088401f93f314a5055e04b8791031d02de04b8a57003601cc05b815703ee28e493c8a5503fa288400e897b03a3294406cc325007d02de04b8a5707b20d6c00e80d9147202dc5328fcd0d0a10ac52e40b781b228e404b8a5706b6006c039801d02ae02dc41981d12529055e2c98a5c81b3025c52b83d906b6006c039801d01b2299401f820714ba0bec51083cd11e6055c528832514a9081e01f86d11fb207464c186e90549036604b80d9031f006c039801d031e48b452e418f812e295c0c78a652832006c039801d1de622bc7ae8593140e07bc51083d9252607cc51c92791a6a29520c7c01b00e600740c3c5df19dd060e916801c827f10ac9de4097803601cc04b80d714c9025e00d8073012e29740c38a39030629541f2870f0ba2063c4578f5d0f0e1ccc0e88a21027e081c4b181f102aa281a09fca2114ba061c51c818314aa0f942e8870f031e22bc7ae87870e6604fc529846b140e05541b380e50c39074600d8073003a025c52e81871472060c52a83e50ba21c3c0c788af1eba1e1c39987690f7a36fc02181d10e56082c11183670459088e105801d0bde0d4c2b8420b82aa43220e8c12313a60a5a0c7c13f1f0a404c5108a5302460b4c1af829702c608e419d41839a6a3fac0c1418799ca164c5034097803a006c03985ef030e28e493c896b14aa03341ef803f012e43ac37c8a5a812f176c8549279006e025c2864187803a0f942f7803f031e43ac52d9215030d063e01f810f003a43d427c8266831b43d42f7815506ce3bd488a81a90cfe0c720c3d3b90c4a061c529413f803a17bc1c9839507a20fa41f583e714a228e452a8737027e1e343c38a65118222c40c18a5d0bb6146c2e1849f03a1060e00e8593223a3b145038a53174e288209fc3e914a200742f7922d14ba0cd48a3855d0c8228845328a5b0772504401f40d78d32007200dc18f0036295c0c18a5301ae28e490588c1118e22c43f5813f140e18c40c3cea3144104fe00e806f06da04740d28a21035604fc0338a651f0a1c24185846881af1cd400d8a57003a0fac2f8868b01ae3134a42826f0145035e2c38a068037061c53283f5003a006c52e80d7070628e206bd211118e1fac46087d9030e299400d83d90e6a035c1fa88df003a22ac50381ef144217640f981df000a421a0c3c0d714a6061c52a9211118e1fac0c68a3928f6281c4d1818f8af629720c6c01d211219ac50389171441061e1a8851701ae294c1fa801d03de3a8c503857d14b9035e2c38a070306295c00e81ef1442035c52a838b147217c401f83250fa6294409984b6830700740c18587140e01bc51083b1030e29942ec8caf02be28e48448a54830f161c503801d24b61a2c52a804d1471060e00e87090e221df453240d79442035c48b8a0681af007484480d71471033e0678a688017)) (q (ReplayFast.packedGroup 6 0x34c329837f0596097c06881ad01fa081c0d191070d91068e12882ca81a70b2c12f81a501a206b410380d301fa0ea41d0849503450dfe16580d1035a03f41d4839e8347068c3ae837e8753191c049821e873f034407e82070e560b2c12f81a5035a034c1cf8495074315ac04e439f81fa1cac84784f284bf03440d6820701a609ac10b809304be0dc4518839d06f90b2e0d58419081a0b2a1cdc3b5149d0e660258fb6872f0dc4165439583fa14f20d1c39505d2068a1cacea905ca3ab21c9cf9701390e461c882e105fa3be21c8cf0305d23c521b5c36b06260cd42978be2871b19fc236438b9dd60994789406d88aa2b9c236401d80da007209fc13f003902de05b801c81db03b400e405980b200721c1c54f003903a6074801c8017002c00e437d879e00721bcc41100390dd677a801c86c7279c00e435f86fa00721a5d13f00390d26223801c86871dc400e433b872e00720a6c14d003907ae0f5801c83db07b400e412982520072192d12d00390c761ba801c8637180400e413d827a007218bc3f7003909f613e801c85bb0b7400e4217842e0072186c43100390c2e345801c860f14d400e4125824a00720e9c1d3003909ae135801c8283050400e430399d6007217dc3d500390bd6677801c85bf181c00e42d5864a007205fc0bf00390b46475801c859f451c00e42cd8aba0072165c65700390ace294801c85631fb400e42af92fa0072152c9ad00390a6665b801c852f1fd400e429397660072146d1a500390a26268801c850b313400e42819ed2007213cd48b003909d6a4f801c84e33ef400e426fa90a007212bcba70039092e92d801c8483388400e423b8f6e007211cc7bd003908ce873801c845b422400e422384f20072110d0b10039082e6c2801c840f43d400e42038c160072100d0a9003907fe398801c83fb17bc00e41ef8bb600720ebc78d00390746285801c839b181400e41c58c0600720dfc5ff003906ee2fe801c835b177400e41a384ca3a9a0d0c1a11c8a0b9471d41a185d2099471c41979c8a0b84723418d85d20bf47274189934a00720c3c18915dd05fe00e85b5074216fc2dd85ad0c0a23ac3b1817f058e0b1436380df03ba277c673417f803a1d8c2da85ad24cd039e00e87630b6a16b430283a10b7e16ec2a7879111d6039c0bf807b081a1b8c605417f803a039c3b185b50b5a18141d085bf0b76153c3c888eb081a05fc247818d193e1d942da83950ec60e6c2dd875d0eae337466f88b3030d06361ca8763073619eca51831b030f061c19d815503320abc24141878ec6089449e933f023a43720bfc6e30cf63042073c01d0b6a0e842df85bb0b5a18142a7848901ce06a422c94a30cba327a0bdd3970dad05de08180a282d711f40b54175a3c6007201dc03b0005018624c806082d71f7c00e415f91f60072090c75700010406003911e81f7053c8d440719c6601c207cc2c501b903de0c9807b032e1092069c65512ad02c6087937880db148c4f3403b81fe00fa00ac0150a2201b200ac0f7006e01b401d81550bde17fc0238369039a02c48d489e7007a00542dc8523040203ec069850c81ef060c0aa80f7003a1044677828d034606a425883ad0e7e505c81240f782aa03661d7801c81570b8c0108eee80db10640aa806d015606a425880d1a1e6007205dc32705d209946a340ab82aa01de0bf801c80db05540368369039901b60aa911700da0d041b381250f2901b601b81550e7e159c2b090250022001c03480e1009a068c03684c709ae304c00e406d8f3e10fc21b90e080d300ac804404d809a33441718c0c809b0c9c1708c0e8077007401d925b031a013201dc06900761e42026c01d006e0554026872a807700740f785ef00d205542ef87750ef2180c2868077008e01fc036803b24ea11544f3407f808201fa01dc52300da4b9401d812f06d202c203bc01d0bde177c301850d006e040428d8f7f019501b600e803702aa0136560804d25f501a600e922d00d20d8c0c3872a80d3183c0aa83ae802b0054677815506c6073400a90f30ae61cf4379850d00d212ec3c8406986f20a4a026c1550bde0d8c0e6856f0b7215cc1d786f30606455c0e2836301be0914993899707221e443518280807300fc012c003000b0ee48ae88b71136215c457885b1eba1aac2eb81af0942481427e86d104ae3e9c2028f3b163a47ac41586ef09de02ac173855b00ba03443e283548007000c52280251502013454f8123145a24140348abf0bb200e45488d351182231c3ec88b10fd63e147628709156e01b4082931f000a4dfa036c0251502013454f8123145a000c52281f1001a0db408e80770a9500e60128a81009a00e454f4069804a2a040268a9f003a1e344388069156d01360018a4500da28b41d5804d004a2a0455c8a91050a0884537406d804a2a0400e8ba7001a06cc0268003148a0d6c0828a9100da2afc3b180bb10664a541d48a5b10da00fc4bf8a6e81770094540801d174e00341ad806d157e1d8c0018a45009a041454882d325d201cc1e281b31ec63d749bf937b241e494c09980cd0e661b3438d80d90342163411d8271017607fc168828125ee0b2a06cc003148a01347b1817b26f501b60268003148a0f5c00e8fcd0d0a10ac55b404d87ea00945408003148a007411981f7174e0032012c003148a00740128a9f009a) (q (ReplayFast.packedGroup 6 0x2407d813b009e3d243fd800728920d24260820681df03ec05d8eea801303ec09d810b009e002428683271dc5002622881fd01de09f40048007204a0cfc30b843b0a7a0c3209dccd91972193c14a410b81f635346b8864f0cea042c15c843e821719d43278c15009e3d243fd8311000e340422083490982359c852821281f7013c1718d4d182a0b846b387591aee474c685810b035a130407f9117000234e407d855103fa170c2b184cb1a29042e32c81c3087e00240038451067e0e52080d46101fe19fc7b680ef204a001c13e40ff835a13042b440fb80e61e842ac8d1481df15143cf40e98a3603ba073c0e71ac60ba46b740e7864e0c3c77f40db8e0a093a06cc51b042902ee33a821e815702ac242406d80da0b9428e407d87060732035cbb508061b1a029c36508c100ee05d803b03ae191c10f80530a1a115407040538076075c323821f01b500ee05d803b00a6192c804821f0a1a19d4323826b00fa068407e8775042a21241008073068a0dac3728bb480a7036c06c80bb0a1a0384035805281b702ec286826481b302ec286826501a609a205dc0bb081a1434a1781ef046609ac28740bb908620ec09d40b988fe0b8c0108e3c812b0b8c276408d9cb60b8c6944053812a0234272404d809a04043fd404d80a6114401b851b03fa07bc02685c30a7e10fc56680070535014e7cf843b00a610f430b82b9011502460fe81ef0e4901f605d8574808f059c0484027804e19cc02a80470e6a01cc3c8813c808f009c07e804701a2040a023c05504ba13e4013868700fa00fc9bc873504ce11d4039804716e101f6013825d04b61ad4081406d8a3a00846ae405580da19c412d825d058e0b140d48055029e035c0ae850101ba00fc00d81dd0d5a2574271406d84b609740d586730096512414b805580e61cd4013c0270ce6015412e845d1ac101560138673017201b4013825d23aa19cc67f86771a7619c46bd8055099a0004256807d04a634ca03ec643043a0a0c3f987f71f02224c36f86d30d2d0156674812701b1009e03686770ce600841878e9b1dba01548ea8d8b04a639fc013807b0052064c03e87b32062087400084cd1086036612d813a80db01b433982e9064e02e612e8d6080db19cc77e830f04ba35b202dc02f088a07f40d680c1003a146c43e8375052e00dc065401d84ba00bc17e802f088a01b400e8ce500b603e423d405b805e01b422283b7003a0dc406c81990732039c23980cd03fa339406d82cd01d2016c162895c80b700fc036801d06e20364046814900ce00e40178445035a02e4068801b09a61ab402d40e9866a28ba073c1fd003a0dc406c80db059a0fd40b881bd05fe00fc51b84ad0a1a03fa06cc01d002a07f4166802f088a15cc11287dd01b2049403680e7007e03a416181dd021e1d7479640e9807e057400d805b0d5a0cd456340e781ce0b9475540e7888a0b9c1cb40db8292019c0cc821704162224286401d84ba007206cc4d506c5021e0fe814f20cd0076036802f088a0edc1ae801d01d20e7200ec087011a01b4017844506ba039c0cc8077003a143406d80dd01b1039e0368259005e11141db835d25fe0e7206cc0b90591032e0fe86bd0aca08ba036c04108823e5c1488015005e111449e8911013900be04680870126005401782a300da026c1b8829108823e5c237406d80da021c01782a30126023404d82911f2e0d7412c839d110d026e10381830a36143403fc4c105a101b6017809319ca053c9368a3101b20e1428d807f0f2100be12e802f012607f412c80cb064a01b41928093010e09640fe835d06720cc40d681cd15ce115472e809d284249d43ba8109013649bc1ce40cb805e024c286802f04ba072c07382450126021c06d80cb02820b1419680df01ba11ec1b28e99054e3c0a065c1fd0a360d2c08580ca81b707f40d681cd04a20964043808d25fe056407d814f24de068c2b980db22ae026a0e5c2590126021c02c835d06f20bdc47080ed03950ce6049808d03fa069435e8563066200dc117433181261432036c2cd00d90c9604981fd0a360d2c0cc83388283097404983b706ba0e72017c02f01260dfc049814101a60c94198837100763aa43af8ee0866307f40e2809306fa09ac5188207042e0e72017c0930282034c1928331005e09741a6838a805f034c103802f06bd0dfe135821486bf050419280028663024c0a080d3064a081c198802f0005099613282e106bd09961bf82e904ca3b521bfc37f1dc10e661cc82e5069e377a1cccddd05fa376a1cbc2fd1d4d03fe04980d3095a03fc35580531dc600be04984ad00a6005410b802f1526096412e839707320b1c1a88aa0873328bc25680c714ba02bc2384397869e3ac21bfc2e51ded0d7e17e834f1da50d3625980028597107c50f41d38c9e074a139d28d04e50a6e0f7835f009a0024478425f869a00fa117c1ad03723f4a10ac1fd043e01a44ad41a78ca63e3a0cfc51b0695049610f8069034d034e1cb841901a203f40d681250752081c06983990c8e087c11786c703fa0a6c0cf82c305f5067e24b81a908b21ad422680d1035a03f4103814101ba223c0848003007e423c27e8f250eae3ad2092c0d1040e034c1cc841901c2067c0cc812522ae03440d68003074e3c5a0f4c03f09fa000a0d1c199033e07f401e815903d208549e6812e81a7) (ReplayFast.packedGroup 6 0x9c04581d100c2010401d836d24ae429c371946c8083000400e8041045a0c2c137872b0e8a09da020c31d0002009c04581d100c20074233804106ce0ef43a481ab0352031c1c4804b028e023c07c80a6808300743a28001004e022c0e883710dc60272013c371004e00748b08001035606a4075807508b24064020816f061609bc1c6404187ce0cf41c38748804f00748b08467000210340d581a901d601d422c8027035a074410080e103b605bc21789a7025d009e00e840d035201d480c86210c4611640d580eb0816101c0eb91610002009c070817f037606fc020816f036a09c425e85c30a4a00ec147852b28c5010600089a7160a0272013c40d035207a422c800109023ada000c01d00020d9c23381ab07ce011402880e504960f74013802b058e091c19e86ff00821b1c050404183a2057c0ed812e8003011400e8467004e00040e8815f0526076c20681ab035203ac09782c500810006022801d08ce014401582c7058a031c08180030292063c0cd807301460004185808503ba3654057806680a301641258367003a015403481d1058a0b1c12986c7221a037c0284059803a1d1202ac673003a106403e80690e8a122c89387411372125c1f3862903563dfc163804b11da433c101840b04a60b143cb88a9082e01460cd8058808b19d400e837100a206a200ec01d008a0854092821f0ac60152022c01d01ae01140f7803b040e146c243848d02f6062437d8288808b0dc402240a183360b62022c1ed01ae011416386c6808b0b1c00e802b03da024c0d480d719ca01142dc82bf0a42202439382d903ce0b1406f86a304c621a4196404581ae00740228487031224b43488093035205540f687432006066c12982c500b30774118404583da024c0d581e90352034c088856b058e066c0908eb2803b011406b801d005e11140fe81ef0076146c73d83750332082200ec04501260074022c371008901260fe819f087205c2022c0a103fa06ac0d48153008a00ec1dd8109009206b40f6822f05ea158c0658061071e13c2024c049008a00ec06781ab03d60184853946d019643da024c0450076033c22581a90ad605540a981ab013a0c1408c4045809206a40d580eb0142035c0fe872b01fe08e402280590226414405982bf013903fe39580eb025e012c1d08060809303fc0d48153035603ac05081fd11c207b4024811b02e10126097804b0092018488b826082330b1411f8260819f143427d40cb835606a40a9810902320eec0aa80a1023a033c0f680cb072504760dc81fd00c203842b1856b037e027417c84ce81ff06a40aa81ab019e01842b5809d05f2158c0a980a103fa07bc0c1894b037203fc2038182819f06a40aa81ab095e012c04e8565019e07bc08e818301e2101c0d486bd037202840fe80ff8816133a067c04b127a110a050c5ad02fe0342020c1dd01be0eec01d825700e601040da80c9061609e413883eb028a49140508285020649ec6798525045e03fa020c0730076095c06783e704960b4c09e83bb01ba077406f803b008230dc61a83a304c6089c51d822714e23fc453c404192ba416c46088b11d8a0102067c36d00e6077406f803b04ae019c0b68509019e1e2c39d88c111621d14764875d1e823e140eb895c82db00ec28481dd007648dc085c57b1525019e5138a1f059648da020c6b9148d00eea1c818502da00dc01d8041023a05dc1b781a500ce0a8c08581bb098214f412892fc821706140bb803b00b641bc0858233058a037c0ee8390830b010401d937d03f613341354177823a06ac1b6879102d905c60658236812b0254692830f1c8d05b60f7816785ea0e02085c36f021504ee6028028821709747ce40418082097408e81ef069616c40e6854b0e461e44020811d06de0694033810b033e41bc039813b09d205ba09dc3eb050a04ea0aec7910399010608e836f035500ee28681ef020e00ec9be811d046609ac1b6943b069601047ce406580ca112207bc167017a03dc0ae848906ea0a2a0b3c20705150576688842482b300a40ca8e028293075c0bb413b8e6a04ea026c0e1009a022a009c51b042a004a044c3c103ee14ca007c00f10ea02220a0c969145104f62bd8a2e8277117c76e834f1e09049e0c681968223022c24b804b03a503163e69018817303f4068407d83ae1062022c21708cd008e20180c50415008607580490045004e07081d1004201840cf81110512146c0f781fd00fa129425384c3098a0114009844f04aa08e43c88182808b067c1448061222e409413d867f160a0ac41208fa3009202e4023804506e60982088c2890e3a146c0f78111023a15dc35881fd03a21c9410a8061024e01f4010c13b05c60084659413b981e0d3c6034127894a129c127844f0045042e0f78111103503fe2bd8039958e00e4517405f82da3142004c0090a0e002402f850081df283c1208a1c80bf00fc94b812702160024077804f03ba03fc0dd803700be0b1412d81850a62283a093c0090a09042e0048027804e087a07fc30f1e1903ee2aa807281df00fc07786d11ae903be0048507252e140202fc2eb024d002600484230176140a004c00901f604ec08580ef027a445c74f81ad009e0c9c78984c101fe000402f87a100e61564708405f809e15440fe85c30ac63844190805f100243e463e874f1bc6474c794413d81de)))) (q (q (ReplayFast.packedGroup 6 0x45c5174011800e003c0ee925311921eb41e081fd08ce47b44af400f83fa001c233800f0782007c419899300220b045104011803e20cc1e08007001e0f9400b8347002231ec46387eb003a077a00fc1fd041900760998019803a06a2007c1fd000e119c064803f078207cc0398059007628947f680098582006a003c1fd000e1d140398735001e00a2003c023001e00b4008801900120f940038c7b118e1fac0ef8133003d003e00481fd00e60324023800f0af60f0450a948f1d46282a016c00903fa01cc0648611001e4ba2011c00900224c5c00c800907ca001c0f081e3001e04cc028801f846a07f403340198192037415a801903fa032449480cd0012001c0398341003e003c4fa8c7b118e1faca0a8a0c803f07f4066800907ca01cc27a937a803307f40648929280e03740668009000e1ccc3a2848b07da00648688aa3264e118c33982c1045226849b48053210d006606482b501b9003e0fb83c0801307f403980c90b0e2812003c0c9000e011c1a381fd00e60f0400492e90e6a261450140098192281448b8a1e800f00dc0048007001e08cc251923d0df9003e00481d1001e0f341e486c6801f169c00481d100d606ec00381fd00e608ec27f933d19da228493a80e3121604c480c802e8013002406481fd02d20d840038009003200b42d381fd0192106c1a38073219205d420183a5003e1cac0fe80730192003c0118e6e805b001c0048019037608ca011c1fd00e603240444019a88e2282004c007068e07f403980c90b66169c00481d109ba136c27080190f222ed41e6944713821074096890b06e6059493a9003210a40649d28ded068a014403d803e803f146400f81fd00e615ec58c401fa832285407a8a1c80330a4c004c00d001206ec12c802c801300241b0800704b2096c0fe812b0dfa022c485804b018900260068373288e09640f4879102f1001e12c8019000e06ec00480070376006400f4007800e096c00c80e1006e10bc0068421002307f4081400784b600640fe874506560ca4011808b01c23db4217808b001a16cc2db85a70b6a01f40038011019207a403080471bde060469140618466020c251402383fa06ec00c8381003f0744016800c8033096c0fe801900c210bc1c04019819207f40b4832f083601cc2d380710376022c03a8acb219a00640118047003d01c603080c903fa05a4197808104ed01860fe80c90b4e16c42a3807100c1020600680c903fa05a419780730a86021409d8047176a0202042c1fd0192106c32c843f09021062016c02d03e900be017855702ad020e2db85b5043502062d3840300d6277c0c38de6805b05f4016407b83d21e6c1e080c903ee241c51c4051807e003406480dd01be1b4430880511b3d018e5508a15122e28ba020c063008204dc0394063800205a43a2802f008210340ac40578e6e2a4a028c967008d0136286804c8093128437b404581d20d8a004c259001100f608381ad02cd00de0fe83808013002407384eb013a00dc78d83271ae500de17182e11add002601e8009006e11e4171830f1e0d00de02280ab006e0402022cc1d05c63382004c03d015600bc022855900e607f42b9911504ea144c0fc8009222e01243a98d7280930b8c7468d8f1d42190c14182ba808b35f41718f32807b00f40178557024a01ca020c001062900f605d812500d2055c039402f811e383c01681d1005e384c01e80bb1c1500f6222802f1c26023c707802d03a201a402b402f811e383c01681d1069e0bf41718e071c16346c849802f0e9500b60168e13010200f46e5807b1a3600b4709808f1c1e01142478e070ebe3814024800d107e210483d84891c16198c2c3835500c609246fe403d808a023c707807b1a3612240168e13007a010400685870ebe01cc702830100a101ee03d812b005a384c0478e0f00f6020c03084af01031d6470d4045811e1434707402d811e383c0228d1b011e383c2868085001a00040164057813e382a016c08f1c1e1234703802d090e382c02b824704b6094c0408dfd1c0a37e43d983190c9240c4150904120f1027e70e857301f502763fd8f49000e0a94a24408f89f21062041cd1b05c6346c0e88481011e381c70e809f01fa07bc6fa812b032602746bf80030972385c04187b3117a1ddc0d38e1a813f0bd40478e1d0cfe1d648938e1a813b010c20c8d1b05c6313c0e8808f1c3a1d6470d809d001a0de43af89ab01864f04702901b013e0c040fe81830ac202ca04ec0851a35023e24387531c2502160c98df480fb10a480d407783fa0c6a038c0752199019e1a090d1154601c202cc0010421015600085870629014e11d804680a30d4c1b14049833a0072022c4930a1901060cc801c804f000401b8313073a01cc024811b03fa05c200ec093003a1114017906e803b0074286805b0701007603b802700e601a400e402780ee01cc12f8344803b097c0294001803a0004039809306250006000801d0701000600e84670002009c045806103a20104206840b037606fc37181ab0352012c0758045025e10cc02882c704510146000802700c2010420681ab003a119c0d480eb0096022c0e8840b037606fc3718045025e14e420381d702fe056c04781b921c2050c74e809f014a03c416c829f0335011600e803b214e110c18481390c320b5c25e84ab04e200440b740418002) (ReplayFast.packedGroup 6 0x106003911521aa03da01ec00707ea060c01d87630a3607bc00581b3079a170c01882b304aa09cc94390b3251605ac31f81c88063146c34d8031084e036a01dc013006a28fc01bc00b002a00340fb801306b600fc49b813f144e1ba453d40358026002c00a800d06b600fc4228453144d004e01f800b002607a490d402b800e0b040d983cb0ec603f400581b7006a2ed2013c019158d004e0058003007e1abc00d86ab00321a94013807307a60054006835b041e1cdc01583c3006e0acc9be8709148e004c51781d5106620dc7ae87a7007500de003801907ea2b1c3c883028057002c00a800d041e000c01f86ab07ea0f4c0158a8b0f22293c524828d146d00ae0058015001a00dc1078003007e1abc00d80190d4a009c03983d307960acc0158a83148e29240098a2e80571c24160802700e60054005800d017a00ac422803d00160054006803f144a299c49881d4807b0f4c0058015001a000c524823d07b6288a015c73700160054006820f07a60d6c51e802b165605cc03c40378e6e208441b803d047a00da01ec00b002a003401f8821103a229446183d306b61c2401dc7610dce1e1201bc00b002a003401f8821106e000c35580190d4a009c03983d306b60fec1d282b310ca2b1c1838a8a804f002c00a8027001900be0058015001a0d6c01f83230005006600a8018804f0d6c9d983770089005600383f5002a009c1d583d905f613e401783510486002c0018e4924de07743c1402f87b2005401f800b000600bc1f08072805f0f6401381af002a08b40058003238200bc01d8b99152500be00a88c90f5a0f6401383ab03b200bc1fd402787ea0d7400a822d144e0f4c01f800b00060b540138a22802b00fc005800300520b0400a803707ea0d740058003007e00f4002839a802b005401ec03707560fd400f83ff106600f47ae9205007d00f601b83ab05d9005600380fd006e0eac1fa801f007e002c00181f3038a28ec27c86d3002a2f741bd8475270e006c3528687118a01141e587a9147e0acc049804906d211143714015807e1b4c08786f5112e3d74908933100e6005451f403787ea0d7401f800b0006287c4fb8a22805f0d441ab8a3d045a29ea015c03f14761b84998402997ba006a013c9c901590066005849c80270f2411d80b502ea010c05f887312ca077406f80650229002e003800b018200fc12f810f08e9002e00380c1070206b4009800b0032005401e4019803201540394019800e06b40e69279007e00040eb8019005e280c50e8a050bb20ee490288c11162009c01b8490803307b405e401383a20342005c03f0032002c3688013005200ac01ec0bd141d00a601f892303da053c043810f024a396a009c01900162a341ef803f0da21e2446387eb11821f6452084d9020a21449bf8073141e04cc1ae801314521e443b18029154208642e983c7007a034c159804b0152071c1608a56807b074419a4029800e016c103823703a20534034808c804f280c50a8ec51439004e03b803c801700fc0098041000207b4087800b004e00a4158833500ad009e01f80690da2403472d400b800e04cc88180470e6e00a40348e81004e002c04a4047807e1a3c51f402780d224f47408441076d004e000803f036a09e418581cf124607b4009810f004e00a403482bf1d02049c730807f076d009e02b87371d062a6c9068a0c8033009c00c81cf061600fc0238a9b144e1b44029810f04be0bc435682c7012d014e00381ad03a203440ff810b00e5011e00380c1000e06b40e284f9016200fa009c0070016026c0094019800e009c0d6803f151a00ac02382991f12230c46288111ee61ea402984b70442006453580cd068e07943c88a57021e28047444053807e1b44099814f00b201ca023c02b141e09340138a0f008e01cc01581b5013602440094047863e00ae00380c0804f011c0158a8d14d600fc520924d118e1fac4628f73040a0bcc52b8135004e283a015c03f000201040f681dd01be043c02980d9042a049405d802b220603cc220806c80a7037415e8dbc808f014c0238001004e2a3202cc73b04be03541fc855e804f001c0d681cd018200043cd83650f223a243848e75068e009c00c40478f360b0c0234053807e014c02c80470da2010400d81ed00c20f9492988c51136019c087825f0dde1a9435680ef03e228da033c00705be090427c828680c302f45024059800e014c01f801b00b2290451f833b00823e243688a4f03da2314356825f021e191202cc00700b20cec5078a8d0e6e189c53e8ea3055501660d682c5000e0572029c007018200fc0008491148101463b189348083040c020400f90b2003a025c1ad016d01161ef82ee806f0744154403183de4a42017c001025100b607683788047095c0008030803f0f941ec8a40803b0504001401785020a2421a84811f460112008c4810089001e0fe807303fa015400383c0801f06bc2eb84a10092154c4144007800e032400781fd00e60adc82d88c90f5a23143d488c7007e00440d785b307b20fcc523803b147a139c7958a390626293c049801d0006175c00b8048803b1afc1574017888a154c0af88290942000a008c0070192003c0fe8467143d003e003800f01be032406e81fd08ce01cc2d985a70b620f0401f81dd24a623143d48011029607cc1898b1d1b8a000c0dd87910af6)) (q (ReplayFast.packedGroup 5 0x146c0f78001001a48144fb88c5118e29e43d487eb07d213bc222837502664dfc0f88a3703660efc09182dd028500260058005000200342c98007000a0b3c1668303001600e2002c007002201cc0058009000600fc368800500262aa407e8763002a23143d48049163a1114066800f0bae173c5148aa10366128c94383cd053a146c16e8207052e0dd42e1814308b6414419b86290055003e003800b000600fc00486d1002a23143d48049088a230c410800f001a0014008807300262aa40c8876301fa29f400b86af14ae0f2c2c98aa10a360b7414b83750e660ccc099805f02860f4419b8b2b1519005e0058003007e00243688015118a1ea458e804900ba226c46088550022004c55484a103d223dc45384bf0dde02a4019809905ce18ec34484a3109628a445e879d035e09b41ac4015800e00440398009007e3dc47c483d1003e49dc5464013800e00240028a7d007e1b4400880730016000c35585d527720ecc45794110eaa3d745358a411f1212dc0b08a8c800b002c0048005001e0aac0064005800e002400880730016000c01f851b1d46081c514850d0bae0014554937d0e461a9414484230902229c2b686db10a50046005818b001f004400487350016000c0378a29007e1b447d3800f118d00460398013001200fc00580031ee21be446080cd10aa22c493784010022054c00a82c1002d006601f800b0812000a00bc00b0006002451485d7007e295c00e827e802b00240058003044600b439040118012004c01f800b00061be4066926f148206c47b8802307fa0042009c3d124da007a008c007007e1b4400580030942230446287c90f521454086804880130024008802707b200ba008c00b007e000c01480090032004c549876300160054006835b007e0fd4001801100c628bc20a80730bae24dc46688fd148e20cc0e081b5198e2034028886d019a098c1568a708023002400c80131526002c00a800d06b600fc1a18a4703ee25fc1608a7080130024039800b002a062a004c00700260054005851b0012006c2b6873f0ce6004401b8a3f006a005a008c0070012146c0058015003615b439f80108037112c33a801781220132008c013007e002c4f584a88013060c1fa87910a36002c00a8009012208540264009807649e4003803b0ec6146c0f7801507ea060c01e80b9002e170c0dc8011084e002412a401185020c5c144863f0021002600381ef0016000c01f804f113a1abc00480de802f001c0f783f5002a00f405c800b02a2060c01d87630a3600341ad803f00061704018937d002e1de412a86a1251a09cc02081630c7e1c4c0218021053e006c35786d11cc5) (q (ReplayFast.packedGroup 2 0x4002800b007e001c0128003143e08e409180a9147a08ac16d4001800a002c01f8007004a0004006858700e6000c13881cf24f2033408f8a26800f002c0028001001a161c03985930012075c001803f158e001c527827124f2033408f8a9a800f001c002800903ae00fc368800b000612840ff817f09f2) (ReplayFast.packedGroup 0 0x800b0006001c01f86ab240a231444d80188003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34660 : (runProg 6 (evenMask 217) (s34660,get4 s34660 0) p34660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h39 h44 h60 h63 h64 h72 h80 h84 h88 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z793,(R Z4716 u120 120),Z793,Z793⟩,⟨(R (R Z1631 u24 24) u64 64),Z5845,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R Z2482 u108 108),Z7349,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z165 u20 20),Z3764,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1113,(R (R Z4829 u8 8) u72 72),Z1113,Z1113⟩,⟨Z1845,Z6382,Z1845,Z1845⟩,⟨(R u113 Z2616 113),Z7540,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z478,(R (R Z4011 u8 8) u72 72),Z478,Z478⟩,⟨Z1349,Z4968,Z1349,Z1349⟩,⟨(R u39 Z2036 39),Z6743,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u113 Z2933 113),Z7782,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 Z574 44),Z4227,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1477 29),Z5271,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2249 44),(R Z6936 u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,(R (R Z4753 u8 8) u72 72),Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6042 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),(R Z7403 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3841,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,(R (R Z4852 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6514,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2726 113),(R Z7622 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z503,(R (R (R Z4033 u8 8) u72 72) u120 120),Z503,Z503⟩,⟨Z1380,Z5014,Z1380,Z1380⟩,⟨(R u109 Z2121 109),(R Z6784 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,Z7813,Z2990,Z2990⟩⟩,⟨⟨(R Z612 u80 80),Z4436,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5469 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2301 45),(R Z7080 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R (R Z4773 u8 8) u72 72),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1762,Z6222,Z1762,Z1762⟩,⟨(R u49 Z2528 49),(R Z7451 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3882,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z4883 u8 8) u72 72),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1951,(R Z6568 u64 64),Z1951,Z1951⟩,⟨(R Z2781 u120 120),Z7723,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z536,Z4094,Z536,Z536⟩,⟨Z1410,Z5100,Z1410,Z1410⟩,⟨Z2181,Z6831,Z2181,Z2181⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7851 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z686,Z4506,Z686,Z686⟩,⟨(R u93 Z1530 93),Z5610,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2326 109),(R Z7166 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3686,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1039 84),(R (R Z4808 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1822,(R Z6330 u80 80),Z1822,Z1822⟩,⟨(R u49 Z2576 49),(R (R Z7478 u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3990 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1309,Z4915,Z1309,Z1309⟩,⟨Z1974,(R Z6670 u64 64),Z1974,Z1974⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7742,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z557,Z4163,Z557,Z557⟩,⟨(R u84 Z1441 84),(R Z5218 u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2229,Z6854,Z2229,Z2229⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z748 u47 47),Z4583,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u29 Z1567 29),Z5718,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),(R Z7271 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z802 u8 8),(R (R Z4737 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u88 Z1643 88),Z5992,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7362,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z176,Z3793,Z176,Z176⟩,⟨Z1120,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1120,Z1120⟩,⟨Z1851,(R Z6400 u64 64),Z1851,Z1851⟩,⟨(R u60 Z2633 60),Z7544,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z488,(R (R Z4015 u8 8) u72 72),Z488,Z488⟩,⟨Z1355,Z4979,Z1355,Z1355⟩,⟨Z2047,Z6753,Z2047,Z2047⟩,⟨Z2946,Z7787,Z2946,Z2946⟩⟩,⟨⟨(R u44 Z578 44),Z4232,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1486 93),Z5283,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2253 44),Z6995,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,(R (R Z4757 u8 8) u72 72),Z934,Z934⟩,⟨Z1735,(R Z6110 u80 80),Z1735,Z1735⟩,⟨(R u113 Z2515 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R Z1170 u24 24),(R (R Z4857 u8 8) u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1917 109),Z6524,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2744,Z7689,Z2744,Z2744⟩⟩,⟨⟨Z507,(R (R Z4042 u8 8) u72 72),Z507,Z507⟩,⟨Z1390,Z5023,Z1390,Z1390⟩,⟨(R u44 Z2138 44),(R Z6789 u80 80),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2994 u124 124),Z7834,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4447,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),(R Z5547 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z7124,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1023 84),(R (R Z4778 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1789,Z6272,Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R Z7457 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z298,Z3886,Z298,Z298⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R Z4889 u8 8) u72 72),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1957,Z6588,Z1957,Z1957⟩,⟨Z2785,Z7728,Z2785,Z2785⟩⟩,⟨⟨Z542,Z4100,Z542,Z542⟩,⟨Z1414,Z5131,Z1414,Z1414⟩,⟨(R Z2185 u108 108),Z6840,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z696,(R Z4539 u120 120),Z696,Z696⟩,⟨(R u93 Z1534 93),Z5615,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),Z7186,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3410⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),(R (R Z4814 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1827 44),(R Z6338 u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2588 49),(R Z7484 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z429,(R (R Z3995 u8 8) u72 72),Z429,Z429⟩,⟨Z1321,Z4926,Z1321,Z1321⟩,⟨(R u39 Z1984 39),Z6678,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2843,(R Z7747 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z561,(R Z4175 u120 120),Z561,Z561⟩,⟨(R u84 Z1447 84),Z5236,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2233,Z6859,Z2233,Z2233⟩,Z3158⟩,⟨⟨(R Z772 u80 80),Z4599,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),Z5736,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),(R Z7291 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4741 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,Z6008,Z1659,Z1659⟩,⟨(R u49 Z2494 49),Z7383,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3810,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1131,(R (R Z4840 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1860,Z6428,Z1860,Z1860⟩,⟨(R u84 Z2664 84),Z7559,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z495,(R (R Z4024 u8 8) u72 72),Z495,Z495⟩,⟨Z1359,Z4996,Z1359,Z1359⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6768,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u60 Z2959 60),(R Z7796 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z582,Z4247,Z582,Z582⟩,⟨(R u93 Z1490 93),(R Z5308 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2257 44),Z7029,(R u44 Z2257 44),(R u44 Z2257 44)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z959 u20 20),(R (R Z4762 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1751,Z6148,Z1751,Z1751⟩,⟨(R u113 Z2519 113),(R Z7440 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3874,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 Z1175 88),(R (R Z4863 u8 8) u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1934,Z6536,Z1934,Z1934⟩,⟨Z2754,Z7706,Z2754,Z2754⟩⟩,⟨⟨Z511,Z4054,Z511,Z511⟩,⟨Z1401,Z5045,Z1401,Z1401⟩,⟨(R u44 Z2152 44),Z6798,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2998 u124 124),(R Z7841 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4470,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),Z5592,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),Z7133,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R Z4799 u8 8) u72 72),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R Z1812 u103 103),(R Z6306 u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),(R Z7463 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z3976 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1266 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1964,Z6606,Z1964,Z1964⟩,⟨(R u63 (R u39 Z2795 39) 63),(R Z7732 u64 64),(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨Z546,Z4124,Z546,Z546⟩,⟨(R u60 Z1420 60),Z5150,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2189,Z6845,Z2189,Z2189⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z719 u80 80),Z4556,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1553,Z5653,Z1553,Z1553⟩,⟨(R u45 Z2335 45),(R Z7200 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),(R (R Z4819 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,Z6352,Z1831,Z1831⟩,⟨(R u113 Z2602 113),(R (R Z7488 u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4002 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1328,(R Z4933 u120 120),Z1328,Z1328⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6688 u64 64),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7760,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z565,Z4202,Z565,Z565⟩,⟨(R u84 Z1456 84),Z5247,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2238 u108 108),Z6869,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z778,Z4651,Z778,Z778⟩,⟨(R u93 Z1593 93),Z5759,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),(R Z7303 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,(R (R Z4746 u8 8) u72 72),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6020,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),(R Z7394 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3827,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1136 88),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1868 u108 108),(R Z6448 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2708 113),Z7599,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z499,(R (R Z4029 u8 8) u72 72),Z499,Z499⟩,⟨Z1368,Z5005,Z1368,Z1368⟩,⟨(R u45 Z2090 45),Z6777,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2978,Z7806,Z2978,Z2978⟩⟩,⟨⟨Z593,Z4364,Z593,Z593⟩,⟨(R u93 Z1494 93),Z5454,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z7036 u64 64),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z970 84),(R (R Z4769 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1756,(R Z6168 u64 64),Z1756,Z1756⟩,⟨(R u49 Z2524 49),(R Z7444 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,Z3878,Z283,Z283⟩,⟨(R u88 Z1183 88),(R (R Z4870 u8 8) u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1943,Z6552,Z1943,Z1943⟩,⟨Z2769,(R Z7711 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z522,Z4075,Z522,Z522⟩,⟨Z1406,Z5063,Z1406,Z1406⟩,⟨Z2171,Z6813,Z2171,Z2171⟩,⟨(R u60 Z3009 60),(R Z7845 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4490,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),Z5601,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2322 109),Z7149,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3677,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4803 u8 8) u72 72),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R Z1817 u103 103),(R Z6314 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z7467 u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3982 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),Z4908,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z6656,Z1969,Z1969⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7737,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z551,Z4152,Z551,Z551⟩,⟨(R u60 Z1429 60),Z5209,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u44 Z2199 44),Z6850,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z724,(R Z4573 u120 120),Z724,Z724⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5668 u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2339 45),Z7245,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3452⟩⟩,⟨⟨⟨Z139,Z3759,Z139,Z139⟩,⟨Z1101,(R (R Z4824 u8 8) u72 72),Z1101,Z1101⟩,⟨(R u44 Z1835 44),Z6368,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2612 113),Z7522,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z471,(R (R Z4006 u8 8) u72 72),Z471,Z471⟩,⟨Z1343,Z4956,Z1343,Z1343⟩,⟨Z2030,(R Z6708 u64 64),Z2030,Z2030⟩,⟨(R Z2916 u61 61),Z7772,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z570,Z4215,Z570,Z570⟩,⟨(R u29 Z1470 29),Z5258,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2243 44),Z6876,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3197⟩,⟨⟨Z784,(R Z4680 u120 120),Z784,Z784⟩,⟨(R Z1627 u24 24),(R Z5775 u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u44 Z2453 44),(R Z7319 u64 64),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z796,(R (R Z4733 u8 8) u72 72),Z796,Z796⟩,⟨(R (R Z1632 u24 24) u64 64),Z5980,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7351,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3765,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1114,(R (R Z4831 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1847,Z6388,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z7541,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z481,(R (R Z4012 u8 8) u72 72),Z481,Z481⟩,⟨Z1352,Z4970,Z1352,Z1352⟩,⟨(R u39 Z2038 39),Z6744,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u113 Z2934 113),Z7783,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u44 Z575 44),Z4228,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5273 u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z6944 u80 80),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3583,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z920 84),(R (R Z4754 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1712,Z6080,Z1712,Z1712⟩,⟨(R u113 Z2512 113),(R Z7409 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1160,(R (R Z4853 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6516,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2731,Z7625,Z2731,Z2731⟩⟩,⟨⟨Z504,(R (R (R Z4034 u8 8) u72 72) u120 120),Z504,Z504⟩,⟨Z1382,Z5015,Z1382,Z1382⟩,⟨(R u109 Z2122 109),(R Z6785 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2991,(R Z7814 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4442,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1499 93),Z5471,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2306 45),(R (R Z7081 u64 64) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z4774 u8 8) u72 72),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1763,Z6224,Z1763,Z1763⟩,⟨(R u49 Z2529 49),(R (R Z7452 u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3883,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u88 Z1229 88),(R (R Z4884 u8 8) u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1953,Z6578,Z1953,Z1953⟩,⟨(R Z2782 u120 120),Z7724,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z537,Z4095,Z537,Z537⟩,⟨Z1411,Z5108,Z1411,Z1411⟩,⟨Z2182,Z6834,Z2182,Z2182⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7852 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z692,Z4515,Z692,Z692⟩,⟨(R u93 Z1531 93),Z5611,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2328 109),Z7168,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1042,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1042,Z1042⟩,⟨(R u44 Z1823 44),(R Z6332 u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2578 49),(R Z7479 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z406,(R (R Z3991 u8 8) u72 72),Z406,Z406⟩,⟨Z1315,(R Z4917 u120 120),Z1315,Z1315⟩,⟨Z1975,(R Z6672 u64 64),Z1975,Z1975⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7743,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z558,Z4164,Z558,Z558⟩,⟨Z1442,Z5220,Z1442,Z1442⟩,⟨Z2230,(R Z6855 u64 64),Z2230,Z2230⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z750 u47 47),Z4584,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5732,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2360 109),Z7278,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z803 u8 8),(R (R Z4738 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u88 Z1647 88),Z5996,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7369 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z177 84),Z3794,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u88 Z1122 88),(R (R Z4836 u8 8) u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1854,Z6408,Z1854,Z1854⟩,⟨(R u60 Z2639 60),(R Z7545 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z489,(R (R Z4016 u8 8) u72 72),Z489,Z489⟩,⟨Z1356,Z4980,Z1356,Z1356⟩,⟨Z2067,Z6759,Z2067,Z2067⟩,⟨(R u60 Z2947 60),Z7789,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z579,(R Z4239 u120 120),Z579,Z579⟩,⟨(R u93 Z1487 93),Z5292,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z7007,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,(R (R Z4758 u8 8) u72 72),Z936,Z936⟩,⟨Z1736,Z6116,Z1736,Z1736⟩,⟨(R u113 Z2516 113),(R Z7436 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z256,Z3866,Z256,Z256⟩,⟨(R Z1171 u24 24),(R (R Z4859 u8 8) u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1920 u103 103),Z6528,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2748,Z7691,Z2748,Z2748⟩⟩,⟨⟨Z508,(R (R Z4043 u8 8) u72 72),Z508,Z508⟩,⟨Z1393,(R Z5025 u120 120),Z1393,Z1393⟩,⟨(R u44 Z2147 44),(R Z6791 u80 80),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2995 u124 124),Z7835,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4448,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z5566,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),Z7128,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1024 84),(R (R Z4779 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1799,Z6274,Z1799,Z1799⟩,⟨(R u113 Z2549 113),(R Z7459 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3946,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1254,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1254,Z1254⟩,⟨Z1961,Z6592,Z1961,Z1961⟩,⟨(R Z2786 u120 120),(R Z7729 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z543,(R Z4107 u120 120),Z543,Z543⟩,⟨Z1416,Z5138,Z1416,Z1416⟩,⟨(R Z2186 u108 108),Z6842,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3051 u127 127)⟩,⟨⟨Z714,Z4547,Z714,Z714⟩,⟨(R u93 Z1535 93),Z5633,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2332 45),(R Z7187 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),(R (R Z4815 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,(R Z6341 u80 80),Z1828,Z1828⟩,⟨(R u49 Z2589 49),(R (R Z7485 u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3996 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,Z4927,Z1322,Z1322⟩,⟨(R u39 Z1987 39),Z6681,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2846,Z7754,Z2846,Z2846⟩⟩,⟨⟨Z562,(R Z4176 u120 120),Z562,Z562⟩,⟨(R u84 Z1450 84),Z5240,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2235,Z6860,Z2235,Z2235⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R Z773 u80 80),(R Z4608 u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),Z5738,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2364 109),(R Z7296 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4742 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6010,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),(R Z7387 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3813,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 Z1133 88),(R (R Z4842 u8 8) u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1863,Z6430,Z1863,Z1863⟩,⟨(R u84 Z2670 84),(R Z7560 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z496,(R (R Z4026 u8 8) u72 72),Z496,Z496⟩,⟨Z1360,(R Z4998 u120 120),Z1360,Z1360⟩,⟨(R (R Z2082 u72 72) u120 120),Z6770,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u60 Z2961 60),Z7803,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u44 Z583 44),Z4327,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u93 Z1491 93),Z5432,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z7030 u64 64),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z960 u20 20),(R (R Z4763 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1752,Z6150,Z1752,Z1752⟩,⟨(R u113 Z2521 113),(R Z7441 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3875,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 Z1177 88),(R (R (R Z4864 u8 8) u72 72) u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1936,Z6546,Z1936,Z1936⟩,⟨Z2757,Z7707,Z2757,Z2757⟩⟩,⟨⟨Z512,Z4055,Z512,Z512⟩,⟨Z1402,(R Z5047 u120 120),Z1402,Z1402⟩,⟨Z2156,Z6804,Z2156,Z2156⟩,⟨Z2999,(R Z7842 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4471,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z5593,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),Z7139,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3671,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4800 u8 8) u72 72),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R Z1813 u103 103),(R Z6308 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2553 113),(R Z7464 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z340,(R (R Z3978 u8 8) u72 72),Z340,Z340⟩,⟨(R u93 Z1281 93),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1966,Z6608,Z1966,Z1966⟩,⟨(R u63 Z2796 63),Z7733,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z547,Z4138,Z547,Z547⟩,⟨(R u60 Z1423 60),(R Z5153 u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u44 Z2191 44),Z6846,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R Z720 u80 80),Z4563,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1554 29),Z5658,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),(R (R Z7201 u64 64) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1088 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1832 44),Z6360,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2603 113),Z7493,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4003 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1329,Z4935,Z1329,Z1329⟩,⟨(R (R u39 Z2001 39) u47 47),Z6696,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7761,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z566,Z4206,Z566,Z566⟩,⟨(R Z1462 u124 124),Z5253,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2239 u108 108),(R Z6873 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3183 u61 61)⟩,⟨⟨Z780,(R Z4660 u120 120),Z780,Z780⟩,⟨(R Z1604 u127 127),(R Z5770 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2421 109),(R Z7305 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3566,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z904 u20 20),(R (R (R Z4747 u8 8) u72 72) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6024,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7396 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1137 88),(R (R Z4847 u8 8) u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1869 u108 108),Z6496,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2713 113),Z7603,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z500,(R (R Z4030 u8 8) u72 72),Z500,Z500⟩,⟨Z1369,Z5006,Z1369,Z1369⟩,⟨(R u109 Z2110 109),(R Z6778 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2979,(R Z7807 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z594,Z4374,Z594,Z594⟩,⟨(R u93 Z1495 93),Z5464,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z7060,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,(R (R Z4770 u8 8) u72 72),Z979,Z979⟩,⟨Z1759,Z6192,Z1759,Z1759⟩,⟨(R u49 Z2525 49),(R Z7445 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z290,Z3879,Z290,Z290⟩,⟨(R u88 Z1184 88),(R (R Z4871 u8 8) u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1945,Z6556,Z1945,Z1945⟩,⟨Z2777,Z7720,Z2777,Z2777⟩⟩,⟨⟨Z524,Z4078,Z524,Z524⟩,⟨Z1407,(R Z5069 u120 120),Z1407,Z1407⟩,⟨Z2172,Z6816,Z2172,Z2172⟩,⟨(R u63 Z3018 63),Z7846,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z671,Z4491,Z671,Z671⟩,⟨(R u93 Z1527 93),Z5603,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),(R Z7151 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4804 u8 8) u72 72),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1818,(R Z6316 u80 80),Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R Z7475 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3983 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),Z4909,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1971,Z6660,Z1971,Z1971⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7738,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z554,Z4155,Z554,Z554⟩,⟨(R u60 Z1432 60),Z5212,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2203,Z6851,Z2203,Z2203⟩,(R u60 Z3067 60)⟩,⟨⟨Z729,(R Z4574 u120 120),Z729,Z729⟩,⟨(R u29 Z1564 29),Z5711,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z7248,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3454⟩⟩,⟨⟨⟨Z141,Z3761,Z141,Z141⟩,⟨Z1102,(R (R Z4826 u8 8) u72 72),Z1102,Z1102⟩,⟨(R u44 Z1836 44),Z6370,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2613 113),Z7523,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z472,(R (R Z4007 u8 8) u72 72),Z472,Z472⟩,⟨Z1345,Z4960,Z1345,Z1345⟩,⟨(R u39 Z2032 39),(R Z6710 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2921 113),Z7773,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z571,Z4216,Z571,Z571⟩,⟨(R u29 Z1473 29),Z5261,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6879,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3202⟩,⟨⟨Z787,Z4686,Z787,Z787⟩,⟨(R (R Z1628 u24 24) u64 64),Z5777,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2459 u47 47) u64 64),Z7323,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z798 u8 8),(R (R Z4734 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u88 Z1637 88),Z5988,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7352 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3767,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R Z1117 u24 24),(R (R Z4832 u8 8) u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1848,Z6392,Z1848,Z1848⟩,⟨Z2626,Z7542,Z2626,Z2626⟩⟩,⟨⟨Z483,(R (R Z4013 u8 8) u72 72),Z483,Z483⟩,⟨Z1353,Z4973,Z1353,Z1353⟩,⟨Z2042,Z6748,Z2042,Z2042⟩,⟨(R u113 Z2939 113),Z7785,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z576,Z4230,Z576,Z576⟩,⟨(R u93 Z1484 93),Z5275,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2251 44),Z6951,(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z35,Z3585,Z35,Z35⟩,⟨(R u84 Z923 84),(R (R Z4755 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1723,Z6082,Z1723,Z1723⟩,⟨(R u113 Z2513 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1165,(R (R Z4854 u8 8) u72 72),Z1165,Z1165⟩,⟨(R u109 Z1905 109),Z6517,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R Z7629 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z505,(R (R (R Z4035 u8 8) u72 72) u120 120),Z505,Z505⟩,⟨Z1383,(R Z5017 u120 120),Z1383,Z1383⟩,⟨Z2133,(R Z6787 u80 80),Z2133,Z2133⟩,⟨Z2992,Z7815,Z2992,Z2992⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4444,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1500,Z5526,Z1500,Z1500⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z7087,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4775 u8 8) u72 72),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1765,Z6244,Z1765,Z1765⟩,⟨(R u49 Z2530 49),(R Z7453 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3884,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1954,Z6580,Z1954,Z1954⟩,⟨(R Z2783 u120 120),Z7725,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z539,Z4098,Z539,Z539⟩,⟨Z1412,Z5117,Z1412,Z1412⟩,⟨(R Z2183 u108 108),Z6835,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z694,Z4519,Z694,Z694⟩,⟨(R u93 Z1532 93),Z5612,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,(R Z7169 u64 64),Z2329,Z2329⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),(R (R Z4811 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,(R Z6334 u80 80),Z1825,Z1825⟩,⟨(R u49 Z2579 49),(R Z7481 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3992 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1317,Z4924,Z1317,Z1317⟩,⟨Z1976,Z6674,Z1976,Z1976⟩,⟨(R (R Z2839 u103 103) u127 127),Z7744,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z559,Z4167,Z559,Z559⟩,⟨(R u84 Z1444 84),Z5225,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2231,Z6857,Z2231,Z2231⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z768,Z4595,Z768,Z768⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5733,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2361 109),Z7285,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4739 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 Z1650 88),Z5998,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2490 49),Z7375,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3799,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 Z1124 88),(R (R Z4838 u8 8) u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1856,Z6412,Z1856,Z1856⟩,⟨(R u60 Z2645 60),(R Z7556 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z491,(R (R Z4022 u8 8) u72 72),Z491,Z491⟩,⟨Z1357,Z4981,Z1357,Z1357⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6764 u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u60 Z2950 60),(R Z7790 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4240 u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1488 93),(R Z5294 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 Z2255 44),Z7010,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,(R (R Z4759 u8 8) u72 72),Z954,Z954⟩,⟨Z1737,Z6128,Z1737,Z1737⟩,⟨(R u113 Z2517 113),(R Z7438 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z257,Z3868,Z257,Z257⟩,⟨(R Z1172 u24 24),(R (R Z4861 u8 8) u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1924,(R Z6532 u64 64),Z1924,Z1924⟩,⟨Z2749,Z7697,Z2749,Z2749⟩⟩,⟨⟨Z509,(R (R Z4044 u8 8) u72 72),Z509,Z509⟩,⟨Z1395,Z5036,Z1395,Z1395⟩,⟨(R u44 Z2150 44),(R (R Z6792 u64 64) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2996 u124 124),Z7837,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z618,Z4462,Z618,Z618⟩,⟨(R u29 Z1504 29),(R Z5568 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2316 109),Z7129,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1025 84),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1800,Z6288,Z1800,Z1800⟩,⟨(R u113 Z2550 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,(R (R Z3974 u8 8) u72 72),Z300,Z300⟩,⟨(R u29 Z1255 29),(R (R Z4892 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z6596,Z1962,Z1962⟩,⟨Z2787,Z7730,Z2787,Z2787⟩⟩,⟨⟨Z544,Z4114,Z544,Z544⟩,⟨(R u60 Z1417 60),Z5141,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2187,Z6843,Z2187,Z2187⟩,(R u60 Z3054 60)⟩,⟨⟨Z715,Z4553,Z715,Z715⟩,⟨(R u93 Z1536 93),(R Z5634 u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2333 45),(R Z7191 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),(R (R Z4816 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1829 44),(R (R Z6346 u64 64) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2590 49),(R Z7486 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3998 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,Z4930,Z1323,Z1323⟩,⟨(R u39 Z1996 39),Z6682,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2852,Z7757,Z2852,Z2852⟩⟩,⟨⟨Z563,Z4183,Z563,Z563⟩,⟨Z1451,(R Z5243 u120 120),Z1451,Z1451⟩,⟨(R Z2236 u108 108),Z6861,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z774 u80 80),Z4615,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),Z5754,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2365 109),(R Z7298 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4744 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6012,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z7390,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3823,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1134 88),(R (R Z4843 u8 8) u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1865 u108 108),Z6440,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7588,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z497,(R (R Z4027 u8 8) u72 72),Z497,Z497⟩,⟨Z1362,Z5002,Z1362,Z1362⟩,⟨Z2083,Z6774,Z2083,Z2083⟩,⟨(R u60 Z2962 60),Z7804,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u44 Z584 44),Z4336,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u93 Z1492 93),Z5433,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z7032,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z967 84),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1753,Z6154,Z1753,Z1753⟩,⟨Z2522,(R Z7442 u80 80),Z2522,Z2522⟩⟩,⟨⟨Z281,Z3876,Z281,Z281⟩,⟨(R u88 Z1180 88),(R (R Z4866 u8 8) u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1937,Z6548,Z1937,Z1937⟩,⟨Z2759,Z7709,Z2759,Z2759⟩⟩,⟨⟨Z518,Z4070,Z518,Z518⟩,⟨Z1404,Z5058,Z1404,Z1404⟩,⟨Z2161,Z6809,Z2161,Z2161⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7843,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4474,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z5598,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2320 109),Z7141,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1029 84),(R (R Z4801 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1814 u103 103),(R Z6310 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2554 113),(R Z7465 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z343,(R (R Z3979 u8 8) u72 72),Z343,Z343⟩,⟨(R u93 Z1286 93),Z4906,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z6610,Z1967,Z1967⟩,⟨(R u39 Z2797 39),Z7735,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z548,Z4147,Z548,Z548⟩,⟨Z1425,Z5155,Z1425,Z1425⟩,⟨(R u44 Z2197 44),(R Z6847 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z721 u80 80),Z4564,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1555 29),Z5663,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),Z7207,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1091,(R (R Z4821 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u44 Z1833 44),Z6364,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2604 113),Z7514,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z455,(R (R Z4004 u8 8) u72 72),Z455,Z455⟩,⟨Z1330,Z4952,Z1330,Z1330⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z6700 u64 64),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7762 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z567,Z4208,Z567,Z567⟩,⟨(R u29 Z1468 29),(R Z5254 u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2240 u108 108),Z6874,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3195⟩,⟨⟨Z781,Z4666,Z781,Z781⟩,⟨Z1606,Z5772,Z1606,Z1606⟩,⟨Z2435,(R (R Z7306 u64 64) u80 80),Z2435,Z2435⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3572,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z906 u20 20),(R (R Z4749 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7397 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1140,(R (R Z4849 u8 8) u72 72),Z1140,Z1140⟩,⟨(R Z1870 u108 108),Z6500,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2714 113),(R Z7611 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z501,(R (R Z4031 u8 8) u72 72),Z501,Z501⟩,⟨Z1370,Z5007,Z1370,Z1370⟩,⟨(R u109 Z2115 109),(R Z6782 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2982,Z7808,Z2982,Z2982⟩⟩,⟨⟨Z599,Z4422,Z599,Z599⟩,⟨(R u93 Z1496 93),Z5466,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2298 45),(R Z7073 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R (R Z4771 u8 8) u72 72),Z980,Z980⟩,⟨Z1760,Z6212,Z1760,Z1760⟩,⟨(R u49 Z2526 49),(R Z7447 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z291,Z3880,Z291,Z291⟩,⟨Z1193,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1193,Z1193⟩,⟨Z1946,Z6560,Z1946,Z1946⟩,⟨Z2778,Z7721,Z2778,Z2778⟩⟩,⟨⟨Z531,Z4083,Z531,Z531⟩,⟨Z1408,Z5089,Z1408,Z1408⟩,⟨Z2179,Z6829,Z2179,Z2179⟩,⟨Z3041,(R Z7847 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z682,Z4492,Z682,Z682⟩,⟨(R u93 Z1528 93),Z5606,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),Z7159,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3682,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4806 u8 8) u72 72),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u44 Z1820 44),(R Z6318 u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2558 113),(R Z7476 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3984 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1304,Z4911,Z1304,Z1304⟩,⟨Z1972,Z6664,Z1972,Z1972⟩,⟨(R (R Z2835 u120 120) u127 127),Z7739,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z555,Z4156,Z555,Z555⟩,⟨(R Z1434 u20 20),Z5213,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2209,Z6852,Z2209,Z2209⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z741,(R Z4576 u120 120),Z741,Z741⟩,⟨(R u29 Z1565 29),(R Z5713 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),Z7251,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3455⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3762,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1105,(R (R Z4827 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1837,Z6372,Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z7531,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z475,(R (R Z4008 u8 8) u72 72),Z475,Z475⟩,⟨Z1346,(R Z4962 u120 120),Z1346,Z1346⟩,⟨(R u39 Z2033 39),(R Z6712 u64 64),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u113 Z2927 113),Z7774,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u44 Z572 44),Z4219,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u29 Z1474 29),Z5268,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2246 44),(R Z6883 u64 64),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3207⟩,⟨⟨Z789,Z4687,Z789,Z789⟩,⟨(R Z1629 u64 64),Z5781,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2469,(R Z7331 u64 64),Z2469,Z2469⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z799 u8 8),(R (R Z4736 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u88 Z1641 88),Z5990,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R Z2485 u80 80),(R Z7361 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u84 Z175 84),Z3774,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1119 u24 24),(R (R Z4833 u8 8) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1850,Z6396,Z1850,Z1850⟩,⟨Z2628,Z7543,Z2628,Z2628⟩⟩,⟨⟨Z486,(R (R Z4014 u8 8) u72 72),Z486,Z486⟩,⟨Z1354,(R Z4975 u120 120),Z1354,Z1354⟩,⟨Z2044,(R Z6749 u80 80),Z2044,Z2044⟩,⟨Z2942,(R Z7786 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z577,Z4231,Z577,Z577⟩,⟨(R u93 Z1485 93),(R Z5281 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6993,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z924 84),(R (R Z4756 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1734,Z6088,Z1734,Z1734⟩,⟨(R u113 Z2514 113),(R Z7421 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z244,Z3860,Z244,Z244⟩,⟨Z1167,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z6520,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2736,Z7688,Z2736,Z2736⟩⟩,⟨⟨Z506,(R (R (R Z4036 u8 8) u72 72) u120 120),Z506,Z506⟩,⟨Z1388,Z5019,Z1388,Z1388⟩,⟨Z2136,(R Z6788 u80 80),Z2136,Z2136⟩,⟨(R Z2993 u124 124),Z7833,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z615 u108 108),Z4446,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1501 29),Z5532,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z7120,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4777 u8 8) u72 72),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u39 Z1770 39),Z6252,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2531 49),(R Z7455 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3885,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z4887 u8 8) u72 72),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1956,Z6582,Z1956,Z1956⟩,⟨(R Z2784 u120 120),(R Z7726 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z541,Z4099,Z541,Z541⟩,⟨Z1413,Z5128,Z1413,Z1413⟩,⟨(R Z2184 u108 108),Z6839,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3049 u124 124)⟩,⟨⟨Z695,Z4527,Z695,Z695⟩,⟨(R u93 Z1533 93),(R Z5613 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2330 45),(R Z7173 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1057 29),(R (R Z4813 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1826 44),(R Z6336 u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2587 49),(R (R Z7482 u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z3994 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1318,Z4925,Z1318,Z1318⟩,⟨(R u39 Z1983 39),Z6676,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2841,Z7745,Z2841,Z2841⟩⟩,⟨⟨Z560,Z4168,Z560,Z560⟩,⟨Z1445,Z5228,Z1445,Z1445⟩,⟨Z2232,Z6858,Z2232,Z2232⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z771 u80 80),Z4596,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5734 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2362 109),(R Z7286 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4740 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),Z6006,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2493 49),(R Z7376 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z182,Z3800,Z182,Z182⟩,⟨Z1127,(R (R Z4839 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1857,Z6416,Z1857,Z1857⟩,⟨(R Z2651 u20 20),Z7557,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z492,(R (R Z4023 u8 8) u72 72),Z492,Z492⟩,⟨Z1358,Z4991,Z1358,Z1358⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6766,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u60 Z2958 60),(R Z7793 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u44 Z581 44),Z4246,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1489 93),Z5296,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z7026 u64 64),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z957 u20 20),(R (R Z4761 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1749,Z6132,Z1749,Z1749⟩,⟨(R u113 Z2518 113),(R Z7439 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z267,Z3873,Z267,Z267⟩,⟨(R Z1173 u24 24),(R (R Z4862 u8 8) u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1931,Z6534,Z1931,Z1931⟩,⟨Z2750,Z7703,Z2750,Z2750⟩⟩,⟨⟨Z510,Z4050,Z510,Z510⟩,⟨Z1396,(R Z5043 u120 120),Z1396,Z1396⟩,⟨(R u44 Z2151 44),Z6797,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2997,Z7840,Z2997,Z2997⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4463,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5587,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),Z7131,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3341⟩⟩,⟨⟨⟨Z88,Z3649,Z88,Z88⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z4782 u8 8) u72 72),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1811,(R Z6292 u64 64),Z1811,Z1811⟩,⟨(R u113 Z2551 113),(R Z7462 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z3975 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1260 29),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1963,(R Z6600 u64 64),Z1963,Z1963⟩,⟨(R u39 Z2793 39),(R Z7731 u64 64),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨Z545,Z4115,Z545,Z545⟩,⟨Z1419,Z5146,Z1419,Z1419⟩,⟨(R Z2188 u108 108),Z6844,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨(R Z718 u80 80),Z4555,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1552,Z5645,Z1552,Z1552⟩,⟨(R u45 Z2334 45),(R Z7197 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),(R (R Z4817 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,(R (R Z6348 u64 64) u80 80),Z1830,Z1830⟩,⟨(R u49 Z2591 49),(R (R Z7487 u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3999 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1327,Z4931,Z1327,Z1327⟩,⟨(R (R u39 Z1998 39) u47 47),Z6684,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R Z2861 u64 64),(R Z7758 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z564,Z4184,Z564,Z564⟩,⟨(R u84 Z1453 84),Z5245,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2237 u108 108),(R Z6862 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z776,Z4616,Z776,Z776⟩,⟨(R u93 Z1591 93),(R Z5757 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),(R Z7299 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4745 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6016,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),(R Z7391 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3826,Z194,Z194⟩,⟨(R u88 Z1135 88),(R (R Z4844 u8 8) u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1866 u108 108),Z6444,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2682 49),Z7589,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z498,(R (R Z4028 u8 8) u72 72),Z498,Z498⟩,⟨Z1365,Z5003,Z1365,Z1365⟩,⟨(R u45 Z2084 45),Z6775,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,Z7805,Z2965,Z2965⟩⟩,⟨⟨(R u44 Z585 44),(R Z4356 u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1493 93),Z5441,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2260 44),(R Z7033 u64 64),(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z968 84),(R (R Z4766 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1755,Z6156,Z1755,Z1755⟩,⟨(R u49 Z2523 49),(R (R Z7443 u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z282,Z3877,Z282,Z282⟩,⟨(R u88 Z1181 88),(R (R Z4869 u8 8) u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1940,Z6550,Z1940,Z1940⟩,⟨Z2768,Z7710,Z2768,Z2768⟩⟩,⟨⟨Z519,Z4074,Z519,Z519⟩,⟨Z1405,Z5059,Z1405,Z1405⟩,⟨Z2170,Z6810,Z2170,Z2170⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7844,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4486,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z5599,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2321 109),Z7148,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3675,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1031 84),(R (R Z4802 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1815,(R Z6312 u80 80),Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R Z7466 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3980 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1287 93),Z4907,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,Z6654,Z1968,Z1968⟩,⟨(R u63 (R u39 Z2804 39) 63),Z7736,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z550,Z4151,Z550,Z550⟩,⟨(R u60 Z1426 60),Z5172,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u44 Z2198 44),Z6848,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z722,Z4567,Z722,Z722⟩,⟨(R u29 Z1556 29),Z5666,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2338 45),Z7243,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1095,Z1095⟩,⟨Z1834,Z6366,Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z7520,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,(R (R Z4005 u8 8) u72 72),Z459,Z459⟩,⟨Z1336,Z4955,Z1336,Z1336⟩,⟨(R (R u39 Z2003 39) u47 47),Z6704,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2893,Z7770,Z2893,Z2893⟩⟩,⟨⟨(R u44 Z569 44),Z4211,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1469 29),Z5256,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,Z6875,Z2241,Z2241⟩,Z3196⟩,⟨⟨Z783,(R Z4679 u120 120),Z783,Z783⟩,⟨Z1612,Z5774,Z1612,Z1612⟩,⟨(R u44 Z2448 44),Z7312,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z907 u20 20),(R (R Z4751 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6028 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),(R Z7400 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3835,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1146,(R (R Z4850 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1871,Z6512,Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z7618,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z502,(R (R Z4032 u8 8) u72 72),Z502,Z502⟩,⟨Z1375,Z5010,Z1375,Z1375⟩,⟨(R u109 Z2116 109),(R Z6783 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2989,Z7810,Z2989,Z2989⟩⟩,⟨⟨Z605,Z4426,Z605,Z605⟩,⟨(R u93 Z1497 93),Z5468,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),(R Z7078 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z988,(R (R Z4772 u8 8) u72 72),Z988,Z988⟩,⟨Z1761,Z6214,Z1761,Z1761⟩,⟨(R u49 Z2527 49),(R Z7448 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨Z1200,(R (R Z4874 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1948,Z6564,Z1948,Z1948⟩,⟨Z2780,(R Z7722 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z534,Z4087,Z534,Z534⟩,⟨Z1409,Z5092,Z1409,Z1409⟩,⟨Z2180,Z6830,Z2180,Z2180⟩,⟨Z3045,(R Z7848 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z685,(R Z4500 u120 120),Z685,Z685⟩,⟨(R u93 Z1529 93),Z5608,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2325 109),Z7165,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1035 84),(R (R Z4807 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1821,(R Z6328 u80 80),Z1821,Z1821⟩,⟨Z2575,(R Z7477 u80 80),Z2575,Z2575⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z3989 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1307,Z4914,Z1307,Z1307⟩,⟨Z1973,Z6668,Z1973,Z1973⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7740 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z556,Z4162,Z556,Z556⟩,⟨Z1440,Z5215,Z1440,Z1440⟩,⟨(R Z2215 u47 47),Z6853,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R Z747 u47 47),Z4582,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5715,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2358 109),Z7259,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3763,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1112,(R (R Z4828 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u44 Z1838 44),Z6380,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2615 113),Z7537,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z476,(R (R Z4010 u8 8) u72 72),Z476,Z476⟩,⟨Z1347,Z4967,Z1347,Z1347⟩,⟨(R u39 Z2035 39),Z6729,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2928 113),(R Z7775 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z573,Z4226,Z573,Z573⟩,⟨(R u29 Z1475 29),Z5270,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z6931 u64 64),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3208⟩,⟨⟨Z790,Z4688,Z790,Z790⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5784 u120 120),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨Z2475,Z7344,Z2475,Z2475⟩,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34660 ok34660)
